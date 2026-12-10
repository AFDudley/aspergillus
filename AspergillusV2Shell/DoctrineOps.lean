import Lean
import Lean.Data.Json
import Lake.Load.Toml
import Lake.Config.Glob
import Lake.Config.Artifact
import Lake.Toml.Decode
import AspergillusV2.TypeDoctrine
import AspergillusV2.ProofQuality
import AspergillusV2.MetaDoctrine
import AspergillusV2.SurfaceDoctrine
import AspergillusV2.SourceDoctrine
import AspergillusV2.TestDoctrine
import AspergillusV2.Types.Values
import AspergillusV2.Types.Domain

/-!
  Parameterized Lake build-graph + `Lean.Environment` loader and `AspergillusV2.TypeDoctrine` /
  `AspergillusV2.ProofQuality` runner (`AspergillusV2Shell.DoctrineOps`).

  - Deliberately imports ZERO `AspergillusV2Shell.ExternalTool` / `AspergillusV2Shell.Store`
    modules so downstream shells (such as `Exophial5Shell.Doctrine`) can import this module and
    inject their own authorized `ExternalTool` via `DoctrineOps` without pulling another
    subprocess-spawning `ExternalTool` into their `shellAndExeModules` closure (`INV-ARCH-10`).
  - Zero hand-rolled TOML parsing: decodes `lakefile.toml` directly through Lake's own
    `Lake.Toml.loadToml`, `Lake.PackageConfig.decodeToml`, `Lake.LeanLibConfig.decodeToml`,
    `Lake.LeanExeConfig.decodeToml`, and `Lake.Glob.forEachModuleIn`.
  - Refuses `lakefile.lean` in the root repo and every transitive dependency (including
    `.lake/package-overrides.json` offline path overrides and local/bare git repos inspected via
    `git ls-tree`) BEFORE any `lake` subprocess is spawned (`DA-LEAN-01`).
  - Verifies `.olean` freshness via Lake's content-hash check (`lake --no-build --rehash build`)
    against an isolated empty `LAKE_CACHE_DIR`, verifies `.setup.json` strict options and `.trace`
    artifact hashes, verifies pinned-`lake` sysroot prefix (`DA-NIX-01` / `DA-LEAN-01`), sets
    `Lean.searchPathRef` directly (never from ambient `LEAN_PATH`), and replays every non-sysroot
    declaration through `Lean.Kernel.Environment.replay` (`INV-ARCH-09`).
-/

namespace AspergillusV2Shell.Doctrine

open Lean (Json)
open AspergillusV2.Types.Values
open AspergillusV2.Types.Domain
open AspergillusV2.TypeDoctrine

/-- Closed exit-status outcome for subprocess callbacks injected via `DoctrineOps`. -/
inductive ToolOutput where
  | exitedZero    (stdout : String) (stderr : String)
  | exitedNonZero (exitCode : UInt32) (stdout : String) (stderr : String)
  deriving Repr, BEq

/-- Minimal host-shell capability bundle injected into the parameterized doctrine runners.
    Every subprocess invocation remains confined to the caller's authorized `ExternalTool`. -/
structure DoctrineOps where
  runGit                : Array String → Option System.FilePath → IO (Except String ToolOutput)
  runLake               : Array String → Option System.FilePath → Array (String × Option String) → IO (Except String ToolOutput)
  resolveLakeBin        : IO (Except String String)
  resolveXdgStateSubdir : String → IO (Except String System.FilePath)
  listRepoLeanFiles     : System.FilePath → IO (Except String (List String))

structure CleanSummary where
  packageName     : PackageName
  concepts        : List ConceptBinding
  checkedDecls    : Nat
  checkedTheorems : Nat
  deriving Repr, BEq

inductive CheckOutcome where
  | clean      (summary : CleanSummary)
  | violations (items : List ViolationKind)
  deriving Repr, BEq

structure DiscoveredBuildGraph where
  snapshot       : BuildGraphSnapshot
  pkgSrcDirNorm  : String
  allSrcDirsNorm : List String
  modToRelPath   : Std.HashMap String String
  checkedModules : List NonEmptyText
  buildTargets   : List String
  /-- Lake's decoded `buildDir` resolved against the repository root. -/
  buildDir       : System.FilePath

inductive BuildGraphCheckOutcome where
  | noLeanProject (packageName : PackageName)
  | violations    (items : List ViolationKind)
  | readyForEnv   (graph : DiscoveredBuildGraph)

private abbrev DoctrineM := ExceptT Refusal IO

private def mkRefusal (tag msg : String) (remedy : NonEmptyText) (h : tag ≠ "" := by decide) : Refusal :=
  let reason :=
    match NonEmptyText.parse msg with
    | .ok t => t
    | .error _ => NonEmptyText.prependLiteral tag msg h
  { reason := reason, remedy := remedy }

private def liftPure {α : Type} (tag : String) (remedy : NonEmptyText) (res : Except String α)
    (h : tag ≠ "" := by decide) : DoctrineM α :=
  match res with
  | .ok a => pure a
  | .error e => throw (mkRefusal tag e remedy h)

private def liftIOExcept {α : Type} (tag : String) (remedy : NonEmptyText) (act : IO (Except String α))
    (h : tag ≠ "" := by decide) : DoctrineM α := do
  liftPure tag remedy (← act) h

private def tryIO {α : Type} (tag : String) (remedy : NonEmptyText) (act : IO α)
    (h : tag ≠ "" := by decide) : DoctrineM α := do
  match ← act.toBaseIO with
  | .ok a => pure a
  | .error e => throw (mkRefusal tag s!"{tag}{e}" remedy h)

private def probePathLocal (p : System.FilePath) : IO (Except String FileProbe) := do
  match ← p.symlinkMetadata.toBaseIO with
  | .error (.noFileOrDirectory ..) => return .ok .absent
  | .error e => return .error s!"cannot stat {p}: {e}"
  | .ok md =>
    return .ok <| match md.type with
      | .file    => .regularFile
      | .dir     => .directory
      | .symlink => .symlink
      | .other   => .other

private def probePathM (tag : String) (remedy : NonEmptyText) (p : System.FilePath)
    (h : tag ≠ "" := by decide) : DoctrineM FileProbe :=
  liftIOExcept tag remedy (probePathLocal p) h

private def probeMetadataType (tag label : String) (remedy : NonEmptyText)
    (p : System.FilePath) (ty : IO.FS.FileType) (h : tag ≠ "" := by decide) : DoctrineM Bool := do
  match ← p.metadata.toBaseIO with
  | .ok md => return md.type == ty
  | .error (.noFileOrDirectory ..) | .error (.inappropriateType ..) => return false
  | .error e => throw (mkRefusal tag s!"cannot stat {label} '{p}': {e}" remedy h)

private def realPathKey (p : System.FilePath) : IO String := do
  match ← (IO.FS.realPath p).toBaseIO with
  | .ok rp => pure rp.toString
  | .error _ => pure p.toString

private def dedupList {α : Type} [BEq α] [Hashable α] (xs : List α) : List α :=
  (xs.foldl (init := (({} : Std.HashSet α), ([] : List α))) fun (seen, acc) x =>
    if seen.contains x then (seen, acc) else (seen.insert x, x :: acc)).2.reverse

private def trimNonEmpty? (s : String) : Option String :=
  let t := s.trimAscii.toString
  if t.isEmpty then none else some t

private def tomlStr? (tbl : Lake.Toml.Table) (k : Lean.Name) : Option String :=
  match tbl.find? k with
  | some (.string _ s) => trimNonEmpty? s
  | _ => none

private def jsonStr? (obj : Std.TreeMap.Raw String Json compare) (k : String) : Option String :=
  match obj.get? k with
  | some (.str s) => trimNonEmpty? s
  | _ => none

private def decodeTomlD {α : Type} [Lake.DecodeToml α] (tbl : Lake.Toml.Table) (key : Lean.Name) (d : α) : α :=
  match (tbl.tryDecodeD key d).run #[] with
  | .ok v _ => v
  | .error e _ => nomatch e

private def runTomlDecode {α : Type} (scope : String) (remedy : NonEmptyText)
    (dec : EStateM Empty (Array Lake.Toml.DecodeError) α) : DoctrineM α := do
  let (v, errs) := match dec.run #[] with | .ok a es => (a, es) | .error e _ => nomatch e
  if !errs.isEmpty then
    let msgs := errs.toList.map (·.msg)
    throw (mkRefusal "build-graph: " s!"Lake TOML decode error(s) in {scope}: {String.intercalate "; " msgs}" remedy)
  return v

private def decodeTomlTableArray (tbl : Lake.Toml.Table) (key : Lean.Name) (remedy : NonEmptyText) :
    DoctrineM (List Lake.Toml.Table) := do
  match tbl.find? key with
  | none => return []
  | some (.array _ items) =>
    items.toList.mapM fun
      | .table _ sub => pure sub
      | _ => throw (mkRefusal "build-graph: " s!"[[{key}]] entry in lakefile.toml must be a table" remedy)
  | some _ =>
    throw (mkRefusal "build-graph: " s!"{key} in lakefile.toml must be an array of tables" remedy)

private def loadTomlFile (path : System.FilePath) (label : String) (remedy : NonEmptyText) :
    DoctrineM Lake.Toml.Table := do
  let txt ← tryIO "build-graph: " remedy (IO.FS.readFile path)
  let ictx := Lean.Parser.mkInputContext txt path.toString
  match ← (Lake.Toml.loadToml ictx).toIO' with
  | .ok t => return t
  | .error msgLog =>
    let msgs ← msgLog.toList.mapM (·.toString)
    throw (mkRefusal "build-graph: " s!"malformed TOML in {label}: {String.intercalate "; " msgs}" remedy)

private def optValToString : Lean.LeanOptionValue → String
  | .ofString s => s
  | .ofBool b   => toString b
  | .ofNat n    => toString n

private def decodeLeanOpts (opts : Array Lean.LeanOption) : Except String (List DecodedLeanOption) :=
  opts.toList.mapM fun o => do
    let k ← NonEmptyText.parse o.name.toString
    let v ← NonEmptyText.parse (optValToString o.value)
    pure { key := k, value := v }

private def parseNonEmptyList (xs : Array String) : Except String (List NonEmptyText) :=
  xs.toList.mapM NonEmptyText.parse

private def normalizeRelDir (p : System.FilePath) : String :=
  let s := p.toString.trimAscii.toString
  let parts := (s.splitOn "/").filter fun seg => !seg.isEmpty && seg != "."
  String.intercalate "/" parts

/-- Validate that a Lake `srcDir` or `buildDir` is strictly relative and contained inside the
    repository root (zero absolute paths, zero backslashes, zero `..` segments). -/
private def validateContainedRelDir (label : String) (p : System.FilePath)
    (remedy : NonEmptyText) : DoctrineM String := do
  let s := p.toString.trimAscii.toString
  if p.isAbsolute || s.startsWith "/" then
    throw (mkRefusal "build-graph: "
      s!"{label} '{s}' must be a relative path inside the repository root (absolute paths are forbidden)"
      remedy)
  if s.contains '\\' then
    throw (mkRefusal "build-graph: "
      s!"{label} '{s}' contains forbidden backslash path separator"
      remedy)
  let rawSegs := s.splitOn "/"
  if rawSegs.any (· == "..") then
    throw (mkRefusal "build-graph: "
      s!"{label} '{s}' contains forbidden parent-directory escape '..'"
      remedy)
  let parts := rawSegs.filter fun seg => !seg.isEmpty && seg != "."
  return String.intercalate "/" parts

/-- Verify that no prefix component of `relNorm` beneath `root` is a symlink or non-directory. -/
private def ensureNoSymlinkPrefix (label : String) (root : System.FilePath) (relNorm : String)
    (remedy : NonEmptyText) : DoctrineM Unit := do
  if relNorm.isEmpty then
    return ()
  let segs := (relNorm.splitOn "/").filter (!·.isEmpty)
  let mut cur := root
  for seg in segs do
    cur := cur / seg
    match ← probePathM "build-graph: " remedy cur with
    | .directory => pure ()
    | .absent => return ()
    | .symlink =>
      throw (mkRefusal "build-graph: "
        s!"{label} '{relNorm}' traverses a symlink at '{cur}' (forbidden)"
        remedy)
    | .regularFile | .other =>
      throw (mkRefusal "build-graph: "
        s!"{label} '{relNorm}' traverses a non-directory entry at '{cur}'"
        remedy)

private def joinNormRelDir (a b : String) : String :=
  if a.isEmpty then b
  else if b.isEmpty then a
  else a ++ "/" ++ b

private def moduleSlashed (modName : String) : String :=
  String.intercalate "/" (modName.splitOn ".")

private def moduleRelPathIn (srcDirNorm : String) (modName : String) : String :=
  joinNormRelDir srcDirNorm (moduleSlashed modName ++ ".lean")

private def moduleDirPrefixIn (srcDirNorm : String) (modName : String) : String :=
  joinNormRelDir srcDirNorm (moduleSlashed modName ++ "/")

private def relPathToModuleName (srcDirNorm : String) (relPath : String) : String :=
  let stripped :=
    if !srcDirNorm.isEmpty && relPath.startsWith (srcDirNorm ++ "/") then
      (relPath.drop (srcDirNorm.length + 1)).toString
    else relPath
  let noExt := if stripped.endsWith ".lean" then (stripped.dropEnd 5).toString else stripped
  String.intercalate "." ((noExt.splitOn "/").filter (fun s => !s.isEmpty))

private def moduleArtifactPath (dir : System.FilePath) (modName ext : String) : System.FilePath :=
  dir / (moduleSlashed modName ++ ext)

private def irDirForOleanDir (defaultIrDir defaultOleanDir modOleanDir : System.FilePath) : System.FilePath :=
  if modOleanDir == defaultOleanDir then defaultIrDir
  else
    match modOleanDir.parent.bind (·.parent) with
    | some pkgBuildDir => pkgBuildDir / "ir"
    | none => defaultIrDir

private def jsonOptValToString : Json → Option String
  | .str s => some s
  | .bool b => some (toString b)
  | .num n => some (toString n)
  | _ => none

private def verifyTraceAndOutputs (oleanDir : System.FilePath) (modName : String)
    (requireSynthetic : Bool) : DoctrineM (Option String) := do
  let tracePath := moduleArtifactPath oleanDir modName ".trace"
  let remedy := NonEmptyText.ofLiteral "run `lake build` so .olean and Lake trace metadata match compiled outputs"
  match ← probePathM "olean: " remedy tracePath with
  | .absent =>
    return some s!"{modName}: missing Lake trace metadata {tracePath}"
  | .directory | .symlink | .other =>
    return some s!"{modName}: Lake trace metadata {tracePath} is not a regular file"
  | .regularFile =>
    let txt ← tryIO "olean: " remedy (IO.FS.readFile tracePath)
    match Json.parse txt with
    | .error e => return some s!"{modName}: malformed JSON in {tracePath}: {e}"
    | .ok (.obj obj) =>
      if (jsonStr? obj "depHash").isNone then
        return some s!"{modName}: missing or empty 'depHash' in {tracePath}"
      if requireSynthetic && obj.get? "synthetic" != some (.bool true) then
        return some s!"{modName}: missing .setup.json and {tracePath} is not a valid synthetic Lake cache-restore trace"
      let outputsArr ← match obj.get? "outputs" with
        | some (.obj outs) =>
          match outs.get? "o" with
          | some (.arr xs) =>
            if xs.isEmpty then
              return some s!"{modName}: empty 'outputs.o' array in {tracePath}"
            else pure xs
          | _ => return some s!"{modName}: missing 'outputs.o' array in {tracePath}"
        | _ => return some s!"{modName}: missing 'outputs' object in {tracePath}"
      let modBase := moduleSlashed modName
      let mut sawOlean := false
      for entryJson in outputsArr do
        let .str entryStr := entryJson
          | return some s!"{modName}: non-string entry in 'outputs.o' of {tracePath}"
        let descr ← match Lake.ArtifactDescr.ofFilePath? (System.FilePath.mk entryStr) with
          | .ok d => pure d
          | .error e => return some s!"{modName}: malformed artifact descriptor '{entryStr}' in {tracePath}: {e}"
        if descr.ext.isEmpty || descr.ext.contains '/' || descr.ext.contains '\\' ||
            (descr.ext.splitOn "..").length > 1 then
          return some s!"{modName}: unsafe artifact extension '{descr.ext}' in {tracePath}"
        if descr.ext == "olean" then
          sawOlean := true
        let artPath := oleanDir / s!"{modBase}.{descr.ext}"
        match ← probePathM "olean: " remedy artPath with
        | .regularFile => pure ()
        | probe =>
          return some s!"{modName}: declared Lake output {artPath} is {probe.describe} (expected regular file)"
        let actualHash ← tryIO "olean: " remedy (Lake.computeBinFileHash artPath)
        if actualHash != descr.hash then
          return some s!"{modName}: .olean content-hash mismatch on {artPath} (actual={actualHash}, trace={descr.hash})"
      if !sawOlean then
        return some s!"{modName}: missing .olean entry in 'outputs.o' of {tracePath}"
      return none
    | .ok _ => return some s!"{modName}: non-object JSON in {tracePath}"

private def verifySetupJsonOptions (irDir oleanDir : System.FilePath) (modName : String) :
    DoctrineM (Option String) := do
  let setupPath := moduleArtifactPath irDir modName ".setup.json"
  let remedy := NonEmptyText.ofLiteral "run `lake build` so .olean and .setup.json reflect lakefile.toml options"
  match ← probePathM "olean: " remedy setupPath with
  | .absent =>
    -- When Lake restores a module from its content-addressed artifact cache (`LAKE_CACHE_DIR`),
    -- `.setup.json` is omitted and Lake writes a synthetic `.trace` binding `depHash` and `outputs.o`.
    verifyTraceAndOutputs oleanDir modName true
  | .directory | .symlink | .other =>
    return some s!"{modName}: Lake setup metadata {setupPath} is not a regular file"
  | .regularFile =>
    let txt ← tryIO "olean: " remedy (IO.FS.readFile setupPath)
    match Json.parse txt with
    | .error e => return some s!"{modName}: malformed JSON in {setupPath}: {e}"
    | .ok (.obj obj) =>
      if let some (.arr ps) := obj.get? "plugins" then
        if !ps.isEmpty then
          return some s!"{modName}: compiled with non-empty compiler plugins in {setupPath}"
      let some (.obj opts) := obj.get? "options"
        | return some s!"{modName}: missing 'options' object in {setupPath}"
      let checkBool (key : String) (expected : Bool) : Option String :=
        match opts.get? key with
        | some (.bool b) =>
          if b == expected then none
          else some s!"{modName}: compiled with {key}={b} (expected {expected})"
        | _ => some s!"{modName}: compiled without explicit {key}={expected} in .setup.json"
      let reqErrs := [
        checkBool "autoImplicit" false,
        checkBool "relaxedAutoImplicit" false,
        checkBool "warningAsError" true
      ].filterMap id
      let allowErrs := opts.toList.filterMap fun (k, v) =>
        match jsonOptValToString v with
        | none => some s!"{modName}: non-scalar option '{k}' in .setup.json"
        | some vs => (optionRejectionReason k vs).map fun why => s!"{modName}: {k}={vs} ({why})"
      let errs := reqErrs ++ allowErrs
      if !errs.isEmpty then
        return some (String.intercalate "; " errs)
      else
        verifyTraceAndOutputs oleanDir modName false
    | .ok _ => return some s!"{modName}: non-object JSON in {setupPath}"

private def findModuleOleanDir (oleanDirs : List System.FilePath) (modName : String)
    (remedy : NonEmptyText) : DoctrineM (Option System.FilePath) := do
  for dir in oleanDirs do
    if (← probePathM "olean: " remedy (moduleArtifactPath dir modName ".olean")) == .regularFile then
      return some dir
  return none

/-- Verify `.olean` presence on disk, run `lake --offline --no-build --rehash build` against an
    isolated empty writable `LAKE_CACHE_DIR`, and verify `.setup.json` strict options + `.trace`
    artifact content hashes across `mods`. -/
private def verifyModulesFreshAndOptions (ops : DoctrineOps)
    (root defaultIrDir defaultOleanDir : System.FilePath)
    (oleanDirs : List System.FilePath) (mods : List NonEmptyText) (mismatchScope : String)
    (oleanRemedy : NonEmptyText) : DoctrineM Unit := do
  let mut missing : List String := []
  let mut resolved : List (NonEmptyText × System.FilePath) := []
  for m in mods do
    match ← findModuleOleanDir oleanDirs m.raw oleanRemedy with
    | some dir => resolved := (m, dir) :: resolved
    | none =>
      let checkedPaths := oleanDirs.map fun d => (moduleArtifactPath d m.raw ".olean").toString
      missing := s!"{m.raw} (absent at {String.intercalate ", " checkedPaths})" :: missing
  if !missing.isEmpty then
    throw (mkRefusal "olean: "
      s!"stale or missing .olean artifact(s) on disk: {String.intercalate "; " missing.reverse}"
      oleanRemedy)

  let cacheParent ← liftIOExcept "olean: "
    (NonEmptyText.ofLiteral "set XDG_STATE_HOME or HOME to an absolute writable directory")
    (ops.resolveXdgStateSubdir "tmp")
  tryIO "olean: " oleanRemedy (IO.FS.createDirAll cacheParent)
  let pid ← IO.Process.getPID
  let ns ← IO.monoNanosNow
  let emptyCacheDir := cacheParent / s!"rehash-empty-cache-{pid}-{ns}"
  tryIO "olean: " oleanRemedy (IO.FS.createDirAll emptyCacheDir)
  let rehashArgs := #["--offline", "--no-build", "--rehash", "build"] ++ (mods.map (·.raw)).toArray
  let rehashRes ← ops.runLake rehashArgs (some root) #[("LAKE_CACHE_DIR", some emptyCacheDir.toString)]
  let cleanRes ← (IO.FS.removeDirAll emptyCacheDir).toBaseIO
  match rehashRes, cleanRes with
  | .error e, _ =>
    throw (mkRefusal "olean: " e oleanRemedy)
  | .ok (.exitedNonZero code stdout stderr), _ =>
    let detail := (stderr ++ "\n" ++ stdout).trimAscii.toString
    throw (mkRefusal "olean: "
      s!"stale or missing .olean artifact(s) detected by `lake --no-build --rehash build` (exit {code}): {detail}"
      oleanRemedy)
  | .ok (.exitedZero _ _), .error ce =>
    throw (mkRefusal "olean: " s!"failed removing isolated empty LAKE_CACHE_DIR {emptyCacheDir}: {ce}" oleanRemedy)
  | .ok (.exitedZero _ _), .ok () =>
    let mismatches := (← resolved.reverse.mapM fun (m, modOleanDir) =>
      verifySetupJsonOptions (irDirForOleanDir defaultIrDir defaultOleanDir modOleanDir) modOleanDir m.raw).filterMap id
    if !mismatches.isEmpty then
      throw (mkRefusal "olean: "
        s!".olean build-option mismatch detected{mismatchScope}: {String.intercalate "; " mismatches}"
        oleanRemedy)

private structure DecodedExophialSection where
  inspectionLib               : PackageName
  shellLib                    : PackageName
  metaLib                     : PackageName
  testLib                     : PackageName
  emitterLibs                 : List NonEmptyText
  chartModule                 : OptionalModuleName
  trampolineModule            : OptionalModuleName
  testHarnessModule           : OptionalModuleName
  canonicalCounterexampleDecl : OptionalModuleName
  boundaryEnums               : List NonEmptyText

private def decodeExophialSection (tbl : Lake.Toml.Table) (remedy : NonEmptyText) :
    DoctrineM DecodedExophialSection := do
  match tbl.find? `exophial with
  | none =>
    return {
      inspectionLib               := .unnamed
      shellLib                    := .unnamed
      metaLib                     := .unnamed
      testLib                     := .unnamed
      emitterLibs                 := []
      chartModule                 := .none
      trampolineModule            := .none
      testHarnessModule           := .none
      canonicalCounterexampleDecl := .none
      boundaryEnums               := []
    }
  | some (.table _ etbl) =>
    let mut insp : PackageName := .unnamed
    let mut shell : PackageName := .unnamed
    let mut metaLibName : PackageName := .unnamed
    let mut testLibName : PackageName := .unnamed
    let mut emitters : List NonEmptyText := []
    let mut chartMod : OptionalModuleName := .none
    let mut trampMod : OptionalModuleName := .none
    let mut harnessMod : OptionalModuleName := .none
    let mut canonDecl : OptionalModuleName := .none
    let mut bEnums : List NonEmptyText := []
    for (k, v) in etbl.items do
      match k.toString, v with
      | "inspectionLib", .string _ s =>
        let ne ← liftPure "build-graph: " remedy (NonEmptyText.parse s.trimAscii.toString)
        insp := .named ne
      | "shellLib", .string _ s =>
        let ne ← liftPure "build-graph: " remedy (NonEmptyText.parse s.trimAscii.toString)
        shell := .named ne
      | "metaLib", .string _ s =>
        let ne ← liftPure "build-graph: " remedy (NonEmptyText.parse s.trimAscii.toString)
        metaLibName := .named ne
      | "testLib", .string _ s =>
        let ne ← liftPure "build-graph: " remedy (NonEmptyText.parse s.trimAscii.toString)
        testLibName := .named ne
      | "emitterLibs", .array _ items =>
        let parsed ← items.toList.mapM fun
          | .string _ s => liftPure "build-graph: " remedy (NonEmptyText.parse s.trimAscii.toString)
          | _ => throw (mkRefusal "build-graph: "
              "every entry in [exophial].emitterLibs must be a non-empty string" remedy)
        emitters := dedupNonEmpty parsed
      | "chartModule", .string _ s =>
        let ne ← liftPure "build-graph: " remedy (NonEmptyText.parse s.trimAscii.toString)
        chartMod := .some ne
      | "trampolineModule", .string _ s =>
        let ne ← liftPure "build-graph: " remedy (NonEmptyText.parse s.trimAscii.toString)
        trampMod := .some ne
      | "testHarnessModule", .string _ s =>
        let ne ← liftPure "build-graph: " remedy (NonEmptyText.parse s.trimAscii.toString)
        harnessMod := .some ne
      | "canonicalCounterexampleDecl", .string _ s =>
        let ne ← liftPure "build-graph: " remedy (NonEmptyText.parse s.trimAscii.toString)
        canonDecl := .some ne
      | "boundaryEnums", .array _ items =>
        let parsed ← items.toList.mapM fun
          | .string _ s => liftPure "build-graph: " remedy (NonEmptyText.parse s.trimAscii.toString)
          | _ => throw (mkRefusal "build-graph: "
              "every entry in [exophial].boundaryEnums must be a non-empty string" remedy)
        bEnums := dedupNonEmpty parsed
      | key, _ =>
        throw (mkRefusal "build-graph: "
          s!"invalid or unknown key '{key}' in [exophial] section of lakefile.toml"
          remedy)
    return {
      inspectionLib               := insp
      shellLib                    := shell
      metaLib                     := metaLibName
      testLib                     := testLibName
      emitterLibs                 := emitters
      chartModule                 := chartMod
      trampolineModule            := trampMod
      testHarnessModule           := harnessMod
      canonicalCounterexampleDecl := canonDecl
      boundaryEnums               := bEnums
    }
  | some _ =>
    throw (mkRefusal "build-graph: " "[exophial] in lakefile.toml must be a TOML table" remedy)

private def resolveDepPath (baseDir : System.FilePath) (raw : String) : System.FilePath :=
  let t := raw.trimAscii.toString
  let p := System.FilePath.mk t
  if p.isAbsolute || t.startsWith "/" then p else baseDir / p

private def rejectLakefileLeanInDir (dir : System.FilePath) (label : String)
    (remedy : NonEmptyText) : DoctrineM Unit := do
  let lf := dir / "lakefile.lean"
  match ← probePathM "build-graph: " remedy lf with
  | .absent => pure ()
  | .regularFile | .directory | .symlink | .other =>
    throw (mkRefusal "build-graph: "
      s!"lakefile.lean is forbidden (Lake executes arbitrary Lean code in lakefile.lean) in {label} ({dir})"
      (NonEmptyText.ofLiteral "delete lakefile.lean and declare the build graph solely in lakefile.toml"))

private def checkAllowedConfigFile (scope cfgFile : String) : DoctrineM Unit := do
  if let some t := trimNonEmpty? cfgFile then
    if t != "lakefile.toml" then
      throw (mkRefusal "build-graph: "
        s!"lakefile.lean is forbidden: {scope} declares non-TOML configFile '{t}' (only 'lakefile.toml' is permitted)"
        (NonEmptyText.ofLiteral "delete lakefile.lean and declare all packages solely via lakefile.toml"))

private structure TomlRequireEntry where
  name   : Option String
  path   : Option String
  git    : Option String
  rev    : Option String
  subDir : Option String

private structure ManifestPkgEntry where
  name    : String
  pkgType : String
  dir     : Option String
  url     : Option String
  rev     : Option String
  subDir  : Option String

private def collectTomlRequireEntries (tbl : Lake.Toml.Table) (remedy : NonEmptyText) :
    DoctrineM (List TomlRequireEntry) := do
  let mut entries : List TomlRequireEntry := []
  for rtbl in (← decodeTomlTableArray tbl `require remedy) do
    for cfKey in #[`configFile, `config] do
      if let some cf := tomlStr? rtbl cfKey then
        checkAllowedConfigFile "[[require]]" cf
    let optStr (key : Lean.Name) (fieldLabel : String) : DoctrineM (Option String) := do
      match rtbl.find? key with
      | none => return none
      | some (.string _ s) => return trimNonEmpty? s
      | some _ =>
        throw (mkRefusal "build-graph: " s!"[[require]].{fieldLabel} in lakefile.toml must be a string" remedy)
    let name ← optStr `name "name"
    let path ← match ← optStr `path "path" with
      | some p => pure (some p)
      | none => optStr `dir "dir"
    let git ←
      match rtbl.find? `git with
      | none => pure none
      | some (.string _ s) => pure (trimNonEmpty? s)
      | some (.table _ gtbl) =>
        match gtbl.find? `url with
        | some (.string _ s) => pure (trimNonEmpty? s)
        | _ =>
          throw (mkRefusal "build-graph: " "[[require]].git table in lakefile.toml must contain string `url`" remedy)
      | some _ =>
        throw (mkRefusal "build-graph: " "[[require]].git in lakefile.toml must be a string or table" remedy)
    let rev ← optStr `rev "rev"
    let subDir ← optStr `subDir "subDir"
    entries := { name, path, git, rev, subDir } :: entries
  return entries.reverse

private def collectManifestDepEntries (baseDir manifestPath : System.FilePath) (remedy : NonEmptyText) :
    DoctrineM (List ManifestPkgEntry × Option System.FilePath) := do
  match ← probePathM "build-graph: " remedy manifestPath with
  | .absent => return ([], none)
  | .directory | .symlink | .other =>
    throw (mkRefusal "build-graph: "
      s!"Lake manifest {manifestPath} is not a regular file"
      remedy)
  | .regularFile =>
    let txt ← tryIO "build-graph: " remedy (IO.FS.readFile manifestPath)
    match Json.parse txt with
    | .error e =>
      throw (mkRefusal "build-graph: " s!"malformed JSON in {manifestPath}: {e}" remedy)
    | .ok (.obj obj) =>
      let pkgsDirRel := match jsonStr? obj "packagesDir" with | some s => s | none => ".lake/packages"
      let pkgsDir := resolveDepPath baseDir pkgsDirRel
      let mut entries : List ManifestPkgEntry := []
      match obj.get? "packages" with
      | none => pure ()
      | some (.arr ps) =>
        for entry in ps do
          let .obj pobj := entry
            | throw (mkRefusal "build-graph: " s!"non-object entry in 'packages' array of {manifestPath}" remedy)
          let pkgName := match jsonStr? pobj "name" with | some s => s | none => "<unnamed>"
          if let some cf := jsonStr? pobj "configFile" then
            checkAllowedConfigFile s!"{manifestPath} ({pkgName})" cf
          entries := {
            name    := pkgName
            pkgType := match jsonStr? pobj "type" with | some s => s | none => ""
            dir     := jsonStr? pobj "dir"
            url     := jsonStr? pobj "url"
            rev     := jsonStr? pobj "rev"
            subDir  := jsonStr? pobj "subDir"
          } :: entries
      | some _ =>
        throw (mkRefusal "build-graph: "
          s!"'packages' field in {manifestPath} must be a JSON array"
          remedy)
      return (entries.reverse, some pkgsDir)
    | .ok _ =>
      throw (mkRefusal "build-graph: " s!"non-object JSON in {manifestPath}" remedy)

/-- Extract a local filesystem path from a git URL if it uses `file://...` OR is a local path
    without a URI scheme (e.g. `/tmp/evil.git`, `./evil.git`, `../evil-dep`). Returns `none` for
    remote URLs (`https://...`, `ssh://...`, `git://...`, SCP-style `git@host:org/repo.git`). -/
private def extractLocalGitPath? (pkgDir : System.FilePath) (rawUrl : String) : Option System.FilePath :=
  let t := rawUrl.trimAscii.toString
  if t.isEmpty then none
  else if t.startsWith "file://" then
    let rest := (t.drop "file://".length).toString
    let stripped := if rest.startsWith "localhost/" then (rest.drop "localhost".length).toString else rest
    some (resolveDepPath pkgDir stripped)
  else if (t.splitOn "://").length > 1 then
    none
  else if t.startsWith "/" || t.startsWith "./" || t.startsWith "../" then
    some (resolveDepPath pkgDir t)
  else
    let firstSeg := match t.splitOn "/" with | s :: _ => s | [] => t
    if firstSeg.contains ':' then none
    else some (resolveDepPath pkgDir t)

/-- Resolve the `.git` directory for a local repository (supporting both non-bare `<repo>/.git`
    directories/worktree files AND bare git repositories `<repo>` with `HEAD` + `objects/`).
    Refuses symlinks fail-closed. -/
private def resolveGitDirForRepo (repoPath : System.FilePath) (label : String)
    (remedy : NonEmptyText) : DoctrineM (Option System.FilePath) := do
  match ← probePathM "build-graph: " remedy repoPath with
  | .absent => return none
  | .symlink =>
    throw (mkRefusal "build-graph: "
      s!"refusing symlinked git dependency {label} at '{repoPath}'"
      remedy)
  | .regularFile | .other =>
    throw (mkRefusal "build-graph: "
      s!"git dependency {label} at '{repoPath}' is not a directory"
      remedy)
  | .directory =>
    let dotGit := repoPath / ".git"
    match ← probePathM "build-graph: " remedy dotGit with
    | .directory => return some dotGit
    | .symlink =>
      throw (mkRefusal "build-graph: "
        s!"refusing symlinked .git entry in git dependency {label} at '{dotGit}'"
        remedy)
    | .regularFile =>
      let txt ← tryIO "build-graph: " remedy (IO.FS.readFile dotGit)
      let trimmed := txt.trimAscii.toString
      if trimmed.startsWith "gitdir:" then
        let rawTarget := (trimmed.drop "gitdir:".length).toString.trimAscii.toString
        let target := resolveDepPath repoPath rawTarget
        match ← probePathM "build-graph: " remedy target with
        | .directory => return some target
        | probe =>
          throw (mkRefusal "build-graph: "
            s!"gitdir target '{target}' for {label} is {probe.describe} (expected directory)"
            remedy)
      else
        throw (mkRefusal "build-graph: "
          s!"malformed .git file in git dependency {label} at '{dotGit}'"
          remedy)
    | .other =>
      throw (mkRefusal "build-graph: "
        s!"unexpected special file .git in git dependency {label} at '{dotGit}'"
        remedy)
    | .absent =>
      let headProbe ← probePathM "build-graph: " remedy (repoPath / "HEAD")
      let objsProbe ← probePathM "build-graph: " remedy (repoPath / "objects")
      match headProbe, objsProbe with
      | .regularFile, .directory => return some repoPath
      | _, _ => return none

/-- Inspect every path in commit/ref `rev` of `gitDir` via `git --git-dir=<gitDir> ls-tree -r --name-only <rev>`
    and refuse immediately if any `lakefile.lean` exists (or if `git ls-tree` fails). -/
private def rejectLakefileLeanInGitTree (ops : DoctrineOps) (gitDir : System.FilePath) (rev : String)
    (label : String) (remedy : NonEmptyText) : DoctrineM Unit := do
  let res ← liftIOExcept "build-graph: " remedy
    (ops.runGit #["--git-dir", gitDir.toString, "ls-tree", "-r", "--name-only", rev] none)
  match res with
  | .exitedNonZero code stdout stderr =>
    let detail := (stderr ++ "\n" ++ stdout).trimAscii.toString
    throw (mkRefusal "build-graph: "
      s!"cannot inspect git dependency {label} at rev '{rev}' via git ls-tree (exit {code}): {detail}"
      remedy)
  | .exitedZero stdout _ =>
    for line in stdout.splitOn "\n" do
      let p := line.trimAscii.toString
      if p == "lakefile.lean" || p.endsWith "/lakefile.lean" then
        throw (mkRefusal "build-graph: "
          s!"lakefile.lean is forbidden (Lake executes arbitrary Lean code in lakefile.lean) in git dependency {label} at rev '{rev}' ({p})"
          (NonEmptyText.ofLiteral "delete lakefile.lean and declare all packages solely via lakefile.toml"))

/-- Verify `HEAD` of materialized git checkout `gitDir` equals `expectedRev` (preventing `lake`
    from checking out a different revision during read-only `check`). -/
private def verifyMaterializedGitHead (ops : DoctrineOps) (gitDir : System.FilePath) (expectedRev : String)
    (label : String) (remedy : NonEmptyText) : DoctrineM Unit := do
  let res ← liftIOExcept "build-graph: " remedy
    (ops.runGit #["--git-dir", gitDir.toString, "rev-parse", "HEAD"] none)
  match res with
  | .exitedNonZero code stdout stderr =>
    let detail := (stderr ++ "\n" ++ stdout).trimAscii.toString
    throw (mkRefusal "build-graph: "
      s!"cannot read HEAD of materialized git dependency {label} (exit {code}): {detail}"
      remedy)
  | .exitedZero stdout _ =>
    let actual := stdout.trimAscii.toString
    if actual != expectedRev then
      throw (mkRefusal "build-graph: "
        s!"materialized git dependency {label} HEAD '{actual}' does not match lake-manifest.json rev '{expectedRev}' (run `lake build` before read-only check)"
        (NonEmptyText.ofLiteral "run `lake build` to synchronize materialized dependencies with lake-manifest.json"))

private def resolveTomlPkgsDir (baseDir : System.FilePath) (tbl : Lake.Toml.Table) : System.FilePath :=
  match trimNonEmpty? (decodeTomlD tbl `packagesDir ".lake/packages") with
  | some s => resolveDepPath baseDir s
  | none => baseDir / ".lake" / "packages"

private def listPackageSubdirsIfPresent (dir : System.FilePath) (remedy : NonEmptyText) :
    DoctrineM (List System.FilePath) := do
  match ← probePathM "build-graph: " remedy dir with
  | .absent | .regularFile | .other => return []
  | .directory | .symlink =>
    if !(← probeMetadataType "build-graph: " "Lake packages directory" remedy dir .dir) then
      return []
    let entries ← tryIO "build-graph: " remedy dir.readDir
    let mut dirs : List System.FilePath := []
    for entry in entries do
      let child := dir / entry.fileName
      if ← probeMetadataType "build-graph: " "Lake package entry" remedy child .dir then
        rejectLakefileLeanInDir child s!"Lake package directory '{child}'" remedy
        dirs := child :: dirs
    return dirs.reverse

/-- Fail-closed recursive check rejecting `lakefile.lean` in the root repo, every `[[require]]`
    dependency (path, local `file://`/bare/non-bare git repo via working tree + `git ls-tree`,
    or named package), every package listed in `lake-manifest.json` / `.lake/package-overrides.json`,
    and every entry under `packagesDir` / `.lake/packages`, AND refusing unmaterialized or
    rev-mismatched git dependencies BEFORE any `lake` subprocess is ever spawned (`DA-LEAN-01`). -/
private def checkNoLakefileLeanInDeps (ops : DoctrineOps) (root : System.FilePath)
    (rootTbl : Lake.Toml.Table) (rootPkgsDir : System.FilePath) (remedy : NonEmptyText) :
    DoctrineM Unit := do
  let visitedRef ← IO.mkRef ({} : Std.HashSet String)
  let rec inspectPkg (rem : Nat) (isRoot : Bool) (pkgDir : System.FilePath)
      (preloadedTbl? : Option Lake.Toml.Table) (preloadedPkgsDir? : Option System.FilePath) :
      DoctrineM Unit := do
    match rem with
    | 0 =>
      throw (mkRefusal "build-graph: "
        s!"dependency package nesting depth exceeded while inspecting '{pkgDir}' for forbidden lakefile.lean"
        remedy)
    | rem' + 1 =>
      let canonKey ← realPathKey pkgDir
      let visited ← visitedRef.get
      if visited.contains canonKey then
        return ()
      visitedRef.set (visited.insert canonKey)
      rejectLakefileLeanInDir pkgDir (if isRoot then "repository root" else s!"dependency package '{pkgDir}'") remedy
      let (tbl?, pkgsDir) ←
        match preloadedTbl? with
        | some t =>
          let pd := match preloadedPkgsDir? with
            | some d => d
            | none => pkgDir / ".lake" / "packages"
          pure (some t, pd)
        | none =>
          let depTomlPath := pkgDir / "lakefile.toml"
          if (← probePathM "build-graph: " remedy depTomlPath) == .regularFile then
            let t ← loadTomlFile depTomlPath s!"dependency {depTomlPath}" remedy
            pure (some t, resolveTomlPkgsDir pkgDir t)
          else
            pure (none, pkgDir / ".lake" / "packages")
      let reqEntries ← match tbl? with
        | some t => collectTomlRequireEntries t remedy
        | none => pure []
      let (manifestEntries, manifestPkgsDir?) ←
        collectManifestDepEntries pkgDir (pkgDir / "lake-manifest.json") remedy
      let (overrideEntries, overridePkgsDir?) ←
        collectManifestDepEntries pkgDir (pkgDir / ".lake" / "package-overrides.json") remedy
      let effPkgsDir := match manifestPkgsDir? with | some d => d | none => pkgsDir
      let manifestByName : Std.HashMap String ManifestPkgEntry :=
        manifestEntries.foldl (init := {}) fun m e => m.insert e.name e
      let overrideByName : Std.HashMap String ManifestPkgEntry :=
        overrideEntries.foldl (init := {}) fun m e => m.insert e.name e
      let inspectGitDep (depName : Option String) (rawUrl : String) (tomlRev? manifestRev? subDir? : Option String) :
          DoctrineM Unit := do
        let label := match depName with | some n => s!"'{n}' ({rawUrl})" | none => s!"({rawUrl})"
        let revsRaw := dedupList ([tomlRev?, manifestRev?].filterMap id)
        let revsToCheck := if revsRaw.isEmpty then ["HEAD"] else revsRaw
        let pathOverrideDir? : Option System.FilePath :=
          depName.bind fun nm =>
            match overrideByName.get? nm with
            | some ov =>
              if ov.pkgType == "path" then
                some (match ov.dir with | some d => resolveDepPath pkgDir d | none => effPkgsDir / nm)
              else none
            | none => none
        match pathOverrideDir? with
        | some ovDir =>
          -- Offline path override (e.g. Nix/Podman `.lake/package-overrides.json`): verify the
          -- materialized override directory strictly, and also inspect `localRepo` if present on disk.
          match ← probePathM "build-graph: " remedy ovDir with
          | .directory =>
            rejectLakefileLeanInDir ovDir s!"path-overridden dependency {label}" remedy
            if let some sd := subDir? then
              rejectLakefileLeanInDir (ovDir / sd) s!"path-overridden dependency {label} subDir '{sd}'" remedy
          | .symlink =>
            throw (mkRefusal "build-graph: "
              s!"refusing symlinked path-override directory '{ovDir}' for {label}"
              remedy)
          | probe =>
            throw (mkRefusal "build-graph: "
              s!"path-overridden dependency {label} directory '{ovDir}' is {probe.describe} (expected directory)"
              remedy)
          if let some localRepo := extractLocalGitPath? pkgDir rawUrl then
            match ← probePathM "build-graph: " remedy localRepo with
            | .absent => pure ()
            | _ =>
              rejectLakefileLeanInDir localRepo s!"local git dependency {label}" remedy
              if let some sd := subDir? then
                rejectLakefileLeanInDir (localRepo / sd) s!"local git dependency {label} subDir '{sd}'" remedy
              if let some gd ← resolveGitDirForRepo localRepo label remedy then
                for r in revsToCheck do
                  rejectLakefileLeanInGitTree ops gd r label remedy
        | none =>
          -- 1. If the git URL points to a local path (`file://...` or bare/non-bare local path),
          --    inspect BOTH its working tree and `git --git-dir=... ls-tree` BEFORE running Lake.
          if let some localRepo := extractLocalGitPath? pkgDir rawUrl then
            rejectLakefileLeanInDir localRepo s!"local git dependency {label}" remedy
            if let some sd := subDir? then
              rejectLakefileLeanInDir (localRepo / sd) s!"local git dependency {label} subDir '{sd}'" remedy
            match ← resolveGitDirForRepo localRepo label remedy with
            | none =>
              throw (mkRefusal "build-graph: "
                s!"local git dependency {label} at '{localRepo}' is missing or not a valid git repository"
                remedy)
            | some gd =>
              for r in revsToCheck do
                rejectLakefileLeanInGitTree ops gd r label remedy
          -- 2. Refuse unmaterialized git dependencies (read-only `check` must never clone!),
          --    verify materialized checkout has zero `lakefile.lean` in working tree or target revs,
          --    and verify HEAD matches `lake-manifest.json` rev (when declared).
          if let some nm := depName then
            let matDir := effPkgsDir / nm
            match ← probePathM "build-graph: " remedy matDir with
            | .absent =>
              throw (mkRefusal "build-graph: "
                s!"unmaterialized git dependency {label} (missing '{matDir}'; run `lake update && lake build` before read-only check)"
                (NonEmptyText.ofLiteral "run `lake update && lake build` so all dependencies are materialized before read-only inspection"))
            | .symlink =>
              throw (mkRefusal "build-graph: "
                s!"refusing symlinked dependency directory '{matDir}' for {label}"
                remedy)
            | .regularFile | .other =>
              throw (mkRefusal "build-graph: "
                s!"dependency path '{matDir}' for {label} is not a directory"
                remedy)
            | .directory =>
              rejectLakefileLeanInDir matDir s!"materialized git dependency {label}" remedy
              if let some sd := subDir? then
                rejectLakefileLeanInDir (matDir / sd) s!"materialized git dependency {label} subDir '{sd}'" remedy
              if let some mgd ← resolveGitDirForRepo matDir s!"materialized {label}" remedy then
                rejectLakefileLeanInGitTree ops mgd "HEAD" s!"materialized {label}" remedy
                for r in revsToCheck do
                  rejectLakefileLeanInGitTree ops mgd r s!"materialized {label}" remedy
                if let some mrev := manifestRev? then
                  verifyMaterializedGitHead ops mgd mrev label remedy
      let mut reqDirs : List System.FilePath := []
      for req in reqEntries do
        if let some rawPath := req.path then
          let dp := resolveDepPath pkgDir rawPath
          reqDirs := dp :: reqDirs
          if let some sd := req.subDir then
            reqDirs := (dp / sd) :: reqDirs
        if let some nm := req.name then
          let dp := effPkgsDir / nm
          reqDirs := dp :: reqDirs
          if let some sd := req.subDir then
            reqDirs := (dp / sd) :: reqDirs
        if let some rawGit := req.git then
          let mrev? := req.name.bind fun nm => (manifestByName.get? nm).bind (·.rev)
          inspectGitDep req.name rawGit req.rev mrev? req.subDir
      let mut manifestDirs : List System.FilePath := []
      for me in manifestEntries ++ overrideEntries do
        let baseDir : System.FilePath :=
          if me.pkgType == "path" then
            match me.dir with
            | some d => resolveDepPath pkgDir d
            | none => effPkgsDir / me.name
          else
            effPkgsDir / me.name
        manifestDirs := baseDir :: manifestDirs
        if let some sd := me.subDir then
          manifestDirs := (baseDir / sd) :: manifestDirs
        if me.pkgType == "git" then
          if let some u := me.url then
            inspectGitDep (some me.name) u none me.rev me.subDir
      let defaultPkgsDir := pkgDir / ".lake" / "packages"
      let scanRoots := dedupList ([pkgsDir, defaultPkgsDir] ++ ([manifestPkgsDir?, overridePkgsDir?].filterMap id))
      let mut pkgDirEntries : List System.FilePath := []
      for sr in scanRoots do
        let ents ← listPackageSubdirsIfPresent sr remedy
        pkgDirEntries := pkgDirEntries ++ ents
      let nextDirs := reqDirs.reverse ++ manifestDirs.reverse ++ pkgDirEntries
      for dep in nextDirs do
        inspectPkg rem' false dep none none
  inspectPkg 32 true root (some rootTbl) (some rootPkgsDir)

/-- Extract `[exophial]` / `[aspergillus]` non-pure lib names (`shellLib`, `metaLib`, `testLib`)
    declared in a dependency's `lakefile.toml` (`INV-ARCH-01`, `W5c`). -/
private def decodeDepShellLibNames (tbl : Lake.Toml.Table) : List String :=
  let fromKey (stbl : Lake.Toml.Table) (key : Lean.Name) : List String :=
    match stbl.find? key with
    | some (.string _ s) => match trimNonEmpty? s with | some t => [t] | none => []
    | _ => []
  let fromSec (secName : Lean.Name) : List String :=
    match tbl.find? secName with
    | some (.table _ stbl) =>
      fromKey stbl `shellLib ++ fromKey stbl `metaLib ++ fromKey stbl `testLib
    | _ => []
  dedupList (fromSec `exophial ++ fromSec `aspergillus)

/-- Recursively discover `shellLib` roots and modules declared by every materialized `[[require]]`
    dependency (local `path`, materialized `.lake/packages/<name>`, and `.lake/package-overrides.json`),
    so root pure core modules importing a dependency's shell library trigger `pureImportsShell`
    (`INV-ARCH-01`). -/
private def collectDepShellModules (root : System.FilePath) (rootTbl : Lake.Toml.Table)
    (rootPkgsDir : System.FilePath) (remedy : NonEmptyText) :
    DoctrineM (List NonEmptyText × List NonEmptyText) := do
  let visitedRef ← IO.mkRef ({} : Std.HashSet String)
  let rootsRef ← IO.mkRef ([] : List String)
  let modsRef ← IO.mkRef ([] : List String)
  let rec walkDep (rem : Nat) (isRoot : Bool) (pkgDir : System.FilePath)
      (preloadedTbl? : Option Lake.Toml.Table) (preloadedPkgsDir? : Option System.FilePath) :
      DoctrineM Unit := do
    match rem with
    | 0 => return ()
    | rem' + 1 =>
      let canonKey ← realPathKey pkgDir
      let visited ← visitedRef.get
      if visited.contains canonKey then
        return ()
      visitedRef.set (visited.insert canonKey)
      let (tbl?, pkgsDir) ←
        match preloadedTbl? with
        | some t =>
          let pd := match preloadedPkgsDir? with
            | some d => d
            | none => pkgDir / ".lake" / "packages"
          pure (some t, pd)
        | none =>
          let depTomlPath := pkgDir / "lakefile.toml"
          if (← probePathM "build-graph: " remedy depTomlPath) == .regularFile then
            let txt ← tryIO "build-graph: " remedy (IO.FS.readFile depTomlPath)
            let ictx := Lean.Parser.mkInputContext txt depTomlPath.toString
            match ← (Lake.Toml.loadToml ictx).toIO' with
            | .ok parsed => pure (some parsed, resolveTomlPkgsDir pkgDir parsed)
            | .error _ => pure (none, pkgDir / ".lake" / "packages")
          else
            pure (none, pkgDir / ".lake" / "packages")
      if !isRoot then
        if let some t := tbl? then
          let depShellNames := decodeDepShellLibNames t
          if !depShellNames.isEmpty then
            let depPkgName := (decodeTomlD t `name "").trimAscii.toString
            let depPkgSrcDir :=
              match (@Lake.PackageConfig.decodeToml depPkgName.toName depPkgName.toName t).run #[] with
              | .ok cfg _ => normalizeRelDir cfg.srcDir
              | .error e _ => nomatch e
            if let some (.array _ items) := t.find? `lean_lib then
              for item in items do
                if let .table _ ltbl := item then
                  let lNameStr := (decodeTomlD ltbl `name "").trimAscii.toString
                  if depShellNames.contains lNameStr then
                    let (libCfg, libErrs) :=
                      match (@Lake.LeanLibConfig.decodeToml lNameStr.toName ltbl).run #[] with
                      | .ok cfg errs => (cfg, errs)
                      | .error e _ => nomatch e
                    if libErrs.isEmpty then
                      for r in libCfg.roots do
                        let rs := r.toString
                        if !rs.isEmpty then
                          rootsRef.modify (rs :: ·)
                          modsRef.modify (rs :: ·)
                      let libSrcNorm := normalizeRelDir libCfg.srcDir
                      let effSrcNorm := joinNormRelDir depPkgSrcDir libSrcNorm
                      let effSrcDir := if effSrcNorm.isEmpty then pkgDir else pkgDir / effSrcNorm
                      for g in libCfg.globs do
                        let _ ← (g.forEachModuleIn effSrcDir (fun m =>
                          modsRef.modify (m.toString :: ·)) : IO Unit).toBaseIO
      let reqEntries ← match tbl? with
        | some t => collectTomlRequireEntries t remedy
        | none => pure []
      let (manifestEntries, manifestPkgsDir?) ←
        collectManifestDepEntries pkgDir (pkgDir / "lake-manifest.json") remedy
      let (overrideEntries, _) ←
        collectManifestDepEntries pkgDir (pkgDir / ".lake" / "package-overrides.json") remedy
      let effPkgsDir := match manifestPkgsDir? with | some d => d | none => pkgsDir
      let mut nextDirs : List System.FilePath := []
      for req in reqEntries do
        if let some rawPath := req.path then
          let dp := resolveDepPath pkgDir rawPath
          nextDirs := dp :: nextDirs
          if let some sd := req.subDir then
            nextDirs := (dp / sd) :: nextDirs
        if let some nm := req.name then
          let dp := effPkgsDir / nm
          nextDirs := dp :: nextDirs
          if let some sd := req.subDir then
            nextDirs := (dp / sd) :: nextDirs
      for me in manifestEntries ++ overrideEntries do
        let baseDir : System.FilePath :=
          if me.pkgType == "path" then
            match me.dir with
            | some d => resolveDepPath pkgDir d
            | none => effPkgsDir / me.name
          else
            effPkgsDir / me.name
        nextDirs := baseDir :: nextDirs
        if let some sd := me.subDir then
          nextDirs := (baseDir / sd) :: nextDirs
      for dep in nextDirs.reverse do
        walkDep rem' false dep none none
  walkDep 32 true root (some rootTbl) (some rootPkgsDir)
  let rawRoots := dedupList (← rootsRef.get).reverse
  let rawMods := dedupList (← modsRef.get).reverse
  let rootsNE ← liftPure "build-graph: " remedy (parseNonEmptyList rawRoots.toArray)
  let modsNE ← liftPure "build-graph: " remedy (parseNonEmptyList rawMods.toArray)
  return (rootsNE, modsNE)

private def collectNativeExtras (dynlibs plugins : Lake.TargetArray Lake.Dynlib)
    (linkObjs : Lake.TargetArray System.FilePath) (linkLibs : Lake.TargetArray Lake.Dynlib)
    (needs : Array Lake.PartialBuildKey := #[]) : Except String (List NonEmptyText) :=
  let raw : Array String :=
    (plugins.map fun p => s!"plugins:{p.key.toString}") ++
    (dynlibs.map fun d => s!"dynlibs:{d.key.toString}") ++
    (linkObjs.map fun o => s!"moreLinkObjs:{o.key.toString}") ++
    (linkLibs.map fun l => s!"moreLinkLibs:{l.key.toString}") ++
    (needs.map fun n => s!"needs:{n.toString}")
  parseNonEmptyList raw

private def decodeExternLibs (tbl : Lake.Toml.Table) (remedy : NonEmptyText) :
    DoctrineM (List NonEmptyText) := do
  let mut names : List String := []
  for etbl in (← decodeTomlTableArray tbl `extern_lib remedy) do
    let some nm := trimNonEmpty? (decodeTomlD etbl `name "")
      | throw (mkRefusal "build-graph: " "[[extern_lib]] missing required `name` field in lakefile.toml" remedy)
    names := nm :: names
  liftPure "build-graph: " remedy (parseNonEmptyList names.reverse.toArray)

/-- Verify `lean-toolchain` exists as a regular file, is non-empty, and matches the running Lean
    toolchain version (`Lean.versionString`). -/
private def verifyLeanToolchain (root : System.FilePath) (remedy : NonEmptyText) : DoctrineM Unit := do
  let repoPathStr := root.toString
  let toolchainPath := root / "lean-toolchain"
  match ← probePathM "build-graph: " remedy toolchainPath with
  | .regularFile =>
    let raw ← tryIO "build-graph: " remedy (IO.FS.readFile toolchainPath)
    let trimmed := raw.trimAscii.toString
    if trimmed.isEmpty then
      throw (mkRefusal "build-graph: "
        s!"lean-toolchain is empty in {repoPathStr} (expected Lean {Lean.versionString})"
        remedy)
    let tag := match trimmed.splitOn ":" with
      | [_, t] => t.trimAscii.toString
      | [single] => single.trimAscii.toString
      | _ => ""
    let ver := if tag.startsWith "v" then (tag.drop 1).toString else tag
    if ver != Lean.versionString then
      throw (mkRefusal "build-graph: "
        s!"lean-toolchain '{trimmed}' does not match running Lean toolchain version '{Lean.versionString}'"
        remedy)
  | .absent =>
    throw (mkRefusal "build-graph: " s!"missing required lean-toolchain file in {repoPathStr} (fail-closed)" remedy)
  | .directory | .symlink | .other =>
    throw (mkRefusal "build-graph: " s!"lean-toolchain is not a regular file in {repoPathStr}" remedy)

private def resolveTargetSrcDir (label : String) (root : System.FilePath) (pkgSrcDirNorm : String)
    (srcDir : System.FilePath) (remedy : NonEmptyText) : DoctrineM String := do
  let eff := joinNormRelDir pkgSrcDirNorm (← validateContainedRelDir label srcDir remedy)
  ensureNoSymlinkPrefix label root eff remedy
  return eff

private def claimTargetModules (effSrcNorm : String) (matchedRelPaths extraModNames : List String)
    (claimedRel : Std.HashSet String) (modToRel : Std.HashMap String String) :
    List String × Std.HashSet String × Std.HashMap String String :=
  let (modsRev, seen, claimed, m2r) := matchedRelPaths.foldl
    (init := ([], ({} : Std.HashSet String), claimedRel, modToRel)) fun (acc, seen, cl, mp) rel =>
      let cl' := cl.insert rel
      let mn := relPathToModuleName effSrcNorm rel
      if !mn.isEmpty && !seen.contains mn then (mn :: acc, seen.insert mn, cl', mp.insert mn rel)
      else (acc, seen, cl', mp)
  let (modsRev', _, claimed', m2r') := extraModNames.foldl
    (init := (modsRev, seen, claimed, m2r)) fun (acc, s, cl, mp) gm =>
      let rel := moduleRelPathIn effSrcNorm gm
      let cl' := cl.insert rel
      if !gm.isEmpty && !s.contains gm then (gm :: acc, s.insert gm, cl', mp.insert gm rel)
      else (acc, s, cl', mp)
  (modsRev'.reverse, claimed', m2r')

/-- Decode `lakefile.toml` through Lake's own TOML decoders, verify `lean-toolchain`, refuse
    `lakefile.lean` in the root repo and all transitive dependencies (including offline
    `.lake/package-overrides.json`), and return `none` strictly when neither `lakefile.toml` nor
    any `.lean` source file exists in `repoRoot`. -/
def discoverBuildGraphWith (ops : DoctrineOps) (repoRoot : System.FilePath) :
    ExceptT Refusal IO (Option DiscoveredBuildGraph) := do
  let repoPathStr := repoRoot.toString
  let lakefilePath := repoRoot / "lakefile.toml"
  let lakefileLeanPath := repoRoot / "lakefile.lean"
  let lakeRemedy := NonEmptyText.ofLiteral "ensure lakefile.toml and lean-toolchain are valid and up-to-date"
  let walkRemedy := NonEmptyText.ofLiteral "ensure repository directories are readable and remove symlinked directories or symlinked .lean files"

  match ← probePathM "build-graph: " lakeRemedy lakefileLeanPath with
  | .absent => pure ()
  | .regularFile | .directory | .symlink | .other =>
    throw (mkRefusal "build-graph: "
      s!"lakefile.lean is forbidden (Lake prioritizes lakefile.lean over lakefile.toml) in {repoPathStr}"
      (NonEmptyText.ofLiteral "delete lakefile.lean and declare the build graph solely in lakefile.toml"))

  match ← probePathM "build-graph: " lakeRemedy lakefilePath with
  | .absent =>
    let allLeanRel ← liftIOExcept "repo-walk: " walkRemedy (ops.listRepoLeanFiles repoRoot)
    if !allLeanRel.isEmpty then
      throw (mkRefusal "build-graph: "
        s!"Lean source files present without lakefile.toml in {repoPathStr} (fail-closed)"
        (NonEmptyText.ofLiteral "add a strict lakefile.toml declaring your Lean targets and options"))
    return none
  | .directory | .symlink | .other =>
    throw (mkRefusal "build-graph: "
      s!"lakefile.toml is not a regular file in {repoPathStr}"
      lakeRemedy)
  | .regularFile =>
    verifyLeanToolchain repoRoot lakeRemedy
    let allLeanRel ← liftIOExcept "repo-walk: " walkRemedy (ops.listRepoLeanFiles repoRoot)
    let tbl ← loadTomlFile lakefilePath "lakefile.toml" lakeRemedy

    let pkgNameStr := (decodeTomlD tbl `name "").trimAscii.toString
    let pkgNameLean := pkgNameStr.toName
    let pkgCfg ← runTomlDecode "package" lakeRemedy (@Lake.PackageConfig.decodeToml pkgNameLean pkgNameLean tbl)

    -- Refuse `lakefile.lean` in every `[[require]]` / `lake-manifest.json` / `.lake/package-overrides.json` /
    -- `packagesDir` dependency (and local/bare git dependencies) BEFORE any `lake` subprocess can be invoked.
    let resolvedPkgsDir := resolveDepPath repoRoot pkgCfg.packagesDir.toString
    checkNoLakefileLeanInDeps ops repoRoot tbl resolvedPkgsDir lakeRemedy
    let (depShellRoots, depShellModules) ← collectDepShellModules repoRoot tbl resolvedPkgsDir lakeRemedy
    let externLibs ← decodeExternLibs tbl lakeRemedy

    let parseOptPkgName (s : String) : DoctrineM PackageName := do
      match trimNonEmpty? s with
      | none => pure .unnamed
      | some t => pure (.named (← liftPure "build-graph: " lakeRemedy (NonEmptyText.parse t)))

    let packageName ← parseOptPkgName pkgNameStr
    let testDriver ← parseOptPkgName pkgCfg.testDriver
    let defaultTargets ← liftPure "build-graph: " lakeRemedy
      (parseNonEmptyList (decodeTomlD tbl `defaultTargets (#[] : Array String)))
    let exophialSec ← decodeExophialSection tbl lakeRemedy
    let inspectionLib := exophialSec.inspectionLib
    let shellLib := exophialSec.shellLib
    let metaLib := exophialSec.metaLib
    let testLib := exophialSec.testLib
    let emitterLibs := exophialSec.emitterLibs
    let pkgLeanOptions ← liftPure "build-graph: " lakeRemedy (decodeLeanOpts pkgCfg.leanOptions)
    let pkgMoreLeanArgs ← liftPure "build-graph: " lakeRemedy (parseNonEmptyList pkgCfg.moreLeanArgs)
    let pkgWeakLeanArgs ← liftPure "build-graph: " lakeRemedy (parseNonEmptyList pkgCfg.weakLeanArgs)
    let pkgMoreLeancArgs ← liftPure "build-graph: " lakeRemedy (parseNonEmptyList pkgCfg.moreLeancArgs)
    let pkgWeakLeancArgs ← liftPure "build-graph: " lakeRemedy (parseNonEmptyList pkgCfg.weakLeancArgs)
    let pkgMoreLinkArgs ← liftPure "build-graph: " lakeRemedy (parseNonEmptyList pkgCfg.moreLinkArgs)
    let pkgWeakLinkArgs ← liftPure "build-graph: " lakeRemedy (parseNonEmptyList pkgCfg.weakLinkArgs)
    let pkgPrecompileMode : PrecompileMode :=
      if pkgCfg.precompileModules || pkgCfg.precompileImports then .enabled else .disabled
    let pkgExtraDepTargets ← liftPure "build-graph: " lakeRemedy
      (parseNonEmptyList (pkgCfg.extraDepTargets.map (·.toString)))
    let pkgNativeExtras ← liftPure "build-graph: " lakeRemedy
      (collectNativeExtras pkgCfg.dynlibs pkgCfg.plugins pkgCfg.moreLinkObjs pkgCfg.moreLinkLibs)
    let pkgSrcDirNorm ← resolveTargetSrcDir "package srcDir" repoRoot "" pkgCfg.srcDir lakeRemedy
    let buildDirNorm ← resolveTargetSrcDir "package buildDir" repoRoot "" pkgCfg.buildDir lakeRemedy
    let resolvedBuildDir := if buildDirNorm.isEmpty then repoRoot else repoRoot / buildDirNorm

    let mut allSrcDirs : List String := [pkgSrcDirNorm]
    let mut modToRel : Std.HashMap String String := {}
    let mut claimedRel : Std.HashSet String := {}
    let mut libs : List LibTargetSnapshot := []
    let mut checkedMods : List NonEmptyText := []
    let mut buildTargets : List String := []

    for ltbl in (← decodeTomlTableArray tbl `lean_lib lakeRemedy) do
      let some lNameStr := trimNonEmpty? (decodeTomlD ltbl `name "")
        | throw (mkRefusal "build-graph: " "[[lean_lib]] missing required `name` field in lakefile.toml" lakeRemedy)
      let libCfg ← runTomlDecode s!"[[lean_lib]] {lNameStr}" lakeRemedy
        (@Lake.LeanLibConfig.decodeToml lNameStr.toName ltbl)
      let effSrcNorm ← resolveTargetSrcDir s!"[[lean_lib]] {lNameStr} srcDir" repoRoot pkgSrcDirNorm libCfg.srcDir lakeRemedy
      allSrcDirs := effSrcNorm :: allSrcDirs
      let effSrcDir := if effSrcNorm.isEmpty then repoRoot else repoRoot / effSrcNorm
      let globModsRef ← IO.mkRef (#[] : Array String)
      for g in libCfg.globs do
        tryIO "build-graph: " lakeRemedy do
          g.forEachModuleIn effSrcDir fun m => globModsRef.modify (·.push m.toString)
      let rootStrs := libCfg.roots.toList.map (·.toString)
      let matchedRelPaths := allLeanRel.filter fun rel =>
        rootStrs.any fun r => rel == moduleRelPathIn effSrcNorm r || rel.startsWith (moduleDirPrefixIn effSrcNorm r)
      let (libModNames, cl', m2r') :=
        claimTargetModules effSrcNorm matchedRelPaths (← globModsRef.get).toList claimedRel modToRel
      claimedRel := cl'
      modToRel := m2r'
      if libModNames.isEmpty then
        throw (mkRefusal "build-graph: "
          s!"declared [[lean_lib]] target '{lNameStr}' (roots={rootStrs}, srcDir='{effSrcNorm}') has zero .lean source files"
          (NonEmptyText.ofLiteral "add .lean modules for declared [[lean_lib]] targets or remove unused entries from lakefile.toml"))
      let libNameNE ← liftPure "build-graph: " lakeRemedy (NonEmptyText.parse lNameStr)
      let libRootsNE ← liftPure "build-graph: " lakeRemedy (parseNonEmptyList rootStrs.toArray)
      let libModsNE ← liftPure "build-graph: " lakeRemedy (parseNonEmptyList libModNames.toArray)
      let libOpts ← liftPure "build-graph: " lakeRemedy (decodeLeanOpts libCfg.leanOptions)
      let libMore ← liftPure "build-graph: " lakeRemedy (parseNonEmptyList libCfg.moreLeanArgs)
      let libWeak ← liftPure "build-graph: " lakeRemedy (parseNonEmptyList libCfg.weakLeanArgs)
      let libMoreLeanc ← liftPure "build-graph: " lakeRemedy (parseNonEmptyList libCfg.moreLeancArgs)
      let libWeakLeanc ← liftPure "build-graph: " lakeRemedy (parseNonEmptyList libCfg.weakLeancArgs)
      let libMoreLink ← liftPure "build-graph: " lakeRemedy (parseNonEmptyList libCfg.moreLinkArgs)
      let libWeakLink ← liftPure "build-graph: " lakeRemedy (parseNonEmptyList libCfg.weakLinkArgs)
      let libPrecompile : PrecompileMode :=
        if libCfg.precompileModules || libCfg.precompileLibrary || libCfg.precompileImports then .enabled else .disabled
      let libExtraDeps ← liftPure "build-graph: " lakeRemedy
        (parseNonEmptyList (libCfg.extraDepTargets.map (·.toString)))
      let libNativeExtras ← liftPure "build-graph: " lakeRemedy
        (collectNativeExtras libCfg.dynlibs libCfg.plugins libCfg.moreLinkObjs libCfg.moreLinkLibs libCfg.needs)
      libs := {
        name            := libNameNE
        roots           := libRootsNE
        modules         := libModsNE
        leanOptions     := libOpts
        moreLeanArgs    := libMore
        weakLeanArgs    := libWeak
        moreLeancArgs   := libMoreLeanc
        weakLeancArgs   := libWeakLeanc
        moreLinkArgs    := libMoreLink
        weakLinkArgs    := libWeakLink
        precompileMode  := libPrecompile
        extraDepTargets := libExtraDeps
        nativeExtras    := libNativeExtras
      } :: libs
      let isTestLib := match testLib with | .named t => t.raw == lNameStr | .unnamed => false
      if !isTestLib then
        checkedMods := checkedMods ++ libModsNE
        buildTargets := lNameStr :: (libModNames.reverse ++ buildTargets)

    let mut exes : List ExeTargetSnapshot := []
    for etbl in (← decodeTomlTableArray tbl `lean_exe lakeRemedy) do
      let some eNameStr := trimNonEmpty? (decodeTomlD etbl `name "")
        | throw (mkRefusal "build-graph: " "[[lean_exe]] missing required `name` field in lakefile.toml" lakeRemedy)
      let exeCfg ← runTomlDecode s!"[[lean_exe]] {eNameStr}" lakeRemedy
        (@Lake.LeanExeConfig.decodeToml eNameStr.toName etbl)
      let effSrcNorm ← resolveTargetSrcDir s!"[[lean_exe]] {eNameStr} srcDir" repoRoot pkgSrcDirNorm exeCfg.srcDir lakeRemedy
      allSrcDirs := effSrcNorm :: allSrcDirs
      let rootModStr := exeCfg.root.toString
      let isTestDriver := match testDriver with | .named td => td.raw == eNameStr | .unnamed => false
      let matchedRelPaths := allLeanRel.filter fun rel =>
        rel == moduleRelPathIn effSrcNorm rootModStr || rel.startsWith (moduleDirPrefixIn effSrcNorm rootModStr)
      if isTestDriver && (rootModStr == "Tests" || rootModStr.startsWith "Tests.") then
        for rel in allLeanRel do
          if rel == moduleRelPathIn effSrcNorm "Tests" || rel.startsWith (moduleDirPrefixIn effSrcNorm "Tests") then
            claimedRel := claimedRel.insert rel
      let (exeModNames, cl', m2r') :=
        claimTargetModules effSrcNorm matchedRelPaths [] claimedRel modToRel
      claimedRel := cl'
      modToRel := m2r'
      if !isTestDriver && exeModNames.isEmpty then
        throw (mkRefusal "build-graph: "
          s!"declared production [[lean_exe]] '{eNameStr}' (root={rootModStr}, srcDir='{effSrcNorm}') has zero .lean source files"
          (NonEmptyText.ofLiteral "add the root .lean module for each production [[lean_exe]] in lakefile.toml"))
      let exeNameNE ← liftPure "build-graph: " lakeRemedy (NonEmptyText.parse eNameStr)
      let exeRootNE ← liftPure "build-graph: " lakeRemedy (NonEmptyText.parse rootModStr)
      let exeModsNE ← liftPure "build-graph: " lakeRemedy (parseNonEmptyList exeModNames.toArray)
      let exeOpts ← liftPure "build-graph: " lakeRemedy (decodeLeanOpts exeCfg.leanOptions)
      let exeMore ← liftPure "build-graph: " lakeRemedy (parseNonEmptyList exeCfg.moreLeanArgs)
      let exeWeak ← liftPure "build-graph: " lakeRemedy (parseNonEmptyList exeCfg.weakLeanArgs)
      let exePrecompile : PrecompileMode :=
        if exeCfg.precompileImports then .enabled else .disabled
      let exeNativeExtras ← liftPure "build-graph: " lakeRemedy
        (collectNativeExtras exeCfg.dynlibs exeCfg.plugins #[] #[])
      exes := {
        name           := exeNameNE
        root           := exeRootNE
        modules        := exeModsNE
        leanOptions    := exeOpts
        moreLeanArgs   := exeMore
        weakLeanArgs   := exeWeak
        precompileMode := exePrecompile
        nativeExtras   := exeNativeExtras
      } :: exes
      if !isTestDriver then
        checkedMods := checkedMods ++ exeModsNE
        buildTargets := eNameStr :: (exeModNames.reverse ++ buildTargets)

    let orphanRel := allLeanRel.filter fun rel => !claimedRel.contains rel
    let orphanNE ← liftPure "build-graph: " lakeRemedy (parseNonEmptyList orphanRel.toArray)

    let snap : BuildGraphSnapshot := {
      packageName        := packageName
      defaultTargets     := defaultTargets
      testDriver         := testDriver
      inspectionLib      := inspectionLib
      shellLib           := shellLib
      pkgLeanOptions     := pkgLeanOptions
      pkgMoreLeanArgs    := pkgMoreLeanArgs
      pkgWeakLeanArgs    := pkgWeakLeanArgs
      libs               := libs.reverse
      exes               := exes.reverse
      orphanLeanFiles    := orphanNE
      depShellRoots      := depShellRoots
      depShellModules    := depShellModules
      pkgMoreLeancArgs   := pkgMoreLeancArgs
      pkgWeakLeancArgs   := pkgWeakLeancArgs
      pkgMoreLinkArgs    := pkgMoreLinkArgs
      pkgWeakLinkArgs    := pkgWeakLinkArgs
      pkgPrecompileMode  := pkgPrecompileMode
      pkgExtraDepTargets := pkgExtraDepTargets
      pkgNativeExtras    := pkgNativeExtras
      externLibs         := externLibs
      chartModule        := exophialSec.chartModule
      trampolineModule   := exophialSec.trampolineModule
      metaLib                     := metaLib
      testLib                     := testLib
      emitterLibs                 := emitterLibs
      testHarnessModule           := exophialSec.testHarnessModule
      canonicalCounterexampleDecl := exophialSec.canonicalCounterexampleDecl
      boundaryEnums               := exophialSec.boundaryEnums
    }
    return some {
      snapshot       := snap
      pkgSrcDirNorm  := pkgSrcDirNorm
      allSrcDirsNorm := dedupList allSrcDirs.reverse
      modToRelPath   := modToRel
      checkedModules := dedupNonEmpty checkedMods
      buildTargets   := dedupList buildTargets.reverse
      buildDir       := resolvedBuildDir
    }

/-- Resolve a Lake workspace environment variable via `ops.runLake #["--offline", "env", "printenv", var]`. -/
private def lakePrintEnv (ops : DoctrineOps) (var : String) (root : System.FilePath)
    (remedy : NonEmptyText) : DoctrineM String := do
  match ← liftIOExcept "lean-env: " remedy
      (ops.runLake #["--offline", "env", "printenv", var] (some root) #[]) with
  | .exitedZero stdout _ => return stdout.trimAscii.toString
  | .exitedNonZero code stdout stderr =>
    let detail := (stderr ++ "\n" ++ stdout).trimAscii.toString
    throw (mkRefusal "lean-env: " s!"failed resolving {var} via lake (exit {code}): {detail}" remedy)

/-- Resolve and verify `LEAN_SYSROOT` against the pinned `lake` binary (`DA-NIX-01` / `DA-LEAN-01`):
    verifies `bin/lean`, `lib/lean`, `lib/lean/Init.olean`, and checks that when canonical `lake`
    lives at `<prefix>/bin/lake`, canonical `LEAN_SYSROOT` equals `<prefix>` or starts with
    `<prefix>/` (and stays inside `/nix/store/` whenever `lake` is in `/nix/store/`). -/
private def discoverLeanSysroot (ops : DoctrineOps) (root : System.FilePath)
    (envRemedy : NonEmptyText) : DoctrineM (System.FilePath × System.FilePath) := do
  let rawSysrootStr ← lakePrintEnv ops "LEAN_SYSROOT" root envRemedy
  if rawSysrootStr.isEmpty then
    throw (mkRefusal "lean-env: " "lake env printenv LEAN_SYSROOT returned empty path" envRemedy)
  let canonSysroot ← tryIO "lean-env: " envRemedy (IO.FS.realPath (System.FilePath.mk rawSysrootStr))
  if !(← probeMetadataType "lean-env: " "sysroot bin/lean" envRemedy (canonSysroot / "bin" / "lean") .file) then
    throw (mkRefusal "lean-env: " s!"LEAN_SYSROOT '{canonSysroot}' does not contain a regular bin/lean binary" envRemedy)
  let sysrootLib := canonSysroot / "lib" / "lean"
  if !(← probeMetadataType "lean-env: " "sysroot lib/lean" envRemedy sysrootLib .dir) then
    throw (mkRefusal "lean-env: " s!"LEAN_SYSROOT '{canonSysroot}' does not contain a lib/lean directory" envRemedy)
  let canonSysrootLib ← tryIO "lean-env: " envRemedy (IO.FS.realPath sysrootLib)
  if !(← probeMetadataType "lean-env: " "sysroot Init.olean" envRemedy (canonSysrootLib / "Init.olean") .file) then
    throw (mkRefusal "lean-env: " s!"LEAN_SYSROOT '{canonSysroot}' lib/lean is missing Init.olean" envRemedy)
  let lakeBinStr ← liftIOExcept "lean-env: " envRemedy ops.resolveLakeBin
  let canonLake ← tryIO "lean-env: " envRemedy (IO.FS.realPath (System.FilePath.mk lakeBinStr))
  let lakePrefix? : Option System.FilePath :=
    match canonLake.fileName, canonLake.parent with
    | some "lake", some binDir =>
      if binDir.fileName == some "bin" then binDir.parent else none
    | _, _ => none
  if let some prefixDir := lakePrefix? then
    let prefixStr := prefixDir.toString
    let sysStr := canonSysroot.toString
    let inNixStore := canonLake.toString.startsWith "/nix/store/"
    let matchesPrefix :=
      if inNixStore then
        sysStr.startsWith "/nix/store/" && prefixStr.startsWith "/nix/store/" &&
        (sysStr == prefixStr || sysStr.startsWith (prefixStr ++ "/"))
      else
        sysStr == prefixStr || sysStr.startsWith (prefixStr ++ "/")
    if !matchesPrefix then
      throw (mkRefusal "lean-env: "
        s!"LEAN_SYSROOT '{sysStr}' does not match resolved lake binary prefix '{prefixStr}' (lake='{canonLake}')"
        envRemedy)
  return (canonSysroot, canonSysrootLib)

/-- Compute the exact set of trusted stdlib modules from resolved `.olean` provenance:
    a module in `env.header.moduleNames` is trusted sysroot **iff** its `.olean` exists inside
    canonical `sysroot / "lib" / "lean"` AND has NO shadowing entry in any workspace or dependency
    `oleanDir`. Eliminates all `Std.Data.*` / `Batteries.*` prefix-guessing heuristics. -/
private def computeSysrootModules (env : Lean.Environment) (canonSysrootLib : System.FilePath)
    (nonSysrootOleanDirs : List System.FilePath) (remedy : NonEmptyText)
    (knownSysroot : Std.HashSet Lean.Name := {}) :
    DoctrineM (Std.HashSet Lean.Name) := do
  let mut sysMods : Std.HashSet Lean.Name := knownSysroot
  for mn in env.header.moduleNames do
    if sysMods.contains mn then
      continue
    if ← probeMetadataType "lean-env: " "sysroot .olean" remedy
        (moduleArtifactPath canonSysrootLib mn.toString ".olean") .file then
      let mut shadowed := false
      for dir in nonSysrootOleanDirs do
        if (← probePathM "lean-env: " remedy (moduleArtifactPath dir mn.toString ".olean")) != .absent then
          shadowed := true
          break
      if !shadowed then
        sysMods := sysMods.insert mn
  return sysMods

/-- Locate the `.lean` source file for a production module across the target repo's discovered
    map, declared `srcDir`s, and Lake's scrubbed `LEAN_SRC_PATH` (for `[[require]]` deps). -/
private def resolveModuleSourcePath (root : System.FilePath) (disc : DiscoveredBuildGraph)
    (lakeSrcPath : System.SearchPath) (modName : String) (remedy : NonEmptyText) :
    DoctrineM (System.FilePath × String) := do
  if let some r := disc.modToRelPath.get? modName then
    return (root / System.FilePath.mk r, r)
  for sd in disc.allSrcDirsNorm do
    let cand := moduleRelPathIn sd modName
    if (← probePathM "lean-parse: " remedy (root / System.FilePath.mk cand)) == .regularFile then
      return (root / System.FilePath.mk cand, cand)
  let relMod := moduleRelPathIn "" modName
  for srcRoot in lakeSrcPath do
    let full := srcRoot / System.FilePath.mk relMod
    if (← probePathM "lean-parse: " remedy full) == .regularFile then
      return (full, full.toString)
  throw (mkRefusal "lean-parse: "
    s!"cannot locate .lean source file for non-sysroot module '{modName}' under repository or LEAN_SRC_PATH"
    remedy)

/-- Phase 1 (build-graph check): discover `lakefile.toml`, check `BuildGraphSnapshot` invariants,
    verify `lean-toolchain`, and verify `.olean` freshness, `.setup.json` strict options, and
    `.trace` content hashes for all declared production modules. -/
def checkBuildGraphWith (ops : DoctrineOps) (repoRoot : System.FilePath) :
    ExceptT Refusal IO BuildGraphCheckOutcome := do
  let oleanRemedy := NonEmptyText.ofLiteral "run `lake build` to compile up-to-date .olean artifacts with strict options"
  let some disc ← discoverBuildGraphWith ops repoRoot
    | return .noLeanProject .unnamed
  let snapViols := checkBuildGraphSnapshot disc.snapshot
  if !snapViols.isEmpty then
    return .violations snapViols
  if disc.checkedModules.isEmpty then
    return .noLeanProject disc.snapshot.packageName
  let irDir := disc.buildDir / "ir"
  let oleanDir := disc.buildDir / "lib" / "lean"
  verifyModulesFreshAndOptions ops repoRoot irDir oleanDir [oleanDir] disc.checkedModules "" oleanRemedy
  return .readyForEnv disc

/-- Phase 2 (environment inspection): resolve and verify pinned `LEAN_SYSROOT`, load compiled
    modules with ambient `LEAN_PATH` scrubbed, verify transitive non-sysroot modules, replay every
    non-sysroot declaration through `Lean.Kernel.Environment.replay`, and run `TypeDoctrine`,
    `ProofQuality`, shell confinement, production safety, source-command allowlist, and Concept
    docstring extraction. -/
def inspectLeanEnvWith (ops : DoctrineOps) (repoRoot : System.FilePath)
    (disc : DiscoveredBuildGraph) : ExceptT Refusal IO CheckOutcome := do
  let oleanRemedy := NonEmptyText.ofLiteral "run `lake build` to compile up-to-date .olean artifacts with strict options"
  let envRemedy := NonEmptyText.ofLiteral "run `lake build` and ensure Lean toolchain matches lean-toolchain"
  let irDir := disc.buildDir / "ir"
  let oleanDir := disc.buildDir / "lib" / "lean"
  let (sysroot, canonSysrootLib) ← discoverLeanSysroot ops repoRoot envRemedy
  let lakeSearchPath := System.SearchPath.parse (← lakePrintEnv ops "LEAN_PATH" repoRoot envRemedy)
  let lakeSrcPath := System.SearchPath.parse (← lakePrintEnv ops "LEAN_SRC_PATH" repoRoot envRemedy)
  let sysrootLib := sysroot / "lib" / "lean"

  -- Collect every non-sysroot .olean directory (target buildDir + workspace/dependency packages).
  let mut nonSysrootOleanDirs : List System.FilePath := [oleanDir]
  for d in lakeSearchPath do
    if d != oleanDir && d != sysrootLib then
      let keep ← match ← (IO.FS.realPath d).toBaseIO with
        | .ok cd => pure (cd != canonSysrootLib)
        | .error _ => pure true
      if keep && !nonSysrootOleanDirs.contains d then
        nonSysrootOleanDirs := nonSysrootOleanDirs ++ [d]

  -- The ambient `LEAN_PATH` is never consulted: `initSearchPath` would read it, so the search
  -- path is set directly from the build directory, Lake's scrubbed view, and the sysroot.
  let searchPath := (oleanDir :: lakeSearchPath) ++ [sysrootLib]
  let env ← liftIOExcept "lean-env: " envRemedy (do
    try
      Lean.searchPathRef.set searchPath
      let imports := (disc.checkedModules.map fun m => { module := m.raw.toName : Lean.Import }).toArray
      let e ← Lean.importModules imports {}
      return .ok e
    catch e =>
      return .error s!"Lean.importModules failed during TypeDoctrine inspection: {e}")

  -- Derive trusted stdlib membership strictly from canonical sysroot `.olean` provenance.
  let sysrootModules ← computeSysrootModules env canonSysrootLib nonSysrootOleanDirs envRemedy

  -- Compute the full build-graph transitive closure FIRST so undeclared transitively imported
  -- local/dependency modules are verified for freshness/.setup.json/.trace and kernel-replayed.
  let bg := analyzeBuildGraphFromEnv disc.snapshot env sysrootModules
  let allLocalMods := dedupNonEmpty (disc.checkedModules ++ bg.pureModules ++ bg.shellAndExeModules ++ bg.metaModules)
  let alreadyChecked : Std.HashSet String := disc.checkedModules.foldl (fun s m => s.insert m.raw) {}
  let extraTransitive := allLocalMods.filter fun m => !alreadyChecked.contains m.raw
  if !extraTransitive.isEmpty then
    verifyModulesFreshAndOptions ops repoRoot irDir oleanDir nonSysrootOleanDirs extraTransitive
      " on transitive module(s)" oleanRemedy

  -- Every non-sysroot declaration (declared, transitive local, `Batteries.*`, and all `[[require]]`
  -- deps) is re-checked by the kernel against a clean base environment holding strictly verified
  -- sysroot imports, so no `.olean` built with `debug.skipKernelTC` can carry forged proofs.
  let (localConsts, externalModules) := localReplayInputs env sysrootModules allLocalMods
  let externalImports : Array Lean.Import :=
    if externalModules.isEmpty then #[{ module := `Init }]
    else externalModules.toArray.map fun m => { module := m }
  liftIOExcept "kernel-replay: " envRemedy (do
    try
      let baseEnv ← Lean.importModules externalImports {}
      let _ ← Lean.Kernel.Environment.replay localConsts baseEnv.toKernelEnv
      return .ok ()
    catch e =>
      return .error s!"kernel-replay: the Lean kernel rejected a local declaration of a built .olean: {e}")

  let rep := checkEnvironment env sysrootModules bg.domainPureModules bg.inspectionPureModules bg.valuesModulePrefixes
  let shellAndMetaMods := dedupNonEmpty (bg.shellAndExeModules ++ bg.metaModules)
  let shellProcViols := checkShellSubprocessConfinement env sysrootModules shellAndMetaMods bg.authorizedToolModules
    bg.pureModules bg.valuesModulePrefixes
  let exeModsList := dedupNonEmpty (bg.prodExes.flatMap (·.modules))
  let exeModSet : Std.HashSet String := exeModsList.foldl (fun s m => s.insert m.raw) {}
  let shellModsList := bg.shellAndExeModules.filter fun m => !exeModSet.contains m.raw
  let shellRegionViols := checkShellRegionConfinement env disc.snapshot
    (bg.pureModules.map (·.raw.toName))
    (shellModsList.map (·.raw.toName))
    (exeModsList.map (·.raw.toName))
  let prodSafetyViols := checkProdSafety env sysrootModules shellAndMetaMods bg.authorizedToolModules bg.metaModules
  let metaCodegenViols :=
    (AspergillusV2.MetaDoctrine.checkStringSplicedCodegen env sysrootModules shellAndMetaMods).map
      (·.toViolationWithTag .stringSplicedCodegen)
  let emitterLibSet : Std.HashSet String :=
    disc.snapshot.emitterLibs.foldl (fun s e => s.insert e.raw) {}
  let anchoredEmitterMods : List NonEmptyText := dedupNonEmpty (
    disc.snapshot.emitterLibs ++
    (disc.snapshot.libs.filter fun l => emitterLibSet.contains l.name.raw).flatMap (·.modules))
  let emitterViols :=
    (AspergillusV2.SurfaceDoctrine.checkUnanchoredEmitters env bg.domainPureModules allLocalMods anchoredEmitterMods).map
      (·.toViolationWithTags .unanchoredEmitter .deadParallelSurface)
  let deadSurfaceViols :=
    (AspergillusV2.SurfaceDoctrine.checkDeadParallelSurfaces env bg.domainPureModules allLocalMods
      (dedupNonEmpty (bg.shellAndExeModules ++ bg.metaModules ++ bg.testModules))).map
      (·.toViolationWithTags .unanchoredEmitter .deadParallelSurface)
  let (conceptsRaw, conceptViols) := extractAndCheckConceptDocstrings env bg.pureModules

  -- Inspect EVERY production module's `.lean` source file (pure, shell, exe, and metaLib) with its role.
  let allProdSourceMods := dedupNonEmpty (bg.pureModules ++ bg.shellAndExeModules)
  let prodSourceModSet : Std.HashSet String := allProdSourceMods.foldl (fun s m => s.insert m.raw) {}
  let metaOnlySourceMods := bg.metaModules.filter fun m => !prodSourceModSet.contains m.raw
  let scanSourceWithRole (role : AspergillusV2.SourceDoctrine.ModuleSourceRole) (modNE : NonEmptyText) :
      DoctrineM (List ViolationKind) := do
    let (fullPath, labelPath) ← resolveModuleSourcePath repoRoot disc lakeSrcPath modNE.raw envRemedy
    let src ← tryIO "lean-parse: " envRemedy (IO.FS.readFile fullPath)
    let inputCtx := Lean.Parser.mkInputContext src labelPath
    let (_, initSt, _) ← tryIO "lean-parse: " envRemedy (Lean.Parser.parseHeader inputCtx)
    pure ((AspergillusV2.SourceDoctrine.checkSourceCommandsForRole role env modNE inputCtx initSt).map
      (·.toViolationWithTags .budgetOverrideInSource .evalInPureSource))
  let prodSourceFacts ← allProdSourceMods.mapM (scanSourceWithRole .prodCoreOrShell)
  let metaSourceFacts ← metaOnlySourceMods.mapM (scanSourceWithRole .metaLib)
  let evalViols := prodSourceFacts.flatten ++ metaSourceFacts.flatten
  let proofQualityViols := AspergillusV2.ProofQuality.checkProofQuality env bg.pureModules

  -- Test-suite doctrine inspection (`AspergillusV2.TestDoctrine`, `INV-TEST-01..07`, `INV-LIFT-01`).
  -- Loaded in a separate `Lean.importModules ... (loadExts := false)` environment so test modules
  -- NEVER mix into `pureModules` / `shellAndExeModules` (`INV-TEST-02`).
  let declaredTestLibMods : List NonEmptyText :=
    match disc.snapshot.testLib with
    | .unnamed => []
    | .named tl => (disc.snapshot.libs.filter fun l => l.name == tl).flatMap (·.modules)
  let declaredTestDriverMods : List NonEmptyText :=
    match disc.snapshot.testDriver with
    | .unnamed => []
    | .named td =>
      (disc.snapshot.exes.filter fun e => e.name == td).flatMap fun e => e.root :: e.modules
  let declaredTestSeeds := dedupNonEmpty (declaredTestLibMods ++ declaredTestDriverMods)
  let testDoctrineExplicit :=
    disc.snapshot.testHarnessModule != .none ||
    disc.snapshot.canonicalCounterexampleDecl != .none ||
    !disc.snapshot.boundaryEnums.isEmpty
  let harnessMods : List NonEmptyText :=
    match disc.snapshot.testHarnessModule with
    | .some hm => [hm]
    | .none    => []
  let testDoctrineViols ← do
    if declaredTestSeeds.isEmpty then
      if testDoctrineExplicit then
        pure [mkViol .invalidBuildGraph "lakefile.toml"
          "[exophial].testHarnessModule / canonicalCounterexampleDecl / boundaryEnums requires a declared testDriver or testLib"]
      else
        pure []
    else
      let mut presentTestSeeds : List NonEmptyText := []
      for m in declaredTestSeeds do
        if (← probePathM "olean: " oleanRemedy (moduleArtifactPath oleanDir m.raw ".olean")) == .regularFile then
          presentTestSeeds := m :: presentTestSeeds
      presentTestSeeds := presentTestSeeds.reverse
      let seedsToInspect : List NonEmptyText ←
        if testDoctrineExplicit then
          verifyModulesFreshAndOptions ops repoRoot irDir oleanDir [oleanDir] declaredTestSeeds
            " on test target(s)" oleanRemedy
          pure declaredTestSeeds
        else
          pure presentTestSeeds
      if seedsToInspect.isEmpty then
        pure []
      else
        -- Exclude production `[[lean_exe]]` modules (`exeModsList`) AND any module that transitively
        -- imports them (e.g. a broken pure module already flagged with `pureImportsShell` for
        -- importing `Main`) so production `Main.main` never collides with `Tests.Main.main`.
        let mut reachesExe : Std.HashSet String := exeModSet
        for (mn, md) in env.header.moduleNames.zip env.header.moduleData do
          if md.imports.any fun imp => reachesExe.contains imp.module.toString then
            reachesExe := reachesExe.insert mn.toString
        let localLibMods :=
          (dedupNonEmpty (bg.pureModules ++ shellModsList)).filter fun m =>
            !reachesExe.contains m.raw
        let testImportMods := dedupNonEmpty (localLibMods ++ seedsToInspect)
        let testEnv ← liftIOExcept "lean-env: " envRemedy (do
          try
            Lean.searchPathRef.set searchPath
            let imports := (testImportMods.map fun m => { module := m.raw.toName : Lean.Import }).toArray
            let e ← Lean.importModules imports {} (loadExts := false)
            return .ok e
          catch e =>
            return .error s!"Lean.importModules failed during TestDoctrine inspection: {e}")
        let testSysrootMods ← computeSysrootModules testEnv canonSysrootLib nonSysrootOleanDirs envRemedy sysrootModules
        let localLibModSet : Std.HashSet String :=
          localLibMods.foldl (fun s m => s.insert m.raw) {}
        let mut discoveredTestMods : List NonEmptyText := seedsToInspect
        for mn in testEnv.header.moduleNames do
          let ms := mn.toString
          if !testSysrootMods.contains mn && !localLibModSet.contains ms then
            if (← probePathM "olean: " oleanRemedy (moduleArtifactPath oleanDir ms ".olean")) == .regularFile then
              if let .ok ne := NonEmptyText.parse ms then
                discoveredTestMods := ne :: discoveredTestMods
        let testMods := dedupNonEmpty discoveredTestMods.reverse
        let boundarySourceMods := dedupNonEmpty (bg.authorizedToolModules ++ anchoredEmitterMods)
        let findings := AspergillusV2.TestDoctrine.checkTestDoctrine
          testEnv
          testSysrootMods
          testMods
          bg.pureModules
          bg.shellAndExeModules
          harnessMods
          localLibMods
          disc.snapshot.canonicalCounterexampleDecl
          boundarySourceMods
          disc.snapshot.boundaryEnums
        pure (findings.map (·.toViolationWithTags
          .testBypassesHarness
          .pureLogicInRuntimeTest
          .duplicateViolationWitness
          .subsumedByKernelProof
          .untestedBoundaryConstructor))

  let allViolations :=
    bg.violations ++ shellProcViols ++ shellRegionViols ++ prodSafetyViols ++
    metaCodegenViols ++ emitterViols ++ deadSurfaceViols ++ evalViols ++
    conceptViols ++ rep.violations ++ proofQualityViols ++ testDoctrineViols

  if !allViolations.isEmpty then
    return .violations allViolations

  let conceptTyped ← liftPure "concept: " (NonEmptyText.ofLiteral "fix empty Concept docstring")
    (conceptsRaw.mapM fun (dn, s) => do
      let d ← NonEmptyText.parse dn
      let t ← NonEmptyText.parse s
      pure { declName := d, sentence := t : ConceptBinding })

  return .clean {
    packageName     := disc.snapshot.packageName
    concepts        := conceptTyped
    checkedDecls    := rep.checkedDeclarations.length
    checkedTheorems := rep.checkedTheorems.length
  }

/-- Discover `lakefile.toml` in `repoRoot` and run `inspectLeanEnvWith` (returning an empty clean
    summary when `repoRoot` has no Lean project). Designed for two-phase callers (e.g. `exophial5`)
    that run `checkBuildGraphWith` in an earlier effect step. -/
def inspectRepoLeanEnvWith (ops : DoctrineOps) (repoRoot : System.FilePath) :
    ExceptT Refusal IO CheckOutcome := do
  match ← discoverBuildGraphWith ops repoRoot with
  | none =>
    return .clean {
      packageName     := .unnamed
      concepts        := []
      checkedDecls    := 0
      checkedTheorems := 0
    }
  | some disc =>
    if disc.checkedModules.isEmpty then
      return .clean {
        packageName     := disc.snapshot.packageName
        concepts        := []
        checkedDecls    := 0
        checkedTheorems := 0
      }
    inspectLeanEnvWith ops repoRoot disc

/-- Run the complete single-shot doctrine check (build-graph check + `.olean` freshness +
    kernel replay + `TypeDoctrine` + `ProofQuality`) parameterized by `ops`. -/
def runDoctrineCheckWith (ops : DoctrineOps) (repoRoot : System.FilePath) :
    ExceptT Refusal IO CheckOutcome := do
  match ← checkBuildGraphWith ops repoRoot with
  | .noLeanProject pkgName =>
    return .clean {
      packageName     := pkgName
      concepts        := []
      checkedDecls    := 0
      checkedTheorems := 0
    }
  | .violations items =>
    return .violations items
  | .readyForEnv disc =>
    inspectLeanEnvWith ops repoRoot disc

end AspergillusV2Shell.Doctrine
