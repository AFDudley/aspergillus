import Lean
import Lean.Data.Json
import Lake.Load.Toml
import Lake.Config.Glob
import Lake.Config.Artifact
import Lake.Toml.Decode
import AspergillusV2.TypeDoctrine
import AspergillusV2.ProofQuality
import AspergillusV2.Dedupe
import AspergillusV2.MetaDoctrine
import AspergillusV2.SurfaceDoctrine
import AspergillusV2.SourceDoctrine
import AspergillusV2.TestDoctrine
import AspergillusV2.ModuleRoleAllowlist
import AspergillusV2.ReachabilityAndLedger
import AspergillusV2.Types.Values
import AspergillusV2.Types.Values.Count
import AspergillusV2.Types.Domain
import AspergillusV2.ShellSupport
import AspergillusV2.WorkspaceLayout
import AspergillusV2.Temper.CacheKey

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
open AspergillusV2.ShellSupport
open AspergillusV2.WorkspaceLayout
open AspergillusV2.Temper.CacheKey (computeCheckVerdictKey)

export AspergillusV2.ShellSupport (CleanSummary CheckOutcome)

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

structure DiscoveredBuildGraph where
  repoRoot              : System.FilePath
  pkgRoot               : System.FilePath
  pkgScope              : PackageScope
  snapshot              : BuildGraphSnapshot
  pkgSrcDirNorm         : String
  allSrcDirsNorm        : List String
  scopedLeanRel         : List String
  modToRelPath          : Std.HashMap String String
  checkedModules        : List NonEmptyText
  buildTargets          : List String
  /-- Lake's decoded `buildDir` resolved against the package root. -/
  buildDir              : System.FilePath
  /-- Canonical directory paths of verified read-only external packages (`.pinnedExternalReadOnly`
      and `.guardedSubtreeReadOnly`). -/
  pinnedExternalPkgDirs : List System.FilePath

inductive BuildGraphCheckOutcome where
  | noLeanProject (packageName : PackageName)
  | violations    (items : List ViolationKind)
  | readyForEnv   (graph : DiscoveredBuildGraph)

/-- Single-pass loaded repository `Lean.Environment` together with its verified build graph,
    canonical sysroot library path, scrubbed search path, Lake source search path, and
    partitioned local vs. pinned-external `.olean` directories. Produced once by
    `loadRepoLeanEnvWith` so callers can pass the loaded environment to
    `inspectLoadedLeanEnvWith` and reuse `env` without re-importing `disc.checkedModules`. -/
structure LoadedRepoEnv where
  disc                    : DiscoveredBuildGraph
  env                     : Lean.Environment
  canonSysrootLib         : System.FilePath
  searchPath              : List System.FilePath
  lakeSrcPath             : List System.FilePath
  localOleanDirs          : List System.FilePath
  pinnedExternalOleanDirs : List System.FilePath
  nonSysrootOleanDirs     : List System.FilePath

private abbrev DoctrineM := ExceptT Refusal IO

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

private def decodeExophialSection (tbl : Lake.Toml.Table) (remedy : NonEmptyText) :
    DoctrineM ExophialConfig := do
  match tbl.find? `exophial with
  | none => return {}
  | some (.table _ etbl) =>
    let mut cfg : ExophialConfig := {}
    for (k, v) in etbl.items do
      match k.toString, v with
      | "inspectionLib", .string _ s =>
        let ne ← liftPure "build-graph: " remedy (NonEmptyText.parse s.trimAscii.toString)
        cfg := { cfg with inspectionLib := .named ne }
      | "shellLib", .string _ s =>
        let ne ← liftPure "build-graph: " remedy (NonEmptyText.parse s.trimAscii.toString)
        cfg := { cfg with shellLib := .named ne }
      | "metaLib", .string _ s =>
        let ne ← liftPure "build-graph: " remedy (NonEmptyText.parse s.trimAscii.toString)
        cfg := { cfg with metaLib := .named ne }
      | "testLib", .string _ s =>
        let ne ← liftPure "build-graph: " remedy (NonEmptyText.parse s.trimAscii.toString)
        cfg := { cfg with testLib := .named ne }
      | "emitterLibs", .array _ items =>
        let parsed ← items.toList.mapM fun
          | .string _ s => liftPure "build-graph: " remedy (NonEmptyText.parse s.trimAscii.toString)
          | _ => throw (mkRefusal "build-graph: "
              "every entry in [exophial].emitterLibs must be a non-empty string" remedy)
        cfg := { cfg with emitterLibs := dedupNonEmpty parsed }
      | "chartModule", .string _ s =>
        let ne ← liftPure "build-graph: " remedy (NonEmptyText.parse s.trimAscii.toString)
        cfg := { cfg with chartModule := .some ne }
      | "trampolineModule", .string _ s =>
        let ne ← liftPure "build-graph: " remedy (NonEmptyText.parse s.trimAscii.toString)
        cfg := { cfg with trampolineModule := .some ne }
      | "testHarnessModule", .string _ s =>
        let ne ← liftPure "build-graph: " remedy (NonEmptyText.parse s.trimAscii.toString)
        cfg := { cfg with testHarnessModule := .some ne }
      | "canonicalCounterexampleDecl", .string _ s =>
        let ne ← liftPure "build-graph: " remedy (NonEmptyText.parse s.trimAscii.toString)
        cfg := { cfg with canonicalCounterexampleDecl := .some ne }
      | "boundaryEnums", .array _ items =>
        let parsed ← items.toList.mapM fun
          | .string _ s => liftPure "build-graph: " remedy (NonEmptyText.parse s.trimAscii.toString)
          | _ => throw (mkRefusal "build-graph: "
              "every entry in [exophial].boundaryEnums must be a non-empty string" remedy)
        cfg := { cfg with boundaryEnums := dedupNonEmpty parsed }
      | key, _ =>
        throw (mkRefusal "build-graph: "
          s!"invalid or unknown key '{key}' in [exophial] section of lakefile.toml"
          remedy)
    return cfg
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
  name       : String
  pkgType    : String
  dir        : Option String
  url        : Option String
  rev        : Option String
  subDir     : Option String
  configFile : Option String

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
    let name := (← optStr `name "name").map normalizePackageName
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
          let pkgName := match jsonStr? pobj "name" with | some s => normalizePackageName s | none => "<unnamed>"
          entries := {
            name       := pkgName
            pkgType    := match jsonStr? pobj "type" with | some s => s | none => ""
            dir        := jsonStr? pobj "dir"
            url        := jsonStr? pobj "url"
            rev        := jsonStr? pobj "rev"
            subDir     := jsonStr? pobj "subDir"
            configFile := jsonStr? pobj "configFile"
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

/-- Verify a pinned external git dependency working tree has no local or untracked edits. -/
private def verifyCleanGitWorktree (ops : DoctrineOps) (workTree : System.FilePath)
    (label : String) (remedy : NonEmptyText) : DoctrineM Unit := do
  let res ← liftIOExcept "build-graph: " remedy
    (ops.runGit #["-C", workTree.toString, "status", "--porcelain", "--untracked-files=normal"] none)
  match res with
  | .exitedNonZero code stdout stderr =>
    let detail := (stderr ++ "\n" ++ stdout).trimAscii.toString
    throw (mkRefusal "build-graph: "
      s!"cannot inspect working tree status of pinned external git dependency {label} (exit {code}): {detail}"
      remedy)
  | .exitedZero stdout _ =>
    if !stdout.trimAscii.toString.isEmpty then
      throw (mkRefusal "build-graph: "
        s!"pinned external git dependency {label} has local or untracked modifications (must be a clean read-only checkout)"
        (NonEmptyText.ofLiteral "revert or remove local modifications in pinned external dependencies before checking"))

private def isNixStoreDir (p : System.FilePath) : IO Bool := do
  match ← (IO.FS.realPath p).toBaseIO with
  | .ok rp => pure (rp.toString.startsWith "/nix/store/")
  | .error _ => pure false

private def resolveTomlPkgsDir (baseDir : System.FilePath) (tbl : Lake.Toml.Table) : System.FilePath :=
  match trimNonEmpty? (decodeTomlD tbl `packagesDir ".lake/packages") with
  | some s => resolveDepPath baseDir s
  | none => baseDir / ".lake" / "packages"

private def listPackageSubdirsIfPresent (dir : System.FilePath) (pinnedKeys : Std.HashSet String)
    (remedy : NonEmptyText) : DoctrineM (List System.FilePath) := do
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
        let isRealDir := (← probePathM "build-graph: " remedy child) == .directory
        let childKey ← realPathKey child
        if !(isRealDir && pinnedKeys.contains childKey) then
          rejectLakefileLeanInDir child s!"Lake package directory '{child}'" remedy
          dirs := child :: dirs
    return dirs.reverse

private def collectResolvedDepDirs (pkgDir effPkgsDir : System.FilePath)
    (reqEntries : List TomlRequireEntry) (manifestAndOverride : List ManifestPkgEntry) :
    List System.FilePath :=
  let addWithSub (acc : List System.FilePath) (dp : System.FilePath) (subDir? : Option String) :
      List System.FilePath :=
    match subDir? with
    | some sd => (dp / sd) :: dp :: acc
    | none    => dp :: acc
  let reqDirs := reqEntries.foldl (init := []) fun acc req =>
    let acc1 := match req.path with
      | some rawPath => addWithSub acc (resolveDepPath pkgDir rawPath) req.subDir
      | none         => acc
    match req.name with
    | some nm => addWithSub acc1 (effPkgsDir / nm) req.subDir
    | none    => acc1
  let manifestDirs := manifestAndOverride.foldl (init := []) fun acc me =>
    let baseDir :=
      if me.pkgType == "path" then
        match me.dir with
        | some d => resolveDepPath pkgDir d
        | none   => effPkgsDir / me.name
      else
        effPkgsDir / me.name
    addWithSub acc baseDir me.subDir
  reqDirs.reverse ++ manifestDirs.reverse

/-- Fail-closed recursive check rejecting `lakefile.lean` in the root repo, every `[[require]]`
    dependency (path, local `file://`/bare/non-bare git repo via working tree + `git ls-tree`,
    or named package), every package listed in `lake-manifest.json` / `.lake/package-overrides.json`,
    and every entry under `packagesDir` / `.lake/packages`, AND refusing unmaterialized or
    rev-mismatched git dependencies BEFORE any `lake` subprocess is ever spawned (`DA-LEAN-01`). -/
private def checkNoLakefileLeanInDeps (ops : DoctrineOps) (repoRoot root : System.FilePath)
    (pkgScope : PackageScope) (subtrees : List SubtreeEntry)
    (rootTbl : Lake.Toml.Table) (rootPkgsDir : System.FilePath) (remedy : NonEmptyText) :
    DoctrineM (List System.FilePath) := do
  let canonRepoRoot ← tryIO "build-graph: " remedy (IO.FS.realPath repoRoot)
  let visitedRef ← IO.mkRef ({} : Std.HashSet String)
  let pinnedKeysRef ← IO.mkRef ({} : Std.HashSet String)
  let pinnedDirsRef ← IO.mkRef ([] : List System.FilePath)
  let probeGuardedSubtreeDir (dir : System.FilePath) : DoctrineM (Option System.FilePath) := do
    if (← probePathM "build-graph: " remedy dir) == .directory then
      let canonDir ← tryIO "build-graph: " remedy (IO.FS.realPath dir)
      match AspergillusV2.WorkspaceLayout.relPathUnderRoot canonRepoRoot.toString canonDir.toString with
      | some rel =>
        if AspergillusV2.WorkspaceLayout.isGuardedSubtreeDep pkgScope subtrees rel then
          return some canonDir
        else return none
      | none => return none
    else return none
  let recordPinnedDir (dir : System.FilePath) : DoctrineM System.FilePath := do
    let canonDir ← tryIO "build-graph: " remedy (IO.FS.realPath dir)
    let key := canonDir.toString
    let keys ← pinnedKeysRef.get
    if !keys.contains key then
      pinnedKeysRef.set (keys.insert key)
      pinnedDirsRef.modify (canonDir :: ·)
    return canonDir
  let recordPinnedSubDir (baseDir canonBase : System.FilePath) (label : String)
      (subDir? : Option String) (requireNix : Bool) : DoctrineM Unit := do
    if let some sd := subDir? then
      let _ ← validateContainedRelDir s!"manifest subDir for {label}" (System.FilePath.mk sd) remedy
      let subPath := baseDir / sd
      match ← probePathM "build-graph: " remedy subPath with
      | .directory =>
        if requireNix && !(← isNixStoreDir subPath) then
          throw (mkRefusal "build-graph: "
            s!"pinned external dependency {label} subDir '{sd}' must be inside /nix/store/" remedy)
        let canonSub ← tryIO "build-graph: " remedy (IO.FS.realPath subPath)
        if canonSub != canonBase && !canonSub.toString.startsWith (canonBase.toString ++ "/") then
          throw (mkRefusal "build-graph: "
            s!"pinned external dependency {label} subDir '{sd}' escapes '{canonBase}'" remedy)
        let _ ← recordPinnedDir canonSub
      | probe =>
        throw (mkRefusal "build-graph: "
          s!"pinned external dependency {label} subDir '{sd}' is {probe.describe} (expected directory)" remedy)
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
      let mut pinnedNames : Std.HashSet String := {}
      let taggedEntries : List (ManifestPkgEntry × System.FilePath) :=
        (manifestEntries.map (·, pkgDir / "lake-manifest.json")) ++
        (overrideEntries.map (·, pkgDir / ".lake" / "package-overrides.json"))
      for (me, srcPath) in taggedEntries do
        let eff := match overrideByName.get? me.name with | some ov => ov | none => me
        let nixOvDir? ← match overrideByName.get? me.name with
          | some ov =>
            if ov.pkgType == "path" then
              let ovDir := match ov.dir with | some d => resolveDepPath pkgDir d | none => effPkgsDir / me.name
              if (← probePathM "build-graph: " remedy ovDir) == .directory && (← isNixStoreDir ovDir) then
                pure (some ovDir)
              else pure none
            else pure none
          | none => pure none
        let overrideInNixStore := nixOvDir?.isSome
        let pathDepDir? : Option System.FilePath :=
          if eff.pkgType == "path" then
            some (match eff.dir with | some d => resolveDepPath pkgDir d | none => effPkgsDir / me.name)
          else none
        let guardedSubtreeDir? ← match pathDepDir? with
          | some d => probeGuardedSubtreeDir d
          | none => pure none
        let isLocalGit := match eff.url with
          | none => true
          | some u => (extractLocalGitPath? pkgDir u).isSome
        match AspergillusV2.WorkspaceLayout.classifyManifestDep eff.pkgType isLocalGit eff.rev
            overrideInNixStore guardedSubtreeDir?.isSome with
        | .localWorkspace =>
          if let some cf := me.configFile then
            checkAllowedConfigFile s!"{srcPath} ({me.name})" cf
          if me.pkgType == "git" then
            if let some u := me.url then
              inspectGitDep (some me.name) u none me.rev me.subDir
        | .guardedSubtreeReadOnly =>
          if let some cf := me.configFile then
            checkAllowedConfigFile s!"{srcPath} ({me.name})" cf
          if let some depDir := pathDepDir? then
            let label := s!"'{me.name}'"
            let subDir? := match eff.subDir with | some sd => some sd | none => me.subDir
            rejectLakefileLeanInDir depDir s!"guarded subtree dependency {label}" remedy
            if let some sd := subDir? then
              rejectLakefileLeanInDir (depDir / sd) s!"guarded subtree dependency {label} subDir '{sd}'" remedy
            let canonDep ← recordPinnedDir depDir
            recordPinnedSubDir depDir canonDep label subDir? false
            pinnedNames := pinnedNames.insert me.name
        | .pinnedExternalReadOnly =>
          let label := s!"'{me.name}'"
          let subDir? := match eff.subDir with | some sd => some sd | none => me.subDir
          match nixOvDir? with
          | some ovDir =>
            let canonOv ← recordPinnedDir ovDir
            recordPinnedSubDir ovDir canonOv label subDir? true
            pinnedNames := pinnedNames.insert me.name
          | none =>
            let matDir := effPkgsDir / me.name
            match ← probePathM "build-graph: " remedy matDir with
            | .absent =>
              throw (mkRefusal "build-graph: "
                s!"unmaterialized git dependency {label} (missing '{matDir}'; run `lake update && lake build` before read-only check)"
                (NonEmptyText.ofLiteral "run `lake update && lake build` so all dependencies are materialized before read-only inspection"))
            | .symlink =>
              throw (mkRefusal "build-graph: " s!"refusing symlinked dependency directory '{matDir}' for {label}" remedy)
            | .regularFile | .other =>
              throw (mkRefusal "build-graph: " s!"dependency path '{matDir}' for {label} is not a directory" remedy)
            | .directory =>
              let some mgd ← resolveGitDirForRepo matDir s!"materialized {label}" remedy
                | throw (mkRefusal "build-graph: "
                    s!"pinned external git dependency {label} at '{matDir}' is not a valid git repository" remedy)
              let some mrev := eff.rev
                | throw (mkRefusal "build-graph: "
                    s!"pinned external git dependency {label} is missing 40-hex rev" remedy)
              verifyMaterializedGitHead ops mgd mrev label remedy
              verifyCleanGitWorktree ops matDir label remedy
              let canonMat ← recordPinnedDir matDir
              recordPinnedSubDir matDir canonMat label subDir? false
              pinnedNames := pinnedNames.insert me.name
      for req in reqEntries do
        if let some rawPath := req.path then
          let depDir := resolveDepPath pkgDir rawPath
          if (← probeGuardedSubtreeDir depDir).isSome then
            let label := match req.name with | some nm => s!"'{nm}'" | none => s!"'{rawPath}'"
            rejectLakefileLeanInDir depDir s!"guarded subtree dependency {label}" remedy
            if let some sd := req.subDir then
              rejectLakefileLeanInDir (depDir / sd) s!"guarded subtree dependency {label} subDir '{sd}'" remedy
            let canonDep ← recordPinnedDir depDir
            recordPinnedSubDir depDir canonDep label req.subDir false
            if let some nm := req.name then
              pinnedNames := pinnedNames.insert nm
        if let some rawGit := req.git then
          let isLocalReq := (extractLocalGitPath? pkgDir rawGit).isSome
          let isPinnedReq := !isLocalReq && match req.name with
            | some nm => pinnedNames.contains nm
            | none => false
          if !isPinnedReq then
            let mrev? := req.name.bind fun nm => (manifestByName.get? nm).bind (·.rev)
            inspectGitDep req.name rawGit req.rev mrev? req.subDir
      let pinnedKeys ← pinnedKeysRef.get
      let defaultPkgsDir := pkgDir / ".lake" / "packages"
      let scanRoots := dedupList ([pkgsDir, defaultPkgsDir] ++ ([manifestPkgsDir?, overridePkgsDir?].filterMap id))
      let mut pkgDirEntries : List System.FilePath := []
      for sr in scanRoots do
        let ents ← listPackageSubdirsIfPresent sr pinnedKeys remedy
        pkgDirEntries := pkgDirEntries ++ ents
      let nextDirs :=
        collectResolvedDepDirs pkgDir effPkgsDir reqEntries (manifestEntries ++ overrideEntries) ++ pkgDirEntries
      for dep in nextDirs do
        let isRealDir := (← probePathM "build-graph: " remedy dep) == .directory
        let depKey ← realPathKey dep
        if !(isRealDir && pinnedKeys.contains depKey) then
          inspectPkg rem' false dep none none
  inspectPkg 32 true root (some rootTbl) (some rootPkgsDir)
  return (← pinnedDirsRef.get).reverse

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
      for dep in collectResolvedDepDirs pkgDir effPkgsDir reqEntries (manifestEntries ++ overrideEntries) do
        walkDep rem' false dep none none
  walkDep 32 true root (some rootTbl) (some rootPkgsDir)
  let rawRoots := dedupList (← rootsRef.get).reverse
  let rawMods := dedupList (← modsRef.get).reverse
  let rootsNE ← liftPure "build-graph: " remedy (parseNonEmptyList rawRoots.toArray)
  let modsNE ← liftPure "build-graph: " remedy (parseNonEmptyList rawMods.toArray)
  return (rootsNE, modsNE)

private def decodeNativeBuildFlags (cfg : Lake.LeanConfig) (remedy : NonEmptyText) :
    DoctrineM NativeBuildFlags := do
  let moreLeanc ← liftPure "build-graph: " remedy (parseNonEmptyList cfg.moreLeancArgs)
  let weakLeanc ← liftPure "build-graph: " remedy (parseNonEmptyList cfg.weakLeancArgs)
  let moreLink  ← liftPure "build-graph: " remedy (parseNonEmptyList cfg.moreLinkArgs)
  let weakLink  ← liftPure "build-graph: " remedy (parseNonEmptyList cfg.weakLinkArgs)
  return {
    moreLeancArgs := moreLeanc
    weakLeancArgs := weakLeanc
    moreLinkArgs  := moreLink
    weakLinkArgs  := weakLink
  }

private def decodeTargetBuildConfig (cfg : Lake.LeanConfig) (precompile : Bool)
    (nativeExtras : Except String (List NonEmptyText)) (remedy : NonEmptyText) :
    DoctrineM TargetBuildConfig := do
  let leanOptions ← liftPure "build-graph: " remedy (decodeLeanOpts cfg.leanOptions)
  let moreLeanArgs ← liftPure "build-graph: " remedy (parseNonEmptyList cfg.moreLeanArgs)
  let weakLeanArgs ← liftPure "build-graph: " remedy (parseNonEmptyList cfg.weakLeanArgs)
  let nativeFlags ← decodeNativeBuildFlags cfg remedy
  let extras ← liftPure "build-graph: " remedy nativeExtras
  return {
    leanOptions    := leanOptions
    moreLeanArgs   := moreLeanArgs
    weakLeanArgs   := weakLeanArgs
    nativeFlags    := nativeFlags
    precompileMode := if precompile then .enabled else .disabled
    nativeExtras   := extras
  }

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

private def readSubtreeEntries (repoRoot : System.FilePath) (remedy : NonEmptyText) :
    DoctrineM (List SubtreeEntry) := do
  let subtreesPath := repoRoot / "subtrees.tsv"
  match ← probePathM "build-graph: " remedy subtreesPath with
  | .absent => return []
  | .regularFile =>
    let txt ← tryIO "build-graph: " remedy (IO.FS.readFile subtreesPath)
    return parseSubtreeTsv txt
  | probe =>
    throw (mkRefusal "build-graph: "
      s!"subtrees.tsv at '{subtreesPath}' is {probe.describe} (expected regular file)"
      remedy)

/-- Decode `lakefile.toml` through Lake's own TOML decoders, verify `lean-toolchain`, refuse
    `lakefile.lean` in the target package and all transitive dependencies (including offline
    `.lake/package-overrides.json`), and return `none` strictly when neither `lakefile.toml` nor
    any scoped `.lean` source file exists in `pkgRoot`. -/
def discoverBuildGraphWith (ops : DoctrineOps) (repoRoot : System.FilePath)
    (pkgScope : PackageScope := .repoRoot) :
    ExceptT Refusal IO (Option DiscoveredBuildGraph) := do
  let lakeRemedy := NonEmptyText.ofLiteral "ensure lakefile.toml and lean-toolchain are valid and up-to-date"
  let walkRemedy := NonEmptyText.ofLiteral "ensure repository directories are readable and remove symlinked directories or symlinked .lean files"
  let (pkgRoot, effScope) ← match pkgScope with
    | .repoRoot => pure (repoRoot, PackageScope.repoRoot)
    | .subDir rel => do
      let normSub ← validateContainedRelDir "package subDir" (System.FilePath.mk rel.raw) lakeRemedy
      if normSub.isEmpty then
        pure (repoRoot, PackageScope.repoRoot)
      else
        ensureNoSymlinkPrefix "package subDir" repoRoot normSub lakeRemedy
        let candidate := repoRoot / normSub
        match ← probePathM "build-graph: " lakeRemedy candidate with
        | .directory =>
          let normNE ← liftPure "build-graph: " lakeRemedy (NonEmptyText.parse normSub)
          pure (candidate, PackageScope.subDir normNE)
        | probe =>
          throw (mkRefusal "build-graph: "
            s!"package subDir '{normSub}' at '{candidate}' is {probe.describe} (expected directory)"
            lakeRemedy)
  let subtrees ← readSubtreeEntries repoRoot lakeRemedy
  let pkgPathStr := pkgRoot.toString
  let lakefilePath := pkgRoot / "lakefile.toml"
  let lakefileLeanPath := pkgRoot / "lakefile.lean"

  match ← probePathM "build-graph: " lakeRemedy lakefileLeanPath with
  | .absent => pure ()
  | .regularFile | .directory | .symlink | .other =>
    throw (mkRefusal "build-graph: "
      s!"lakefile.lean is forbidden (Lake prioritizes lakefile.lean over lakefile.toml) in {pkgPathStr}"
      (NonEmptyText.ofLiteral "delete lakefile.lean and declare the build graph solely in lakefile.toml"))

  match ← probePathM "build-graph: " lakeRemedy lakefilePath with
  | .absent =>
    let rawRepoLean ← liftIOExcept "repo-walk: " walkRemedy (ops.listRepoLeanFiles repoRoot)
    let allLeanRel := filterScopedLeanFiles effScope subtrees rawRepoLean
    if !allLeanRel.isEmpty then
      throw (mkRefusal "build-graph: "
        s!"Lean source files present without lakefile.toml in {pkgPathStr} (fail-closed)"
        (NonEmptyText.ofLiteral "add a strict lakefile.toml declaring your Lean targets and options"))
    return none
  | .directory | .symlink | .other =>
    throw (mkRefusal "build-graph: "
      s!"lakefile.toml is not a regular file in {pkgPathStr}"
      lakeRemedy)
  | .regularFile =>
    verifyLeanToolchain pkgRoot lakeRemedy
    let rawRepoLean ← liftIOExcept "repo-walk: " walkRemedy (ops.listRepoLeanFiles repoRoot)
    let allLeanRel := filterScopedLeanFiles effScope subtrees rawRepoLean
    let tbl ← loadTomlFile lakefilePath "lakefile.toml" lakeRemedy

    let pkgNameStr := (decodeTomlD tbl `name "").trimAscii.toString
    let pkgNameLean := pkgNameStr.toName
    let pkgCfg ← runTomlDecode "package" lakeRemedy (@Lake.PackageConfig.decodeToml pkgNameLean pkgNameLean tbl)

    -- Refuse `lakefile.lean` in every `[[require]]` / `lake-manifest.json` / `.lake/package-overrides.json` /
    -- `packagesDir` dependency (and local/bare git dependencies) BEFORE any `lake` subprocess can be invoked.
    let resolvedPkgsDir := resolveDepPath pkgRoot pkgCfg.packagesDir.toString
    let pinnedExternalPkgDirs ←
      checkNoLakefileLeanInDeps ops repoRoot pkgRoot effScope subtrees tbl resolvedPkgsDir lakeRemedy
    let (depShellRoots, depShellModules) ← collectDepShellModules pkgRoot tbl resolvedPkgsDir lakeRemedy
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
    let pkgBuildCfg ← decodeTargetBuildConfig pkgCfg.toLeanConfig
      (pkgCfg.precompileModules || pkgCfg.precompileImports)
      (collectNativeExtras pkgCfg.dynlibs pkgCfg.plugins pkgCfg.moreLinkObjs pkgCfg.moreLinkLibs)
      lakeRemedy
    let pkgExtraDepTargets ← liftPure "build-graph: " lakeRemedy
      (parseNonEmptyList (pkgCfg.extraDepTargets.map (·.toString)))
    let pkgSrcDirNorm ← resolveTargetSrcDir "package srcDir" pkgRoot "" pkgCfg.srcDir lakeRemedy
    let buildDirNorm ← resolveTargetSrcDir "package buildDir" pkgRoot "" pkgCfg.buildDir lakeRemedy
    let resolvedBuildDir := if buildDirNorm.isEmpty then pkgRoot else pkgRoot / buildDirNorm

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
      let effSrcNorm ← resolveTargetSrcDir s!"[[lean_lib]] {lNameStr} srcDir" pkgRoot pkgSrcDirNorm libCfg.srcDir lakeRemedy
      allSrcDirs := effSrcNorm :: allSrcDirs
      let effSrcDir := if effSrcNorm.isEmpty then pkgRoot else pkgRoot / effSrcNorm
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
      let libBuildCfg ← decodeTargetBuildConfig libCfg.toLeanConfig
        (libCfg.precompileModules || libCfg.precompileLibrary || libCfg.precompileImports)
        (collectNativeExtras libCfg.dynlibs libCfg.plugins libCfg.moreLinkObjs libCfg.moreLinkLibs libCfg.needs)
        lakeRemedy
      let libExtraDeps ← liftPure "build-graph: " lakeRemedy
        (parseNonEmptyList (libCfg.extraDepTargets.map (·.toString)))
      libs := {
        name            := libNameNE
        roots           := libRootsNE
        modules         := libModsNE
        buildConfig     := libBuildCfg
        extraDepTargets := libExtraDeps
      } :: libs
      let isTestLib := match exophialSec.testLib with | .named t => t.raw == lNameStr | .unnamed => false
      if !isTestLib then
        checkedMods := checkedMods ++ libModsNE
        buildTargets := lNameStr :: (libModNames.reverse ++ buildTargets)

    let mut exes : List ExeTargetSnapshot := []
    for etbl in (← decodeTomlTableArray tbl `lean_exe lakeRemedy) do
      let some eNameStr := trimNonEmpty? (decodeTomlD etbl `name "")
        | throw (mkRefusal "build-graph: " "[[lean_exe]] missing required `name` field in lakefile.toml" lakeRemedy)
      let exeCfg ← runTomlDecode s!"[[lean_exe]] {eNameStr}" lakeRemedy
        (@Lake.LeanExeConfig.decodeToml eNameStr.toName etbl)
      let effSrcNorm ← resolveTargetSrcDir s!"[[lean_exe]] {eNameStr} srcDir" pkgRoot pkgSrcDirNorm exeCfg.srcDir lakeRemedy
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
      let exeBuildCfg ← decodeTargetBuildConfig exeCfg.toLeanConfig
        exeCfg.precompileImports
        (collectNativeExtras exeCfg.dynlibs exeCfg.plugins #[] #[])
        lakeRemedy
      exes := {
        name        := exeNameNE
        root        := exeRootNE
        modules     := exeModsNE
        buildConfig := exeBuildCfg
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
      exophial           := exophialSec
      buildConfig        := pkgBuildCfg
      libs               := libs.reverse
      exes               := exes.reverse
      orphanLeanFiles    := orphanNE
      depShellRoots      := depShellRoots
      depShellModules    := depShellModules
      pkgExtraDepTargets := pkgExtraDepTargets
      externLibs         := externLibs
    }
    return some {
      repoRoot              := repoRoot
      pkgRoot               := pkgRoot
      pkgScope              := effScope
      snapshot              := snap
      pkgSrcDirNorm         := pkgSrcDirNorm
      allSrcDirsNorm        := dedupList allSrcDirs.reverse
      scopedLeanRel         := allLeanRel
      modToRelPath          := modToRel
      checkedModules        := dedupNonEmpty checkedMods
      buildTargets          := dedupList buildTargets.reverse
      buildDir              := resolvedBuildDir
      pinnedExternalPkgDirs := pinnedExternalPkgDirs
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

/-- Compute the exact set of pinned read-only external modules from resolved `.olean` provenance:
    a non-sysroot module in `env.header.moduleNames` is pinned external **iff** its `.olean`
    exists as a regular file inside `pinnedExternalOleanDirs` AND is NOT shadowed by any `.olean`
    entry in `localOleanDirs`. -/
private def computePinnedExternalModules (env : Lean.Environment)
    (sysrootModules : Std.HashSet Lean.Name)
    (localOleanDirs pinnedExternalOleanDirs : List System.FilePath)
    (remedy : NonEmptyText) :
    DoctrineM (Std.HashSet Lean.Name × List (Lean.Name × System.FilePath)) := do
  if pinnedExternalOleanDirs.isEmpty then
    return ({}, [])
  let mut pinnedMods : Std.HashSet Lean.Name := {}
  let mut pinnedEntries : List (Lean.Name × System.FilePath) := []
  for mn in env.header.moduleNames do
    if sysrootModules.contains mn || pinnedMods.contains mn then
      continue
    let modStr := mn.toString
    let mut foundDir? : Option System.FilePath := none
    for dir in pinnedExternalOleanDirs do
      if (← probePathM "lean-env: " remedy (moduleArtifactPath dir modStr ".olean")) == .regularFile then
        foundDir? := some dir
        break
    if let some pDir := foundDir? then
      let mut shadowed := false
      for lDir in localOleanDirs do
        if (← probePathM "lean-env: " remedy (moduleArtifactPath lDir modStr ".olean")) != .absent then
          shadowed := true
          break
      if !shadowed then
        pinnedMods := pinnedMods.insert mn
        pinnedEntries := (mn, pDir) :: pinnedEntries
  return (pinnedMods, pinnedEntries.reverse)

/-- Verify every pinned external `.olean` exists as a regular file and, when its Lake `.trace`
    exists, verify `outputs.o` content hashes fail-closed (never requiring `.setup.json`). -/
private def verifyPinnedExternalOleands (pinnedEntries : List (Lean.Name × System.FilePath))
    (remedy : NonEmptyText) : DoctrineM Unit := do
  let mut errs : List String := []
  for (mn, oleanDir) in pinnedEntries do
    let modStr := mn.toString
    let oleanPath := moduleArtifactPath oleanDir modStr ".olean"
    match ← probePathM "olean: " remedy oleanPath with
    | .regularFile =>
      let tracePath := moduleArtifactPath oleanDir modStr ".trace"
      match ← probePathM "olean: " remedy tracePath with
      | .absent => pure ()
      | .regularFile =>
        if let some err ← verifyTraceAndOutputs oleanDir modStr false then
          errs := err :: errs
      | probe =>
        errs := s!"{modStr}: pinned external Lake trace metadata {tracePath} is {probe.describe} (expected regular file)" :: errs
    | probe =>
      errs := s!"{modStr}: pinned external .olean {oleanPath} is {probe.describe} (expected regular file)" :: errs
  if !errs.isEmpty then
    throw (mkRefusal "olean: "
      s!"pinned external .olean verification failed: {String.intercalate "; " errs.reverse}"
      remedy)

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

/-- Hydrate `Init` parser descriptors from `env` without `enableInitializersExecution`. -/
private def hydrateInitParsers (env : Lean.Environment) (sysMods : Std.HashSet Lean.Name) :
    IO Lean.Environment := do
  let mut st := Lean.Parser.parserExtension.getState env
  let mut pending : List (Lean.Name × Lean.Expr) := []
  let ctx : Lean.ImportM.Context := { env, opts := {} }
  let isInit (mn : Lean.Name) := sysMods.contains mn && mn.getRoot == `Init
  for (mn, md) in env.header.moduleNames.zip env.header.moduleData do
    if isInit mn then
      for (nm, ci) in md.constNames.zip md.constants do
        if let .defnInfo dv := ci then
          if dv.type.isConstOf ``Lean.ParserDescr ||
              dv.type.isConstOf ``Lean.TrailingParserDescr then
            pending := (nm, dv.value) :: pending
  let known := resolveDescrs {} pending.reverse
  for (mn, modIdx) in env.header.moduleNames.toList.zipIdx do
    if isInit mn then
      for e in Lean.Parser.parserExtension.ext.getModuleEntries env modIdx do
        let oe := match e with | .global x | .scoped _ x => x
        match oe with
        | .token tk => st := { st with tokens := st.tokens.insert tk tk }
        | .kind k => st := { st with kinds := st.kinds.insert k }
        | .category c d b =>
          if !st.categories.contains c then
            let cat := { tables := {}, behavior := b, declName := d }
            st := { st with categories := st.categories.insert c cat }
        | .parser c d p =>
          if let (some (.defnInfo dv), some dsc) := (env.find? d, known[d]?) then
            let lead := dv.type.isConstOf ``Lean.ParserDescr
            if lead || dv.type.isConstOf ``Lean.TrailingParserDescr then
              let comp ← ((Lean.Parser.compileParserDescr st.categories dsc).run ctx).toBaseIO
              if let .ok pr := comp then
                if let .ok cs := Lean.Parser.addParser st.categories c d lead pr p then
                  let tks := match Lean.Parser.addParserTokens st.tokens pr.info with
                    | .ok t => t
                    | .error _ => st.tokens
                  st := { st with categories := cs, tokens := tks }
  return Lean.Parser.parserExtension.modifyState env (fun _ => st)

/-- Phase 1 (build-graph check): discover `lakefile.toml`, check `BuildGraphSnapshot` invariants,
    verify `lean-toolchain`, and verify `.olean` freshness, `.setup.json` strict options, and
    `.trace` content hashes for all declared production modules. -/
def checkBuildGraphWith (ops : DoctrineOps) (repoRoot : System.FilePath)
    (pkgScope : PackageScope := .repoRoot) :
    ExceptT Refusal IO BuildGraphCheckOutcome := do
  let oleanRemedy := NonEmptyText.ofLiteral "run `lake build` to compile up-to-date .olean artifacts with strict options"
  let some disc ← discoverBuildGraphWith ops repoRoot pkgScope
    | return .noLeanProject .unnamed
  let snapViols := checkBuildGraphSnapshot disc.snapshot
  if !snapViols.isEmpty then
    return .violations snapViols
  if disc.checkedModules.isEmpty then
    return .noLeanProject disc.snapshot.packageName
  let irDir := disc.buildDir / "ir"
  let oleanDir := disc.buildDir / "lib" / "lean"
  verifyModulesFreshAndOptions ops disc.pkgRoot irDir oleanDir [oleanDir] disc.checkedModules "" oleanRemedy
  return .readyForEnv disc

/-- Phase 2a (environment loading): resolve and verify pinned `LEAN_SYSROOT`, compute Lake's
    scrubbed `LEAN_PATH` / `LEAN_SRC_PATH` and non-sysroot `.olean` directories, configure
    `Lean.searchPathRef` directly (ignoring ambient `LEAN_PATH`), and import
    `disc.checkedModules` once via `Lean.importModules`. -/
def loadRepoLeanEnvWith (ops : DoctrineOps) (_repoRoot : System.FilePath)
    (disc : DiscoveredBuildGraph) : ExceptT Refusal IO LoadedRepoEnv := do
  let envRemedy := NonEmptyText.ofLiteral "run `lake build` and ensure Lean toolchain matches lean-toolchain"
  let oleanDir := disc.buildDir / "lib" / "lean"
  let (sysroot, canonSysrootLib) ← discoverLeanSysroot ops disc.pkgRoot envRemedy
  let lakeSearchPath := System.SearchPath.parse (← lakePrintEnv ops "LEAN_PATH" disc.pkgRoot envRemedy)
  let lakeSrcPath := System.SearchPath.parse (← lakePrintEnv ops "LEAN_SRC_PATH" disc.pkgRoot envRemedy)
  let sysrootLib := sysroot / "lib" / "lean"

  -- Partition every non-sysroot .olean directory into local workspace vs. pinned external dirs.
  let pinnedDirKeys : List String ← (disc.pinnedExternalPkgDirs.mapM realPathKey : IO (List String))
  let mut localOleanDirs : List System.FilePath := [oleanDir]
  let mut pinnedExternalOleanDirs : List System.FilePath := []
  for d in lakeSearchPath do
    if d != oleanDir && d != sysrootLib then
      let canonKey? ← match ← (IO.FS.realPath d).toBaseIO with
        | .ok cd =>
          if cd == canonSysrootLib then pure none
          else pure (some cd.toString)
        | .error _ => pure (some d.toString)
      if let some cdKey := canonKey? then
        let isPinned := AspergillusV2.WorkspaceLayout.isExternalOleanDir pinnedDirKeys cdKey
        if isPinned then
          if !pinnedExternalOleanDirs.contains d then
            pinnedExternalOleanDirs := pinnedExternalOleanDirs ++ [d]
        else
          if !localOleanDirs.contains d then
            localOleanDirs := localOleanDirs ++ [d]
  let nonSysrootOleanDirs := localOleanDirs ++ pinnedExternalOleanDirs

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

  return {
    disc                    := disc
    env                     := env
    canonSysrootLib         := canonSysrootLib
    searchPath              := searchPath
    lakeSrcPath             := lakeSrcPath
    localOleanDirs          := localOleanDirs
    pinnedExternalOleanDirs := pinnedExternalOleanDirs
    nonSysrootOleanDirs     := nonSysrootOleanDirs
  }

/-- Phase 2b (doctrine inspection over an already-loaded `LoadedRepoEnv`): verify transitive
    local modules and pinned external `.olean` artifacts, replay local workspace declarations
    (and optionally cached pinned external declarations) through `Lean.Kernel.Environment.replay`,
    and run `TypeDoctrine`, `ProofQuality`, shell confinement, production safety, source-command
    allowlist, `TestDoctrine`, `ModuleRoleAllowlist`, `ReachabilityAndLedger`, and Concept
    docstring extraction without re-importing `loaded.disc.checkedModules`. -/
private def runE {α} (x : ExceptT String IO α) := (·.toOption.bind (·.toOption)) <$> x.run.toBaseIO
private def modArts (ir ol : System.FilePath) (m : String) : List System.FilePath :=
  [".olean", ".trace"].map (moduleArtifactPath ol m) ++ [moduleArtifactPath ir m ".setup.json"]
private def hashPaths (ps : List System.FilePath) :
    ExceptT String IO (List (String × String)) := do
  let arr := (dedupList ps).toArray
  if arr.isEmpty then return []
  let nextIdx ← Std.Mutex.new (0 : Nat)
  let resMut ← Std.Mutex.new (Array.replicate arr.size (Except.error "missing" : Except String _))
  let rec loop : Nat → IO Unit
    | 0 => pure ()
    | rem + 1 => do
      let idx ← nextIdx.atomically (modifyGet fun i => (i, i + 1))
      if h : idx < arr.size then
        let p := arr[idx]
        let act : ExceptT String IO (String × String) := do match ← probePathLocal p with
          | .regularFile => return (p.toString, toString (← Lake.computeBinFileHash p))
          | .absent => return (p.toString, "absent")
          | _ => throw "non-regular path"
        let r := match ← act.run.toBaseIO with | .ok x => x | .error e => .error (toString e)
        resMut.atomically (modify (·.setIfInBounds idx r))
        loop rem
  let tasks ← (List.range (Nat.min 8 arr.size)).mapM fun _ =>
    IO.asTask (prio := .dedicated) (loop arr.size)
  for t in tasks do if let .error e := ← IO.wait t then throw (toString e)
  (← resMut.atomically get).toList.mapM fun | .ok x => pure x | .error e => throw e
private def inspectLoadedLeanEnvCore (ops : DoctrineOps) (xr : IO.Ref (List System.FilePath))
    (loaded : LoadedRepoEnv) (replayExternal : ExternalReplayPolicy) : DoctrineM CheckOutcome := do
  let oleanRemedy := NonEmptyText.ofLiteral "run `lake build` to compile up-to-date .olean artifacts with strict options"
  let envRemedy := NonEmptyText.ofLiteral "run `lake build` and ensure Lean toolchain matches lean-toolchain"
  let disc := loaded.disc
  let env := loaded.env
  let canonSysrootLib := loaded.canonSysrootLib
  let searchPath := loaded.searchPath
  let lakeSrcPath := loaded.lakeSrcPath
  let localOleanDirs := loaded.localOleanDirs
  let pinnedExternalOleanDirs := loaded.pinnedExternalOleanDirs
  let nonSysrootOleanDirs := loaded.nonSysrootOleanDirs
  let irDir := disc.buildDir / "ir"
  let oleanDir := disc.buildDir / "lib" / "lean"

  -- Derive trusted stdlib membership strictly from canonical sysroot `.olean` provenance,
  -- and pinned read-only external modules strictly from `pinnedExternalOleanDirs`.
  let sysrootModules ← computeSysrootModules env canonSysrootLib nonSysrootOleanDirs envRemedy
  let (pinnedExternalModules, pinnedEntries) ←
    computePinnedExternalModules env sysrootModules localOleanDirs pinnedExternalOleanDirs envRemedy
  verifyPinnedExternalOleands pinnedEntries oleanRemedy
  let trustedBaseModules : Std.HashSet Lean.Name :=
    pinnedExternalModules.fold (fun s mn => s.insert mn) sysrootModules

  -- Compute the local workspace build-graph transitive closure FIRST so undeclared transitively
  -- imported local/path-dep modules are verified for freshness/.setup.json/.trace and replayed.
  let bg := analyzeBuildGraphFromEnv disc.snapshot env trustedBaseModules
  let allLocalMods := dedupNonEmpty (disc.checkedModules ++ bg.pureModules ++ bg.shellAndExeModules ++ bg.metaModules)
  let alreadyChecked : Std.HashSet String := disc.checkedModules.foldl (fun s m => s.insert m.raw) {}
  let pushDeps (mns : Array Lean.Name) (sys : Std.HashSet Lean.Name) := mns.forM fun mn => do
    if !sys.contains mn && !alreadyChecked.contains mn.toString then
      if let some d ← findModuleOleanDir nonSysrootOleanDirs mn.toString envRemedy then
        xr.modify (modArts (irDirForOleanDir irDir oleanDir d) d mn.toString ++ ·)
  let extraTransitive := allLocalMods.filter fun m => !alreadyChecked.contains m.raw
  if !extraTransitive.isEmpty then
    verifyModulesFreshAndOptions ops disc.pkgRoot irDir oleanDir localOleanDirs extraTransitive
      " on transitive module(s)" oleanRemedy

  let runKernelReplay (baseModules : Std.HashSet Lean.Name) (targetMods : List NonEmptyText)
      (scopeLabel : String) : DoctrineM Unit := do
    let (replayConsts, baseImportsList) := localReplayInputs env baseModules targetMods
    let baseImports : Array Lean.Import :=
      if baseImportsList.isEmpty then #[{ module := `Init }]
      else baseImportsList.toArray.map fun m => { module := m }
    liftIOExcept "kernel-replay: " envRemedy (do
      try
        Lean.searchPathRef.set searchPath
        let baseEnv ← Lean.importModules baseImports {}
        let _ ← Lean.Kernel.Environment.replay replayConsts baseEnv.toKernelEnv
        return .ok ()
      catch e =>
        return .error s!"kernel-replay: the Lean kernel rejected a {scopeLabel} declaration of a built .olean: {e}")

  -- Replay every local workspace declaration layered over `trustedBaseModules`
  -- (`sysroot ∪ pinnedExternalModules`). Under `--replay-external`, also verify a content-addressed
  -- stamp in XDG state cache, replaying pinned external + local modules against pure `sysrootModules`
  -- on cache miss.
  let mut replayedAgainstSysroot := false
  if replayExternal == .replayCached && !pinnedEntries.isEmpty then
    let sortedEntries := pinnedEntries.mergeSort fun (a, _) (b, _) => a.toString ≤ b.toString
    let mut payload : String := s!"aspergillus-external-replay-v1\x00{Lean.versionString}\x00"
    for (mn, pDir) in sortedEntries do
      let oleanPath := moduleArtifactPath pDir mn.toString ".olean"
      let h ← tryIO "kernel-replay: " envRemedy (Lake.computeBinFileHash oleanPath)
      payload := payload ++ s!"{mn.toString}\x00{h}\x00"
    let digest := AspergillusV2.Temper.CacheKey.sha256 payload.toUTF8
    let cacheDir ← liftIOExcept "kernel-replay: "
      (NonEmptyText.ofLiteral "set XDG_STATE_HOME or HOME to an absolute writable directory")
      (ops.resolveXdgStateSubdir "external-replay-cache")
    let stampPath := cacheDir / s!"{digest.raw}.ok"
    match ← probePathM "kernel-replay: " envRemedy stampPath with
    | .regularFile => pure ()
    | .directory | .symlink | .other =>
      throw (mkRefusal "kernel-replay: "
        s!"external replay cache stamp '{stampPath}' is not a regular file" envRemedy)
    | .absent =>
      let pinnedModNEs ← liftPure "kernel-replay: " envRemedy
        (parseNonEmptyList (sortedEntries.map (·.1.toString)).toArray)
      runKernelReplay sysrootModules (dedupNonEmpty (pinnedModNEs ++ allLocalMods)) "local/external"
      replayedAgainstSysroot := true
      tryIO "kernel-replay: " envRemedy do
        IO.FS.createDirAll cacheDir
        let pid ← IO.Process.getPID
        let ns ← IO.monoNanosNow
        let tmp := cacheDir / s!".{digest.raw}.ok.tmp.{pid}.{ns}"
        IO.FS.writeFile tmp (digest.raw ++ "\n")
        IO.FS.rename tmp stampPath
  if !replayedAgainstSysroot then
    let mut modDigests : Std.HashMap Lean.Name String := {}
    for (mn, md) in env.header.moduleNames.zip env.header.moduleData do
      if !sysrootModules.contains mn then
        let some oDir ← findModuleOleanDir nonSysrootOleanDirs mn.toString envRemedy
          | throw (mkRefusal "kernel-replay: " s!"missing .olean for '{mn}'" envRemedy)
        let oh ← tryIO "kernel-replay: " envRemedy
          (Lake.computeBinFileHash (moduleArtifactPath oDir mn.toString ".olean"))
        let mut depDs : List String := []
        for imp in md.imports do
          if !sysrootModules.contains imp.module then
            let some d := modDigests.get? imp.module
              | throw (mkRefusal "kernel-replay: " s!"missing dep '{imp.module}'" envRemedy)
            depDs := d :: depDs
        modDigests := modDigests.insert mn (AspergillusV2.Temper.CacheKey.computeReplayModuleKey
          Lean.versionString mn.toString (toString oh) depDs).raw
    let localCacheDir ← liftIOExcept "kernel-replay: " envRemedy
      (ops.resolveXdgStateSubdir "local-replay-cache")
    let locSet : Std.HashSet Lean.Name := allLocalMods.foldl (fun s m => s.insert m.raw.toName) {}
    let mut okMods := trustedBaseModules
    let mut baseImps : Array Lean.Import := #[]
    let mut uncached : Array (Lean.Name × Lean.ModuleData × String) := #[]
    for (mn, md) in env.header.moduleNames.zip env.header.moduleData do
      if !trustedBaseModules.contains mn || locSet.contains mn then
        for i in md.imports do
          if trustedBaseModules.contains i.module then baseImps := baseImps.push i
        let some d := modDigests.get? mn
          | throw (mkRefusal "kernel-replay: " s!"missing replay digest for '{mn}'" envRemedy)
        let sp := localCacheDir / s!"{d}.ok"
        match ← probePathM "kernel-replay: " envRemedy sp with
        | .regularFile =>
          if md.imports.all (fun i => okMods.contains i.module) then okMods := okMods.insert mn
          else uncached := uncached.push (mn, md, d)
        | .absent => uncached := uncached.push (mn, md, d)
        | .directory | .symlink | .other =>
          throw (mkRefusal "kernel-replay: " s!"local stamp '{sp}' is not a file" envRemedy)
    if !uncached.isEmpty then
      let (_, sBase) ← tryIO "kernel-replay: " envRemedy do
        Lean.searchPathRef.set searchPath
        (Lean.importModulesCore (if uncached.size > 1 then baseImps else #[])).run
      let nextIdx ← Std.Mutex.new (0 : Nat)
      let resMut ← Std.Mutex.new <| Array.replicate uncached.size
        (Except.error "kernel-replay: missing worker result" : Except String Unit)
      let worker : IO Unit :=
        let rec loop : Nat → IO Unit
          | 0 => pure ()
          | rem + 1 => do
            let idx ← nextIdx.atomically (modifyGet fun i => (i, i + 1))
            if h : idx < uncached.size then
              let (mn, md, _) := uncached[idx]
              let r : Except String Unit ← try
                let (_, sM) ← (Lean.importModulesCore md.imports).run sBase
                let baseEnv ← Lean.finalizeImport sM md.imports {} 0 false false
                let consts : Std.HashMap Lean.Name Lean.ConstantInfo :=
                  (md.constNames.zip md.constants).foldl (fun m (n, c) => m.insert n c) {}
                let _ ← Lean.Kernel.Environment.replay consts baseEnv.toKernelEnv
                pure (.ok ())
              catch e =>
                pure (.error s!"kernel-replay: rejected local declaration of '{mn}': {e}")
              resMut.atomically (modify (·.setIfInBounds idx r))
              loop rem
        loop uncached.size
      let tasks ← (List.range (Nat.min 4 uncached.size)).mapM fun _ =>
        IO.asTask (prio := .dedicated) worker
      let mut firstErr : Option String := none
      for t in tasks do
        if let .error e := ← IO.wait t then
          if firstErr.isNone then firstErr := some s!"kernel-replay: worker failed: {e}"
      let mut toStamp : Array String := #[]
      for ((mn, md, d), res) in uncached.zip (← resMut.atomically get) do
        if let .error e := res then
          if firstErr.isNone then firstErr := some e
        else if md.imports.all (fun i => okMods.contains i.module) then
          okMods := okMods.insert mn
          toStamp := toStamp.push d
      tryIO "kernel-replay: " envRemedy do
        if !toStamp.isEmpty then IO.FS.createDirAll localCacheDir
        let pid ← IO.Process.getPID
        for d in toStamp do
          let tmp := localCacheDir / s!".{d}.ok.tmp.{pid}.{← IO.monoNanosNow}"
          IO.FS.writeFile tmp (d ++ "\n")
          IO.FS.rename tmp (localCacheDir / s!"{d}.ok")
      if let some err := firstErr then
        throw (mkRefusal "kernel-replay: " err envRemedy)

  let rep := checkEnvironment env sysrootModules bg.domainPureModules bg.inspectionPureModules
    bg.valuesModulePrefixes trustedBaseModules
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
    (AspergillusV2.MetaDoctrine.checkStringSplicedCodegen env sysrootModules allLocalMods).map
      (·.toViolationWithTag .stringSplicedCodegen)
  let emitterLibSet : Std.HashSet String :=
    disc.snapshot.exophial.emitterLibs.foldl (fun s e => s.insert e.raw) {}
  let anchoredEmitterMods : List NonEmptyText := dedupNonEmpty (
    disc.snapshot.exophial.emitterLibs ++
    (disc.snapshot.libs.filter fun l => emitterLibSet.contains l.name.raw).flatMap (·.modules))
  let emitterViols :=
    (AspergillusV2.SurfaceDoctrine.checkUnanchoredEmitters env bg.pureModules allLocalMods).map
      (·.toViolationWithTags .unanchoredEmitter .deadParallelSurface)
  let deadSurfaceViols :=
    (AspergillusV2.SurfaceDoctrine.checkDeadParallelSurfaces env bg.pureModules
      allLocalMods shellAndMetaMods bg.testModules).map
      (·.toViolationWithTags .unanchoredEmitter .deadParallelSurface)
  let (conceptsRaw, conceptViols) := extractAndCheckConceptDocstrings env bg.pureModules

  -- Inspect EVERY production module's `.lean` source file (pure, shell, exe, and metaLib) with its role.
  let parseEnv ← tryIO "lean-parse: " envRemedy (hydrateInitParsers env sysrootModules)
  let allProdSourceMods := dedupNonEmpty (bg.pureModules ++ bg.shellAndExeModules)
  let prodSourceModSet : Std.HashSet String := allProdSourceMods.foldl (fun s m => s.insert m.raw) {}
  let metaOnlySourceMods := bg.metaModules.filter fun m => !prodSourceModSet.contains m.raw
  let scanSourceWithRole (role : AspergillusV2.SourceDoctrine.ModuleSourceRole) (modNE : NonEmptyText) :
      DoctrineM (List ViolationKind) := do
    let (fullPath, labelPath) ← resolveModuleSourcePath disc.pkgRoot disc lakeSrcPath modNE.raw envRemedy
    let src ← tryIO "lean-parse: " envRemedy (IO.FS.readFile fullPath)
    let inputCtx := Lean.Parser.mkInputContext src labelPath
    let (_, initSt, _) ← tryIO "lean-parse: " envRemedy (Lean.Parser.parseHeader inputCtx)
    let findings :=
      AspergillusV2.SourceDoctrine.checkSourceCommandsForRole role parseEnv modNE inputCtx initSt
    pure (findings.map
      (·.toViolationWithTags .budgetOverrideInSource .evalInPureSource .compressedGolfSyntax))
  let prodSourceFacts ← allProdSourceMods.mapM (scanSourceWithRole .prodCoreOrShell)
  let metaSourceFacts ← metaOnlySourceMods.mapM (scanSourceWithRole .metaLib)
  let evalViols := prodSourceFacts.flatten ++ metaSourceFacts.flatten
  let proofQualityViols := AspergillusV2.ProofQuality.checkProofQuality env bg.pureModules
  let dedupeViols := AspergillusV2.Dedupe.checkDedupe env bg.pureModules proofQualityViols

  -- Test-suite doctrine inspection (`AspergillusV2.TestDoctrine`, `INV-TEST-01..07`, `INV-LIFT-01`).
  -- Loaded in a separate `Lean.importModules ... (loadExts := false)` environment so test modules
  -- NEVER mix into `pureModules` / `shellAndExeModules` (`INV-TEST-02`).
  let declaredTestLibMods : List NonEmptyText :=
    match disc.snapshot.exophial.testLib with
    | .unnamed => []
    | .named tl => (disc.snapshot.libs.filter fun l => l.name == tl).flatMap (·.modules)
  let declaredTestDriverMods : List NonEmptyText :=
    match disc.snapshot.testDriver with
    | .unnamed => []
    | .named td =>
      (disc.snapshot.exes.filter fun e => e.name == td).flatMap fun e => e.root :: e.modules
  let declaredTestSeeds := dedupNonEmpty (declaredTestLibMods ++ declaredTestDriverMods)
  let testDoctrineExplicit :=
    disc.snapshot.exophial.testHarnessModule != .none ||
    disc.snapshot.exophial.canonicalCounterexampleDecl != .none ||
    !disc.snapshot.exophial.boundaryEnums.isEmpty
  let harnessMods : List NonEmptyText :=
    match disc.snapshot.exophial.testHarnessModule with
    | .some hm => [hm]
    | .none    => declaredTestSeeds.filter fun m => m.raw.endsWith ".Harness"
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
          verifyModulesFreshAndOptions ops disc.pkgRoot irDir oleanDir [oleanDir] declaredTestSeeds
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
        pushDeps testEnv.header.moduleNames testSysrootMods
        let (testPinnedMods, testPinnedEntries) ←
          computePinnedExternalModules testEnv testSysrootMods localOleanDirs pinnedExternalOleanDirs envRemedy
        verifyPinnedExternalOleands testPinnedEntries oleanRemedy
        let testTrustedBaseMods : Std.HashSet Lean.Name :=
          testPinnedMods.fold (fun s mn => s.insert mn) (trustedBaseModules.fold (fun s mn => s.insert mn) testSysrootMods)
        let localLibModSet : Std.HashSet String :=
          localLibMods.foldl (fun s m => s.insert m.raw) {}
        let mut discoveredTestMods : List NonEmptyText := seedsToInspect
        for mn in testEnv.header.moduleNames do
          let ms := mn.toString
          if !testTrustedBaseMods.contains mn && !localLibModSet.contains ms then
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
          disc.snapshot.exophial.canonicalCounterexampleDecl
          boundarySourceMods
          disc.snapshot.exophial.boundaryEnums
        pure (findings.map (·.toViolationWithTags
          .testBypassesHarness
          .pureLogicInRuntimeTest
          .duplicateViolationWitness
          .subsumedByKernelProof
          .untestedBoundaryConstructor))

  let specificViolations :=
    bg.violations ++ shellProcViols ++ shellRegionViols ++ prodSafetyViols ++
    metaCodegenViols ++ emitterViols ++ deadSurfaceViols ++ evalViols ++
    conceptViols ++ rep.violations ++ proofQualityViols ++ dedupeViols ++ testDoctrineViols

  let roleAllowlistFindings :=
    AspergillusV2.ModuleRoleAllowlist.checkModuleRoleAllowlist env disc.snapshot bg
  let roleAllowlistViols :=
    (AspergillusV2.ModuleRoleAllowlist.filterSubsumedRoleFindings specificViolations roleAllowlistFindings).map
      (·.toViolationWithTag .disallowedFormForModuleRole)

  let localShellMods := bg.shellLibs.flatMap (·.modules)
  let localExeMods := bg.prodExes.flatMap (·.modules)
  let prodLedgerMods := dedupNonEmpty (bg.pureModules ++ localShellMods ++ localExeMods ++ bg.metaModules)
  let pkgInvariantsMdPath := disc.pkgRoot / "docs" / "invariants.md"
  let (invariantsMdPath, invProbe) ← do
    match ← probePathM "ledger: " envRemedy pkgInvariantsMdPath with
    | .absent =>
      if disc.pkgRoot != disc.repoRoot then
        let repoInvariantsMdPath := disc.repoRoot / "docs" / "invariants.md"
        pure (repoInvariantsMdPath, ← probePathM "ledger: " envRemedy repoInvariantsMdPath)
      else
        pure (pkgInvariantsMdPath, .absent)
    | p => pure (pkgInvariantsMdPath, p)
  let runtimeReachable :=
    AspergillusV2.ReachabilityAndLedger.computeRuntimeReachable env bg
  let defaultTargetSet : Std.HashSet String :=
    disc.snapshot.defaultTargets.foldl (fun s t => s.insert t.raw) {}
  let ledgerViols ← do
    match invProbe with
    | .regularFile =>
      let rawMd ← tryIO "ledger: " envRemedy (IO.FS.readFile invariantsMdPath)
      match NonEmptyText.parse rawMd with
      | .ok mdNE =>
        let lFindings :=
          AspergillusV2.ReachabilityAndLedger.checkInvariantLedgerCoverage
            env prodLedgerMods mdNE runtimeReachable defaultTargetSet bg
        pure (lFindings.map (·.toViolationWithTag .incompleteInvariantLedger))
      | .error _ => pure []
    | _ => pure []

  let priorViolations := specificViolations ++ roleAllowlistViols
  let reachFindings :=
    AspergillusV2.ReachabilityAndLedger.checkMainReachability env disc.snapshot bg
  let reachViols :=
    (AspergillusV2.ReachabilityAndLedger.filterSubsumedReachabilityFindings priorViolations reachFindings).map
      (·.toViolationWithTag .unreachableRuntimeDecl)

  let allViolations := priorViolations ++ reachViols ++ ledgerViols
  pushDeps env.header.moduleNames sysrootModules
  xr.modify (declaredTestSeeds.flatMap (modArts irDir oleanDir ·.raw) ++ ·)

  if !allViolations.isEmpty then
    return .violations allViolations

  let conceptTyped ← liftPure "concept: " (NonEmptyText.ofLiteral "fix empty Concept docstring")
    (conceptsRaw.mapM fun (dn, s) => do
      let d ← NonEmptyText.parse dn
      let t ← NonEmptyText.parse s
      pure { declName := d, sentence := t : ConceptBinding })

  let declsCount ← liftPure "doctrine: " envRemedy (FiniteCount.parse rep.checkedDeclarations.length)
  let thmsCount ← liftPure "doctrine: " envRemedy (FiniteCount.parse rep.checkedTheorems.length)
  return .clean {
    packageName     := disc.snapshot.packageName
    concepts        := conceptTyped
    checkedDecls    := declsCount
    checkedTheorems := thmsCount
  }
def inspectLoadedLeanEnvWith (ops : DoctrineOps) (_repoRoot : System.FilePath)
    (loaded : LoadedRepoEnv) (replayExternal : ExternalReplayPolicy := .localOnly) :
    ExceptT Refusal IO CheckOutcome := do
  inspectLoadedLeanEnvCore ops (← IO.mkRef []) loaded replayExternal

/-- Phase 2 (environment inspection): load the repository's `Lean.Environment` once via
    `loadRepoLeanEnvWith` and run `inspectLoadedLeanEnvWith`. -/
def inspectLeanEnvWith (ops : DoctrineOps) (repoRoot : System.FilePath)
    (disc : DiscoveredBuildGraph) (replayExternal : ExternalReplayPolicy := .localOnly) :
    ExceptT Refusal IO CheckOutcome := do
  let loaded ← loadRepoLeanEnvWith ops repoRoot disc
  inspectLoadedLeanEnvWith ops repoRoot loaded replayExternal

/-- Discover `lakefile.toml` in `repoRoot` and run `inspectLeanEnvWith` (returning an empty clean
    summary when `repoRoot` has no Lean project). Designed for two-phase callers (e.g. `exophial5`)
    that run `checkBuildGraphWith` in an earlier effect step. -/
def inspectRepoLeanEnvWith (ops : DoctrineOps) (repoRoot : System.FilePath)
    (pkgScope : PackageScope := .repoRoot) (replayExternal : ExternalReplayPolicy := .localOnly) :
    ExceptT Refusal IO CheckOutcome := do
  match ← discoverBuildGraphWith ops repoRoot pkgScope with
  | none => return .clean (CleanSummary.empty .unnamed)
  | some disc =>
    if disc.checkedModules.isEmpty then
      return .clean (CleanSummary.empty disc.snapshot.packageName)
    inspectLeanEnvWith ops repoRoot disc replayExternal

private def encodeCheckCache (key : String) (out : CheckOutcome)
    (extra : List (String × String)) : Json :=
  Json.mkObj <| [("version", Json.str s!"v2:{key}"), ("extraDeps", Lean.toJson extra)] ++
    match out with
    | .clean s => [("outcome", .str "clean"), ("checkedDecls", Lean.toJson s.checkedDecls.val),
        ("checkedTheorems", Lean.toJson s.checkedTheorems.val),
        ("concepts", Lean.toJson (s.concepts.map fun c => (c.declName.raw, c.sentence.raw)))]
    | .violations vs => [("outcome", .str "violations"), ("violations", .arr (vs.toArray.map
        fun v => Json.mkObj [("tag", .str v.tag.code), ("target", .str v.target.raw),
          ("detail", .str v.detail.raw)]))]
private def decodeCheckCache (pkgName : PackageName) (key : String) (j : Json) :
    Except String (CheckOutcome × List (String × String)) := do
  if (← j.getObjValAs? String "version") != s!"v2:{key}" then throw "version mismatch"
  let extra ← j.getObjValAs? (List (String × String)) "extraDeps"
  match ← j.getObjValAs? String "outcome" with
  | "clean" =>
    let cs ← (← j.getObjValAs? (List (String × String)) "concepts").mapM fun (a, b) =>
      ConceptBinding.mk <$> NonEmptyText.parse a <*> NonEmptyText.parse b
    return (.clean ⟨⟨pkgName, ← FiniteCount.parse (← j.getObjValAs? Nat "checkedDecls"),
      ← FiniteCount.parse (← j.getObjValAs? Nat "checkedTheorems")⟩, cs⟩, extra)
  | "violations" =>
    let vs ← (← j.getObjValAs? (Array Json) "violations").toList.mapM fun vj => do
      let s ← vj.getObjValAs? String "tag"
      let some tag := ViolationTag.all.find? (·.code == s) | throw "unknown tag"
      ViolationKind.mk tag <$> NonEmptyText.parse (← vj.getObjValAs? String "target") <*>
        NonEmptyText.parse (← vj.getObjValAs? String "detail")
    if vs.isEmpty then throw "empty violations" else return (.violations vs, extra)
  | _ => throw "unknown outcome"

/-- Run the complete single-shot doctrine check (build-graph check + `.olean` freshness +
    kernel replay + `TypeDoctrine` + `ProofQuality`) parameterized by `ops`. -/
def runDoctrineCheckWith (ops : DoctrineOps) (repoRoot : System.FilePath)
    (pkgScope : PackageScope := .repoRoot) (replayExternal : ExternalReplayPolicy := .localOnly) :
    ExceptT Refusal IO CheckOutcome := do
  let some disc ← discoverBuildGraphWith ops repoRoot pkgScope | return .clean (.empty .unnamed)
  if let v :: vs := checkBuildGraphSnapshot disc.snapshot then return .violations (v :: vs)
  if disc.checkedModules.isEmpty then return .clean (.empty disc.snapshot.packageName)
  let ir := disc.buildDir / "ir"
  let ol := disc.buildDir / "lib" / "lean"
  let slot? ← runE do
    let bin ← IO.FS.realPath (← IO.appPath)
    let md ← bin.metadata
    let lk ← IO.FS.realPath ⟨← ops.resolveLakeBin⟩
    let ps := disc.checkedModules.flatMap (fun m => modArts ir ol m.raw) ++
      [disc.repoRoot / "subtrees.tsv", disc.repoRoot / "docs/invariants.md"] ++
      (["lakefile.toml", "lean-toolchain", "lake-manifest.json", ".lake/package-overrides.json",
        "docs/invariants.md"] ++ disc.scopedLeanRel).map fun (r : String) => disc.pkgRoot / r
    return (← ops.resolveXdgStateSubdir "check-verdict-cache", computeCheckVerdictKey
      s!"{bin}:{md.byteSize}:{md.modified.sec}:{md.modified.nsec}" Lean.versionString lk.toString
      (scopeRelDir disc.pkgScope) (reprStr replayExternal) ((← hashPaths ps).map toString))
  if let some cached ← runE do
    let some (cd, k) := slot? | throw ""
    if (← probePathLocal (cd / s!"{k.raw}.json")) != .regularFile then throw ""
    let (out, e) ← decodeCheckCache disc.snapshot.packageName k.raw
      (← Json.parse (← IO.FS.readFile (cd / s!"{k.raw}.json")))
    if (← hashPaths (e.map fun p => ⟨p.1⟩)) != e then throw "" else return out
  then return cached
  verifyModulesFreshAndOptions ops disc.pkgRoot ir ol [ol] disc.checkedModules ""
    (NonEmptyText.ofLiteral "run `lake build` for up-to-date .olean artifacts")
  let xr ← IO.mkRef []
  let out ← inspectLoadedLeanEnvCore ops xr (← loadRepoLeanEnvWith ops repoRoot disc) replayExternal
  if let some (cd, k) := slot? then let _ ← runE do
    IO.FS.createDirAll cd
    let tmp := cd / s!".{k.raw}.tmp.{← IO.monoNanosNow}"
    IO.FS.writeFile tmp (encodeCheckCache k.raw out (← hashPaths (← xr.get))).compress
    IO.FS.rename tmp (cd / s!"{k.raw}.json")
  return out

end AspergillusV2Shell.Doctrine
