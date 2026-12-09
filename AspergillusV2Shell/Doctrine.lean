import Lean
import Lean.Data.Json
import Lake.Load.Toml
import Lake.Config.Glob
import Lake.Config.Artifact
import Lake.Toml.Decode
import AspergillusV2.TypeDoctrine
import AspergillusV2.ProofQuality
import AspergillusV2.Types.Values
import AspergillusV2.Types.Domain
import AspergillusV2Shell.ExternalTool
import AspergillusV2Shell.Store

/-!
  Thin Lake build-graph + `Lean.Environment` loader and `AspergillusV2.TypeDoctrine` runner
  (`AspergillusV2Shell.Doctrine`).
  - Zero hand-rolled TOML parsing: decodes `lakefile.toml` directly through Lake's own
    `Lake.Toml.loadToml`, `Lake.PackageConfig.decodeToml`, `Lake.LeanLibConfig.decodeToml`,
    `Lake.LeanExeConfig.decodeToml`, and `Lake.Glob.forEachModuleIn`.
  - Verifies `.olean` freshness via Lake's content-hash check (`lake --no-build --rehash build`)
    plus `.setup.json` strict-option verification and mandatory `lean-toolchain` regular file.
  - Zero `System.FilePath.pathExists`; all subprocesses confined to `ExternalTool`.
  - `buildDir` is Lake's decoded `Lake.PackageConfig.buildDir`; the `.olean` search path is set
    directly (never from the ambient `LEAN_PATH`), and every local declaration is replayed through
    `Lean.Kernel.Environment.replay` (`docs/invariants.md` INV-ARCH-09).
-/

namespace AspergillusV2Shell.Doctrine

open Lean (Json)
open AspergillusV2.Types.Values
open AspergillusV2.Types.Domain
open AspergillusV2Shell.ExternalTool
open AspergillusV2Shell.Store
open AspergillusV2.TypeDoctrine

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
    (remedy : NonEmptyText) : ShellM String := do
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
    (remedy : NonEmptyText) : ShellM Unit := do
  if relNorm.isEmpty then
    return ()
  let segs := (relNorm.splitOn "/").filter (!·.isEmpty)
  let mut cur := root
  for seg in segs do
    cur := cur / seg
    match ← probePathShell "build-graph: " remedy cur with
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

private def moduleRelPathIn (srcDirNorm : String) (modName : String) : String :=
  let base := String.intercalate "/" (modName.splitOn ".") ++ ".lean"
  if srcDirNorm.isEmpty then base else srcDirNorm ++ "/" ++ base

private def moduleDirPrefixIn (srcDirNorm : String) (modName : String) : String :=
  let base := String.intercalate "/" (modName.splitOn ".") ++ "/"
  if srcDirNorm.isEmpty then base else srcDirNorm ++ "/" ++ base

private def relPathToModuleName (srcDirNorm : String) (relPath : String) : String :=
  let stripped :=
    if !srcDirNorm.isEmpty && relPath.startsWith (srcDirNorm ++ "/") then
      (relPath.drop (srcDirNorm.length + 1)).toString
    else relPath
  let noExt := if stripped.endsWith ".lean" then (stripped.dropEnd 5).toString else stripped
  String.intercalate "." ((noExt.splitOn "/").filter (fun s => !s.isEmpty))

private def moduleToSetupJsonPath (irDir : System.FilePath) (modName : String) : System.FilePath :=
  let rel := String.intercalate "/" (modName.splitOn ".") ++ ".setup.json"
  irDir / rel

private def moduleToOleanPath (oleanDir : System.FilePath) (modName : String) : System.FilePath :=
  let rel := String.intercalate "/" (modName.splitOn ".") ++ ".olean"
  oleanDir / rel

private def moduleToTracePath (oleanDir : System.FilePath) (modName : String) : System.FilePath :=
  let rel := String.intercalate "/" (modName.splitOn ".") ++ ".trace"
  oleanDir / rel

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

private def formatTomlDecodeErrors (scope : String) (errs : Array Lake.Toml.DecodeError) : String :=
  let msgs := errs.toList.map (·.msg)
  s!"Lake TOML decode error(s) in {scope}: {String.intercalate "; " msgs}"

private def resolveEmptyLakeCacheParent : ShellM System.FilePath := do
  let remedy := NonEmptyText.ofLiteral "set XDG_STATE_HOME or HOME to an absolute writable directory"
  match ← IO.getEnv "XDG_STATE_HOME" with
  | some s =>
    let t := s.trimAscii.toString
    if !t.isEmpty then
      if !t.startsWith "/" then
        throw (mkRefusal "olean: " s!"XDG_STATE_HOME must be an absolute path: {t}" remedy)
      return System.FilePath.mk t / "aspergillus" / "tmp"
  | none => pure ()
  match ← IO.getEnv "HOME" with
  | some h =>
    let t := h.trimAscii.toString
    if t.isEmpty then throw (mkRefusal "olean: " "HOME environment variable is empty" remedy)
    if !t.startsWith "/" then throw (mkRefusal "olean: " s!"HOME must be an absolute path: {t}" remedy)
    return System.FilePath.mk t / ".local" / "state" / "aspergillus" / "tmp"
  | none => throw (mkRefusal "olean: " "HOME environment variable is unset" remedy)

private def verifyTraceAndOutputs (oleanDir : System.FilePath) (modName : String)
    (requireSynthetic : Bool) : ShellM (Option String) := do
  let tracePath := moduleToTracePath oleanDir modName
  let remedy := NonEmptyText.ofLiteral "run `lake build` so .olean and Lake trace metadata match compiled outputs"
  match ← probePathShell "olean: " remedy tracePath with
  | .absent =>
    return some s!"{modName}: missing Lake trace metadata {tracePath}"
  | .directory | .symlink | .other =>
    return some s!"{modName}: Lake trace metadata {tracePath} is not a regular file"
  | .regularFile =>
    let txt ← tryShellIO "olean: " remedy (IO.FS.readFile tracePath)
    match Json.parse txt with
    | .error e => return some s!"{modName}: malformed JSON in {tracePath}: {e}"
    | .ok (.obj obj) =>
      let hasDepHash := match obj.get? "depHash" with
        | some (.str s) => !s.trimAscii.isEmpty
        | _ => false
      if !hasDepHash then
        return some s!"{modName}: missing or empty 'depHash' in {tracePath}"
      if requireSynthetic then
        let isSynthetic := match obj.get? "synthetic" with
          | some (.bool true) => true
          | _ => false
        if !isSynthetic then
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
      let modBase := String.intercalate "/" (modName.splitOn ".")
      let mut sawOlean := false
      for entryJson in outputsArr do
        let entryStr ← match entryJson with
          | .str s => pure s
          | _ => return some s!"{modName}: non-string entry in 'outputs.o' of {tracePath}"
        let descr ← match Lake.ArtifactDescr.ofFilePath? (System.FilePath.mk entryStr) with
          | .ok d => pure d
          | .error e => return some s!"{modName}: malformed artifact descriptor '{entryStr}' in {tracePath}: {e}"
        if descr.ext.isEmpty || descr.ext.contains '/' || descr.ext.contains '\\' ||
            (descr.ext.splitOn "..").length > 1 then
          return some s!"{modName}: unsafe artifact extension '{descr.ext}' in {tracePath}"
        if descr.ext == "olean" then
          sawOlean := true
        let artPath := oleanDir / s!"{modBase}.{descr.ext}"
        match ← probePathShell "olean: " remedy artPath with
        | .regularFile => pure ()
        | probe =>
          return some s!"{modName}: declared Lake output {artPath} is {probe.describe} (expected regular file)"
        let actualHash ← tryShellIO "olean: " remedy (Lake.computeBinFileHash artPath)
        if actualHash != descr.hash then
          return some s!"{modName}: .olean content-hash mismatch on {artPath} (actual={actualHash}, trace={descr.hash})"
      if !sawOlean then
        return some s!"{modName}: missing .olean entry in 'outputs.o' of {tracePath}"
      return none
    | .ok _ => return some s!"{modName}: non-object JSON in {tracePath}"

private def verifySetupJsonOptions (irDir oleanDir : System.FilePath) (modName : String) :
    ShellM (Option String) := do
  let setupPath := moduleToSetupJsonPath irDir modName
  let remedy := NonEmptyText.ofLiteral "run `lake build` so .olean and .setup.json reflect lakefile.toml options"
  match ← probePathShell "olean: " remedy setupPath with
  | .absent =>
    -- When Lake restores a module from its content-addressed artifact cache (`LAKE_CACHE_DIR`),
    -- `.setup.json` is omitted and Lake writes a synthetic `.trace` binding `depHash` and `outputs.o`.
    verifyTraceAndOutputs oleanDir modName true
  | .directory | .symlink | .other =>
    return some s!"{modName}: Lake setup metadata {setupPath} is not a regular file"
  | .regularFile =>
    let txt ← tryShellIO "olean: " remedy (IO.FS.readFile setupPath)
    match Json.parse txt with
    | .error e => return some s!"{modName}: malformed JSON in {setupPath}: {e}"
    | .ok (.obj obj) =>
      match obj.get? "plugins" with
      | some (.arr ps) =>
        if !ps.isEmpty then
          return some s!"{modName}: compiled with non-empty compiler plugins in {setupPath}"
      | _ => pure ()
      match obj.get? "options" with
      | some (.obj opts) =>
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
      | _ => return some s!"{modName}: missing 'options' object in {setupPath}"
    | .ok _ => return some s!"{modName}: non-object JSON in {setupPath}"

private def findModuleOleanDir (oleanDirs : List System.FilePath) (modName : String)
    (remedy : NonEmptyText) : ShellM (Option System.FilePath) := do
  for dir in oleanDirs do
    let op := moduleToOleanPath dir modName
    match ← probePathShell "olean: " remedy op with
    | .regularFile => return some dir
    | _ => pure ()
  return none

private def verifyModulesFreshWithIsolatedCache (root : System.FilePath)
    (oleanDirs : List System.FilePath) (mods : List NonEmptyText) (lakeTargets : Array String)
    (oleanRemedy : NonEmptyText) : ShellM (List (NonEmptyText × System.FilePath)) := do
  -- Fail closed immediately if any expected `.olean` is absent on disk (never let
  -- `lake --no-build --rehash` silently restore a missing `.olean` from a warm `LAKE_CACHE_DIR`).
  let mut missingOleand : List String := []
  let mut resolved : List (NonEmptyText × System.FilePath) := []
  for m in mods do
    match ← findModuleOleanDir oleanDirs m.raw oleanRemedy with
    | some dir => resolved := (m, dir) :: resolved
    | none =>
      let checkedPaths := oleanDirs.map fun d => (moduleToOleanPath d m.raw).toString
      missingOleand := s!"{m.raw} (absent at {String.intercalate ", " checkedPaths})" :: missingOleand
  if !missingOleand.isEmpty then
    throw (mkRefusal "olean: "
      s!"stale or missing .olean artifact(s) on disk: {String.intercalate "; " missingOleand.reverse}"
      oleanRemedy)

  -- Run `lake --no-build --rehash build` with an isolated empty writable `LAKE_CACHE_DIR` so
  -- stale `.olean`s cannot be silently replaced from a host cache during read-only `check`.
  let cacheParent ← resolveEmptyLakeCacheParent
  tryShellIO "olean: " oleanRemedy (IO.FS.createDirAll cacheParent)
  let pid ← IO.Process.getPID
  let ns ← IO.monoNanosNow
  let emptyCacheDir := cacheParent / s!"rehash-empty-cache-{pid}-{ns}"
  tryShellIO "olean: " oleanRemedy (IO.FS.createDirAll emptyCacheDir)
  let rehashArgs := #["--offline", "--no-build", "--rehash", "build"] ++ lakeTargets
  let rehashRes ← runTool .lake rehashArgs .probeExitStatus (some root)
    #[("LAKE_CACHE_DIR", some emptyCacheDir.toString)]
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
  | .ok (.exitedZero _ _), .ok () => return resolved.reverse

private structure DiscoveredBuildGraph where
  snapshot       : BuildGraphSnapshot
  pkgSrcDirNorm  : String
  allSrcDirsNorm : List String
  modToRelPath   : Std.HashMap String String
  checkedModules : List NonEmptyText
  buildTargets   : List String
  /-- Lake's decoded `buildDir` resolved against the repository root (`lake` itself resolves it so). -/
  buildDir       : System.FilePath

private def decodeExophialSection (tbl : Lake.Toml.Table) (remedy : NonEmptyText) :
    ShellM (PackageName × PackageName) := do
  match tbl.find? `exophial with
  | none => return (.unnamed, .unnamed)
  | some (.table _ etbl) =>
    let mut insp : PackageName := .unnamed
    let mut shell : PackageName := .unnamed
    for (k, v) in etbl.items do
      match k.toString, v with
      | "inspectionLib", .string _ s =>
        let ne ← liftPure "build-graph: " remedy (NonEmptyText.parse s.trimAscii.toString)
        insp := .named ne
      | "shellLib", .string _ s =>
        let ne ← liftPure "build-graph: " remedy (NonEmptyText.parse s.trimAscii.toString)
        shell := .named ne
      | key, _ =>
        throw (mkRefusal "build-graph: "
          s!"invalid or unknown key '{key}' in [exophial] section of lakefile.toml"
          remedy)
    return (insp, shell)
  | some _ =>
    throw (mkRefusal "build-graph: " "[exophial] in lakefile.toml must be a TOML table" remedy)

private def resolveDepPath (baseDir : System.FilePath) (raw : String) : System.FilePath :=
  let t := raw.trimAscii.toString
  let p := System.FilePath.mk t
  if p.isAbsolute || t.startsWith "/" then p else baseDir / p

private def rejectLakefileLeanInDir (dir : System.FilePath) (label : String)
    (remedy : NonEmptyText) : ShellM Unit := do
  let lf := dir / "lakefile.lean"
  match ← probePathShell "build-graph: " remedy lf with
  | .absent => pure ()
  | .regularFile | .directory | .symlink | .other =>
    throw (mkRefusal "build-graph: "
      s!"lakefile.lean is forbidden (Lake executes arbitrary Lean code in lakefile.lean) in {label} ({dir})"
      (NonEmptyText.ofLiteral "delete lakefile.lean and declare the build graph solely in lakefile.toml"))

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
    ShellM (List TomlRequireEntry) := do
  match tbl.find? `require with
  | none => return []
  | some (.array _ items) =>
    let mut entries : List TomlRequireEntry := []
    for item in items do
      match item with
      | .table _ rtbl =>
        let optStr (key : Lean.Name) (fieldLabel : String) : ShellM (Option String) := do
          match rtbl.find? key with
          | none => return none
          | some (.string _ s) =>
            let t := s.trimAscii.toString
            return if t.isEmpty then none else some t
          | some _ =>
            throw (mkRefusal "build-graph: " s!"[[require]].{fieldLabel} in lakefile.toml must be a string" remedy)
        let name ← optStr `name "name"
        let path ← optStr `path "path"
        let git ←
          match rtbl.find? `git with
          | none => pure none
          | some (.string _ s) =>
            let t := s.trimAscii.toString
            pure (if t.isEmpty then none else some t)
          | some (.table _ gtbl) =>
            match gtbl.find? `url with
            | some (.string _ s) =>
              let t := s.trimAscii.toString
              pure (if t.isEmpty then none else some t)
            | _ =>
              throw (mkRefusal "build-graph: " "[[require]].git table in lakefile.toml must contain string `url`" remedy)
          | some _ =>
            throw (mkRefusal "build-graph: " "[[require]].git in lakefile.toml must be a string or table" remedy)
        let rev ← optStr `rev "rev"
        let subDir ← optStr `subDir "subDir"
        entries := { name, path, git, rev, subDir } :: entries
      | _ =>
        throw (mkRefusal "build-graph: " "[[require]] entry in lakefile.toml must be a table" remedy)
    return entries.reverse
  | some _ =>
    throw (mkRefusal "build-graph: " "require in lakefile.toml must be an array of tables" remedy)

private def collectManifestDepEntries (pkgDir : System.FilePath) (remedy : NonEmptyText) :
    ShellM (List ManifestPkgEntry × Option System.FilePath) := do
  let manifestPath := pkgDir / "lake-manifest.json"
  match ← probePathShell "build-graph: " remedy manifestPath with
  | .absent => return ([], none)
  | .directory | .symlink | .other =>
    throw (mkRefusal "build-graph: "
      s!"lake-manifest.json is not a regular file in {pkgDir}"
      remedy)
  | .regularFile =>
    let txt ← tryShellIO "build-graph: " remedy (IO.FS.readFile manifestPath)
    match Json.parse txt with
    | .error e =>
      throw (mkRefusal "build-graph: " s!"malformed JSON in {manifestPath}: {e}" remedy)
    | .ok (.obj obj) =>
      let pkgsDirRel : String :=
        match obj.get? "packagesDir" with
        | some (.str s) =>
          let t := s.trimAscii.toString
          if t.isEmpty then ".lake/packages" else t
        | _ => ".lake/packages"
      let pkgsDir := resolveDepPath pkgDir pkgsDirRel
      let mut entries : List ManifestPkgEntry := []
      match obj.get? "packages" with
      | none => pure ()
      | some (.arr ps) =>
        for entry in ps do
          match entry with
          | .obj pobj =>
            let pkgName : String :=
              match pobj.get? "name" with
              | some (.str s) => s.trimAscii.toString
              | _ => "<unnamed>"
            match pobj.get? "configFile" with
            | some (.str cf) =>
              let t := cf.trimAscii.toString
              if !t.isEmpty && t != "lakefile.toml" then
                throw (mkRefusal "build-graph: "
                  s!"lakefile.lean is forbidden: {manifestPath} declares non-TOML configFile '{t}' for package '{pkgName}'"
                  (NonEmptyText.ofLiteral "delete lakefile.lean and declare all packages solely via lakefile.toml"))
            | _ => pure ()
            let optJsonStr (k : String) : Option String :=
              match pobj.get? k with
              | some (.str s) =>
                let t := s.trimAscii.toString
                if t.isEmpty then none else some t
              | _ => none
            let pkgType : String :=
              match optJsonStr "type" with
              | some s => s
              | none => ""
            entries := {
              name    := pkgName
              pkgType := pkgType
              dir     := optJsonStr "dir"
              url     := optJsonStr "url"
              rev     := optJsonStr "rev"
              subDir  := optJsonStr "subDir"
            } :: entries
          | _ =>
            throw (mkRefusal "build-graph: "
              s!"non-object entry in 'packages' array of {manifestPath}"
              remedy)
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
    (remedy : NonEmptyText) : ShellM (Option System.FilePath) := do
  match ← probePathShell "build-graph: " remedy repoPath with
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
    match ← probePathShell "build-graph: " remedy dotGit with
    | .directory => return some dotGit
    | .symlink =>
      throw (mkRefusal "build-graph: "
        s!"refusing symlinked .git entry in git dependency {label} at '{dotGit}'"
        remedy)
    | .regularFile =>
      let txt ← tryShellIO "build-graph: " remedy (IO.FS.readFile dotGit)
      let trimmed := txt.trimAscii.toString
      if trimmed.startsWith "gitdir:" then
        let rawTarget := (trimmed.drop "gitdir:".length).toString.trimAscii.toString
        let target := resolveDepPath repoPath rawTarget
        match ← probePathShell "build-graph: " remedy target with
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
      let headProbe ← probePathShell "build-graph: " remedy (repoPath / "HEAD")
      let objsProbe ← probePathShell "build-graph: " remedy (repoPath / "objects")
      match headProbe, objsProbe with
      | .regularFile, .directory => return some repoPath
      | _, _ => return none

/-- Inspect every path in commit/ref `rev` of `gitDir` via `git --git-dir=<gitDir> ls-tree -r --name-only <rev>`
    and refuse immediately if any `lakefile.lean` exists (or if `git ls-tree` fails). -/
private def rejectLakefileLeanInGitTree (gitDir : System.FilePath) (rev : String) (label : String)
    (remedy : NonEmptyText) : ShellM Unit := do
  let res ← liftIOExcept "build-graph: " remedy
    (runTool .git #["--git-dir", gitDir.toString, "ls-tree", "-r", "--name-only", rev] .probeExitStatus none)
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
private def verifyMaterializedGitHead (gitDir : System.FilePath) (expectedRev : String) (label : String)
    (remedy : NonEmptyText) : ShellM Unit := do
  let res ← liftIOExcept "build-graph: " remedy
    (runTool .git #["--git-dir", gitDir.toString, "rev-parse", "HEAD"] .probeExitStatus none)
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

private def listPackageSubdirsIfPresent (dir : System.FilePath) (remedy : NonEmptyText) :
    ShellM (List System.FilePath) := do
  match ← probePathShell "build-graph: " remedy dir with
  | .absent | .regularFile | .other => return []
  | .directory =>
    let entries ← tryShellIO "build-graph: " remedy dir.readDir
    return entries.toList.map (·.path)
  | .symlink =>
    match ← dir.metadata.toBaseIO with
    | .ok md =>
      if md.type == .dir then
        let entries ← tryShellIO "build-graph: " remedy dir.readDir
        return entries.toList.map (·.path)
      else return []
    | .error (.noFileOrDirectory ..) | .error (.inappropriateType ..) => return []
    | .error e =>
      throw (mkRefusal "build-graph: " s!"cannot stat package directory {dir}: {e}" remedy)

/-- Fail-closed recursive check rejecting `lakefile.lean` in the root repo, every `[[require]]`
    dependency (path, local `file://`/bare/non-bare git repo via working tree + `git ls-tree`,
    or named package), every package listed in `lake-manifest.json`, and every entry under
    `packagesDir` / `.lake/packages`, AND refusing unmaterialized or rev-mismatched git
    dependencies BEFORE any `lake` subprocess is ever spawned (`DA-LEAN-01`). -/
private def checkNoLakefileLeanInDeps (root : System.FilePath) (rootTbl : Lake.Toml.Table)
    (rootPkgsDir : System.FilePath) (remedy : NonEmptyText) : ShellM Unit := do
  let visitedRef ← IO.mkRef ({} : Std.HashSet String)
  let rec inspectPkg (rem : Nat) (isRoot : Bool) (pkgDir : System.FilePath)
      (preloadedTbl? : Option Lake.Toml.Table) (preloadedPkgsDir? : Option System.FilePath) :
      ShellM Unit := do
    match rem with
    | 0 =>
      throw (mkRefusal "build-graph: "
        s!"dependency package nesting depth exceeded while inspecting '{pkgDir}' for forbidden lakefile.lean"
        remedy)
    | rem' + 1 =>
      let canonKey : String ← match ← (IO.FS.realPath pkgDir).toBaseIO with
        | .ok rp => pure rp.toString
        | .error _ => pure pkgDir.toString
      let visited ← visitedRef.get
      if visited.contains canonKey then
        return ()
      visitedRef.set (visited.insert canonKey)
      rejectLakefileLeanInDir pkgDir (if isRoot then "repository root" else "dependency package") remedy
      let (tbl?, pkgsDir) ←
        match preloadedTbl? with
        | some t =>
          let pd := match preloadedPkgsDir? with
            | some d => d
            | none => pkgDir / ".lake" / "packages"
          pure (some t, pd)
        | none =>
          let depTomlPath := pkgDir / "lakefile.toml"
          match ← probePathShell "build-graph: " remedy depTomlPath with
          | .regularFile =>
            let txt ← tryShellIO "build-graph: " remedy (IO.FS.readFile depTomlPath)
            let ictx := Lean.Parser.mkInputContext txt depTomlPath.toString
            let t ← match ← (Lake.Toml.loadToml ictx).toIO' with
              | .ok parsed => pure parsed
              | .error msgLog =>
                let msgs ← msgLog.toList.mapM (fun m => m.toString)
                throw (mkRefusal "build-graph: "
                  s!"malformed TOML in dependency {depTomlPath}: {String.intercalate "; " msgs}"
                  remedy)
            let pdStr :=
              match (t.tryDecodeD `packagesDir ".lake/packages").run #[] with
              | .ok s _ =>
                let tr := s.trimAscii.toString
                if tr.isEmpty then ".lake/packages" else tr
              | .error e _ => nomatch e
            pure (some t, resolveDepPath pkgDir pdStr)
          | .absent | .directory | .symlink | .other =>
            pure (none, pkgDir / ".lake" / "packages")
      let reqEntries ← match tbl? with
        | some t => collectTomlRequireEntries t remedy
        | none => pure []
      let (manifestEntries, manifestPkgsDir?) ← collectManifestDepEntries pkgDir remedy
      let effPkgsDir := match manifestPkgsDir? with | some d => d | none => pkgsDir
      let manifestByName : Std.HashMap String ManifestPkgEntry :=
        manifestEntries.foldl (init := {}) fun m e => m.insert e.name e
      let mut reqDirs : List System.FilePath := []
      let inspectGitDep (depName : Option String) (rawUrl : String) (tomlRev? manifestRev? subDir? : Option String) :
          ShellM Unit := do
        let label := match depName with | some n => s!"'{n}' ({rawUrl})" | none => s!"({rawUrl})"
        let revsRaw := ([tomlRev?, manifestRev?].filterMap id).eraseDups
        let revsToCheck := if revsRaw.isEmpty then ["HEAD"] else revsRaw
        -- 1. If the git URL points to a local path (`file://...` or bare/non-bare local path),
        --    inspect BOTH its working tree and `git --git-dir=... ls-tree` BEFORE running Lake.
        match extractLocalGitPath? pkgDir rawUrl with
        | some localRepo =>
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
              rejectLakefileLeanInGitTree gd r label remedy
        | none => pure ()
        -- 2. Refuse unmaterialized git dependencies (read-only `check` must never clone!),
        --    verify materialized checkout has zero `lakefile.lean` in working tree or target revs,
        --    and verify HEAD matches `lake-manifest.json` rev (when declared).
        if let some nm := depName then
          let matDir := effPkgsDir / nm
          match ← probePathShell "build-graph: " remedy matDir with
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
              rejectLakefileLeanInGitTree mgd "HEAD" s!"materialized {label}" remedy
              for r in revsToCheck do
                rejectLakefileLeanInGitTree mgd r s!"materialized {label}" remedy
              if let some mrev := manifestRev? then
                verifyMaterializedGitHead mgd mrev label remedy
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
      for me in manifestEntries do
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
      let mut scanRoots : List System.FilePath := [pkgsDir]
      match manifestPkgsDir? with
      | some mpd =>
        if !scanRoots.contains mpd then scanRoots := mpd :: scanRoots
      | none => pure ()
      if !scanRoots.contains defaultPkgsDir then
        scanRoots := defaultPkgsDir :: scanRoots
      let mut pkgDirEntries : List System.FilePath := []
      for sr in scanRoots do
        let ents ← listPackageSubdirsIfPresent sr remedy
        pkgDirEntries := pkgDirEntries ++ ents
      let nextDirs := reqDirs.reverse ++ manifestDirs.reverse ++ pkgDirEntries
      for dep in nextDirs do
        inspectPkg rem' false dep none none
  inspectPkg 32 true root (some rootTbl) (some rootPkgsDir)

/-- Extract `[exophial].shellLib` and `[aspergillus].shellLib` names declared in a dependency's
    `lakefile.toml` (`INV-ARCH-01`, `W5c`). -/
private def decodeDepShellLibNames (tbl : Lake.Toml.Table) : List String :=
  let fromSec (secName : Lean.Name) : List String :=
    match tbl.find? secName with
    | some (.table _ stbl) =>
      match stbl.find? `shellLib with
      | some (.string _ s) =>
        let t := s.trimAscii.toString
        if t.isEmpty then [] else [t]
      | _ => []
    | _ => []
  (fromSec `exophial ++ fromSec `aspergillus).eraseDups

/-- Recursively discover `shellLib` roots and modules declared by every materialized `[[require]]`
    dependency (both local `path` and materialized `.lake/packages/<name>`), so root pure core
    modules importing a dependency's shell library trigger `pureImportsShell` (`INV-ARCH-01`). -/
private def collectDepShellModules (root : System.FilePath) (rootTbl : Lake.Toml.Table)
    (rootPkgsDir : System.FilePath) (remedy : NonEmptyText) :
    ShellM (List NonEmptyText × List NonEmptyText) := do
  let visitedRef ← IO.mkRef ({} : Std.HashSet String)
  let rootsRef ← IO.mkRef ([] : List String)
  let modsRef ← IO.mkRef ([] : List String)
  let rec walkDep (rem : Nat) (isRoot : Bool) (pkgDir : System.FilePath)
      (preloadedTbl? : Option Lake.Toml.Table) (preloadedPkgsDir? : Option System.FilePath) :
      ShellM Unit := do
    match rem with
    | 0 => return ()
    | rem' + 1 =>
      let canonKey : String ← match ← (IO.FS.realPath pkgDir).toBaseIO with
        | .ok rp => pure rp.toString
        | .error _ => pure pkgDir.toString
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
          match ← probePathShell "build-graph: " remedy depTomlPath with
          | .regularFile =>
            let txt ← tryShellIO "build-graph: " remedy (IO.FS.readFile depTomlPath)
            let ictx := Lean.Parser.mkInputContext txt depTomlPath.toString
            match ← (Lake.Toml.loadToml ictx).toIO' with
            | .ok parsed =>
              let pdStr :=
                match (parsed.tryDecodeD `packagesDir ".lake/packages").run #[] with
                | .ok s _ =>
                  let tr := s.trimAscii.toString
                  if tr.isEmpty then ".lake/packages" else tr
                | .error e _ => nomatch e
              pure (some parsed, resolveDepPath pkgDir pdStr)
            | .error _ => pure (none, pkgDir / ".lake" / "packages")
          | _ => pure (none, pkgDir / ".lake" / "packages")
      if !isRoot then
        if let some t := tbl? then
          let depShellNames := decodeDepShellLibNames t
          if !depShellNames.isEmpty then
            let depPkgName :=
              match (t.tryDecodeD `name "").run #[] with
              | .ok s _ => s.trimAscii.toString
              | .error e _ => nomatch e
            let depPkgSrcDir :=
              match (@Lake.PackageConfig.decodeToml depPkgName.toName depPkgName.toName t).run #[] with
              | .ok cfg _ => normalizeRelDir cfg.srcDir
              | .error e _ => nomatch e
            if let some (.array _ items) := t.find? `lean_lib then
              for item in items do
                if let .table _ ltbl := item then
                  let lNameStr :=
                    match (ltbl.tryDecodeD `name "").run #[] with
                    | .ok s _ => s.trimAscii.toString
                    | .error e _ => nomatch e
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
      let (manifestEntries, manifestPkgsDir?) ← collectManifestDepEntries pkgDir remedy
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
      for me in manifestEntries do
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
  let rawRoots := (← rootsRef.get).reverse.eraseDups
  let rawMods := (← modsRef.get).reverse.eraseDups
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
    ShellM (List NonEmptyText) := do
  match tbl.find? `extern_lib with
  | none => return []
  | some (.array _ items) =>
    let mut names : List String := []
    for item in items do
      match item with
      | .table _ etbl =>
        let nm :=
          match (etbl.tryDecodeD `name "").run #[] with
          | .ok s _ => s.trimAscii.toString
          | .error e _ => nomatch e
        if nm.isEmpty then
          throw (mkRefusal "build-graph: " "[[extern_lib]] missing required `name` field in lakefile.toml" remedy)
        names := nm :: names
      | _ =>
        throw (mkRefusal "build-graph: " "[[extern_lib]] entry in lakefile.toml must be a table" remedy)
    liftPure "build-graph: " remedy (parseNonEmptyList names.reverse.toArray)
  | some _ =>
    throw (mkRefusal "build-graph: " "extern_lib in lakefile.toml must be an array of tables" remedy)

private def discoverBuildGraph (repo : TargetRepo) : ShellM (Option DiscoveredBuildGraph) := do
  let root := System.FilePath.mk repo.path.raw
  let lakefilePath := root / "lakefile.toml"
  let lakefileLeanPath := root / "lakefile.lean"
  let allLeanRel ← listRepoLeanFiles
  let lakeRemedy := NonEmptyText.ofLiteral "ensure lakefile.toml is valid TOML 1.0 declaring Lean targets and strict options"

  match ← probePathShell "build-graph: " lakeRemedy lakefileLeanPath with
  | .absent => pure ()
  | .regularFile | .directory | .symlink | .other =>
    throw (mkRefusal "build-graph: "
      s!"lakefile.lean is forbidden (Lake prioritizes lakefile.lean over lakefile.toml) in {repo.path.raw}"
      (NonEmptyText.ofLiteral "delete lakefile.lean and declare the build graph solely in lakefile.toml"))

  match ← probePathShell "build-graph: " lakeRemedy lakefilePath with
  | .absent =>
    if !allLeanRel.isEmpty then
      throw (mkRefusal "build-graph: "
        s!"Lean source files present without lakefile.toml in {repo.path.raw} (fail-closed)"
        (NonEmptyText.ofLiteral "add a strict lakefile.toml declaring your Lean targets and options"))
    return none
  | .directory | .symlink | .other =>
    throw (mkRefusal "build-graph: "
      s!"lakefile.toml is not a regular file in {repo.path.raw}"
      lakeRemedy)
  | .regularFile =>
    let lakeToml ← tryShellIO "build-graph: " lakeRemedy (IO.FS.readFile lakefilePath)
    let ictx := Lean.Parser.mkInputContext lakeToml lakefilePath.toString
    let tbl ← match ← (Lake.Toml.loadToml ictx).toIO' with
      | .ok t => pure t
      | .error msgLog =>
        let msgs ← msgLog.toList.mapM (fun m => m.toString)
        throw (mkRefusal "build-graph: "
          s!"malformed TOML in lakefile.toml: {String.intercalate "; " msgs}"
          lakeRemedy)

    let pkgNameStr :=
      match (tbl.tryDecodeD `name "").run #[] with
      | .ok s _ => s.trimAscii.toString
      | .error e _ => nomatch e
    let pkgNameLean := pkgNameStr.toName
    let (pkgCfg, pkgErrs) :=
      match (@Lake.PackageConfig.decodeToml pkgNameLean pkgNameLean tbl).run #[] with
      | .ok cfg errs => (cfg, errs)
      | .error e _ => nomatch e
    if !pkgErrs.isEmpty then
      throw (mkRefusal "build-graph: " (formatTomlDecodeErrors "package" pkgErrs) lakeRemedy)

    -- Refuse `lakefile.lean` in every `[[require]]` / `lake-manifest.json` / `packagesDir`
    -- dependency (and local/bare git dependencies) BEFORE any `lake` subprocess can be invoked.
    let resolvedPkgsDir := resolveDepPath root pkgCfg.packagesDir.toString
    checkNoLakefileLeanInDeps root tbl resolvedPkgsDir lakeRemedy
    let (depShellRoots, depShellModules) ← collectDepShellModules root tbl resolvedPkgsDir lakeRemedy
    let externLibs ← decodeExternLibs tbl lakeRemedy

    let packageName : PackageName ←
      if pkgNameStr.isEmpty then pure .unnamed
      else pure (.named (← liftPure "build-graph: " lakeRemedy (NonEmptyText.parse pkgNameStr)))
    let testDriver : PackageName ←
      if pkgCfg.testDriver.trimAscii.toString.isEmpty then pure .unnamed
      else pure (.named (← liftPure "build-graph: " lakeRemedy (NonEmptyText.parse pkgCfg.testDriver.trimAscii.toString)))
    let defaultTargetsRaw :=
      match (tbl.tryDecodeD `defaultTargets (#[] : Array String)).run #[] with
      | .ok xs _ => xs
      | .error e _ => nomatch e
    let defaultTargets ← liftPure "build-graph: " lakeRemedy (parseNonEmptyList defaultTargetsRaw)
    let (inspectionLib, shellLib) ← decodeExophialSection tbl lakeRemedy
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
    let pkgSrcDirNorm ← validateContainedRelDir "package srcDir" pkgCfg.srcDir lakeRemedy
    ensureNoSymlinkPrefix "package srcDir" root pkgSrcDirNorm lakeRemedy
    let buildDirNorm ← validateContainedRelDir "package buildDir" pkgCfg.buildDir lakeRemedy
    ensureNoSymlinkPrefix "package buildDir" root buildDirNorm lakeRemedy
    let resolvedBuildDir := if buildDirNorm.isEmpty then root else root / buildDirNorm

    let mut allSrcDirs : List String := [pkgSrcDirNorm]
    let mut modToRel : Std.HashMap String String := {}
    let mut claimedRel : Std.HashSet String := {}
    let mut libs : List LibTargetSnapshot := []
    let mut checkedMods : List NonEmptyText := []
    let mut buildTargets : List String := []

    match tbl.find? `lean_lib with
    | none => pure ()
    | some (.array _ items) =>
      for item in items do
        match item with
        | .table _ ltbl =>
          let lNameStr :=
            match (ltbl.tryDecodeD `name "").run #[] with
            | .ok s _ => s.trimAscii.toString
            | .error e _ => nomatch e
          if lNameStr.isEmpty then
            throw (mkRefusal "build-graph: " "[[lean_lib]] missing required `name` field in lakefile.toml" lakeRemedy)
          let lNameLean := lNameStr.toName
          let (libCfg, libErrs) :=
            match (@Lake.LeanLibConfig.decodeToml lNameLean ltbl).run #[] with
            | .ok cfg errs => (cfg, errs)
            | .error e _ => nomatch e
          if !libErrs.isEmpty then
            throw (mkRefusal "build-graph: " (formatTomlDecodeErrors s!"[[lean_lib]] {lNameStr}" libErrs) lakeRemedy)
          let libSrcNorm ← validateContainedRelDir s!"[[lean_lib]] {lNameStr} srcDir" libCfg.srcDir lakeRemedy
          let effSrcNorm := joinNormRelDir pkgSrcDirNorm libSrcNorm
          ensureNoSymlinkPrefix s!"[[lean_lib]] {lNameStr} srcDir" root effSrcNorm lakeRemedy
          allSrcDirs := effSrcNorm :: allSrcDirs
          let effSrcDir := if effSrcNorm.isEmpty then root else root / effSrcNorm
          let globModsRef ← IO.mkRef (#[] : Array String)
          for g in libCfg.globs do
            tryShellIO "build-graph: " lakeRemedy do
              g.forEachModuleIn effSrcDir fun m => globModsRef.modify (·.push m.toString)
          let globMods := (← globModsRef.get).toList
          let rootStrs := libCfg.roots.toList.map (·.toString)
          let matchedRelPaths := allLeanRel.filter fun rel =>
            rootStrs.any fun r => rel == moduleRelPathIn effSrcNorm r || rel.startsWith (moduleDirPrefixIn effSrcNorm r)
          let mut libModNames : List String := []
          let mut seenLib : Std.HashSet String := {}
          for rel in matchedRelPaths do
            claimedRel := claimedRel.insert rel
            let mn := relPathToModuleName effSrcNorm rel
            if !mn.isEmpty && !seenLib.contains mn then
              seenLib := seenLib.insert mn
              libModNames := mn :: libModNames
              modToRel := modToRel.insert mn rel
          for gm in globMods do
            let rel := moduleRelPathIn effSrcNorm gm
            claimedRel := claimedRel.insert rel
            if !gm.isEmpty && !seenLib.contains gm then
              seenLib := seenLib.insert gm
              libModNames := gm :: libModNames
              modToRel := modToRel.insert gm rel
          if libModNames.isEmpty then
            throw (mkRefusal "build-graph: "
              s!"declared [[lean_lib]] target '{lNameStr}' (roots={rootStrs}, srcDir='{effSrcNorm}') has zero .lean source files"
              (NonEmptyText.ofLiteral "add .lean modules for declared [[lean_lib]] targets or remove unused entries from lakefile.toml"))
          let libNameNE ← liftPure "build-graph: " lakeRemedy (NonEmptyText.parse lNameStr)
          let libRootsNE ← liftPure "build-graph: " lakeRemedy (parseNonEmptyList rootStrs.toArray)
          let libModsNE ← liftPure "build-graph: " lakeRemedy (parseNonEmptyList libModNames.reverse.toArray)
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
          checkedMods := checkedMods ++ libModsNE
          buildTargets := lNameStr :: (libModNames ++ buildTargets)
        | _ =>
          throw (mkRefusal "build-graph: " "[[lean_lib]] entry in lakefile.toml must be a table" lakeRemedy)
    | some _ =>
      throw (mkRefusal "build-graph: " "lean_lib in lakefile.toml must be an array of tables" lakeRemedy)

    let mut exes : List ExeTargetSnapshot := []
    match tbl.find? `lean_exe with
    | none => pure ()
    | some (.array _ items) =>
      for item in items do
        match item with
        | .table _ etbl =>
          let eNameStr :=
            match (etbl.tryDecodeD `name "").run #[] with
            | .ok s _ => s.trimAscii.toString
            | .error e _ => nomatch e
          if eNameStr.isEmpty then
            throw (mkRefusal "build-graph: " "[[lean_exe]] missing required `name` field in lakefile.toml" lakeRemedy)
          let eNameLean := eNameStr.toName
          let (exeCfg, exeErrs) :=
            match (@Lake.LeanExeConfig.decodeToml eNameLean etbl).run #[] with
            | .ok cfg errs => (cfg, errs)
            | .error e _ => nomatch e
          if !exeErrs.isEmpty then
            throw (mkRefusal "build-graph: " (formatTomlDecodeErrors s!"[[lean_exe]] {eNameStr}" exeErrs) lakeRemedy)
          let exeSrcNorm ← validateContainedRelDir s!"[[lean_exe]] {eNameStr} srcDir" exeCfg.srcDir lakeRemedy
          let effSrcNorm := joinNormRelDir pkgSrcDirNorm exeSrcNorm
          ensureNoSymlinkPrefix s!"[[lean_exe]] {eNameStr} srcDir" root effSrcNorm lakeRemedy
          allSrcDirs := effSrcNorm :: allSrcDirs
          let rootModStr := exeCfg.root.toString
          let isTestDriver := match testDriver with | .named td => td.raw == eNameStr | .unnamed => false
          let matchedRelPaths := allLeanRel.filter fun rel =>
            rel == moduleRelPathIn effSrcNorm rootModStr || rel.startsWith (moduleDirPrefixIn effSrcNorm rootModStr)
          if isTestDriver && (rootModStr == "Tests" || rootModStr.startsWith "Tests.") then
            for rel in allLeanRel do
              if rel == moduleRelPathIn effSrcNorm "Tests" || rel.startsWith (moduleDirPrefixIn effSrcNorm "Tests") then
                claimedRel := claimedRel.insert rel
          let mut exeModNames : List String := []
          let mut seenExe : Std.HashSet String := {}
          for rel in matchedRelPaths do
            claimedRel := claimedRel.insert rel
            let mn := relPathToModuleName effSrcNorm rel
            if !mn.isEmpty && !seenExe.contains mn then
              seenExe := seenExe.insert mn
              exeModNames := mn :: exeModNames
              modToRel := modToRel.insert mn rel
          if !isTestDriver && exeModNames.isEmpty then
            throw (mkRefusal "build-graph: "
              s!"declared production [[lean_exe]] '{eNameStr}' (root={rootModStr}, srcDir='{effSrcNorm}') has zero .lean source files"
              (NonEmptyText.ofLiteral "add the root .lean module for each production [[lean_exe]] in lakefile.toml"))
          let exeNameNE ← liftPure "build-graph: " lakeRemedy (NonEmptyText.parse eNameStr)
          let exeRootNE ← liftPure "build-graph: " lakeRemedy (NonEmptyText.parse rootModStr)
          let exeModsNE ← liftPure "build-graph: " lakeRemedy (parseNonEmptyList exeModNames.reverse.toArray)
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
            buildTargets := eNameStr :: (exeModNames ++ buildTargets)
        | _ =>
          throw (mkRefusal "build-graph: " "[[lean_exe]] entry in lakefile.toml must be a table" lakeRemedy)
    | some _ =>
      throw (mkRefusal "build-graph: " "lean_exe in lakefile.toml must be an array of tables" lakeRemedy)

    let dedupStr (xs : List String) : List String :=
      (xs.foldl (init := (({} : Std.HashSet String), ([] : List String))) fun (seen, acc) x =>
        if seen.contains x then (seen, acc) else (seen.insert x, x :: acc)).2.reverse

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
    }
    return some {
      snapshot       := snap
      pkgSrcDirNorm  := pkgSrcDirNorm
      allSrcDirsNorm := dedupStr allSrcDirs.reverse
      modToRelPath   := modToRel
      checkedModules := dedupNonEmpty checkedMods
      buildTargets   := dedupStr buildTargets.reverse
      buildDir       := resolvedBuildDir
    }

/-- Check whether `p` resolves to a regular file (following symlinks inside the Lean sysroot, e.g.,
    Nix store links), failing closed on non-ENOENT stat errors. -/
private def isSysrootOleanPresent (p : System.FilePath) (remedy : NonEmptyText) : ShellM Bool := do
  match ← p.metadata.toBaseIO with
  | .error (.noFileOrDirectory ..) | .error (.inappropriateType ..) => return false
  | .error e => throw (mkRefusal "lean-env: " s!"cannot stat sysroot .olean {p}: {e}" remedy)
  | .ok md => return md.type == .file

/-- Compute the exact set of trusted stdlib modules from resolved `.olean` provenance:
    a module in `env.header.moduleNames` is trusted sysroot **iff** its `.olean` exists inside
    canonical `sysroot / "lib" / "lean"` AND has NO shadowing entry in any workspace or dependency
    `oleanDir`. Eliminates all `Std.Data.*` / `Batteries.*` prefix-guessing heuristics. -/
private def computeSysrootModules (env : Lean.Environment) (canonSysrootLib : System.FilePath)
    (nonSysrootOleanDirs : List System.FilePath) (remedy : NonEmptyText) :
    ShellM (Std.HashSet Lean.Name) := do
  let mut sysMods : Std.HashSet Lean.Name := {}
  for mn in env.header.moduleNames do
    let sysPath := moduleToOleanPath canonSysrootLib mn.toString
    if ← isSysrootOleanPresent sysPath remedy then
      let mut shadowed := false
      for dir in nonSysrootOleanDirs do
        let cand := moduleToOleanPath dir mn.toString
        match ← probePathShell "lean-env: " remedy cand with
        | .absent => pure ()
        | .regularFile | .directory | .symlink | .other =>
          shadowed := true
          break
      if !shadowed then
        sysMods := sysMods.insert mn
  return sysMods

/-- Verify `lean-toolchain` exists as a regular file, is non-empty, and matches the running Lean
    toolchain version (`Lean.versionString`). -/
private def verifyLeanToolchain (root : System.FilePath) (repoPathStr : String)
    (remedy : NonEmptyText) : ShellM Unit := do
  let toolchainPath := root / "lean-toolchain"
  match ← probePathShell "build-graph: " remedy toolchainPath with
  | .regularFile =>
    let raw ← tryShellIO "build-graph: " remedy (IO.FS.readFile toolchainPath)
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

/-- Locate the `.lean` source file for a production module across the target repo's discovered
    map, declared `srcDir`s, and Lake's scrubbed `LEAN_SRC_PATH` (for `[[require]]` deps). -/
private def resolveModuleSourcePath (root : System.FilePath) (disc : DiscoveredBuildGraph)
    (lakeSrcPath : System.SearchPath) (modName : String) (remedy : NonEmptyText) :
    ShellM (System.FilePath × String) := do
  match disc.modToRelPath.get? modName with
  | some r => return (root / System.FilePath.mk r, r)
  | none =>
    for sd in disc.allSrcDirsNorm do
      let cand := moduleRelPathIn sd modName
      match ← probePathShell "lean-parse: " remedy (root / System.FilePath.mk cand) with
      | .regularFile => return (root / System.FilePath.mk cand, cand)
      | _ => pure ()
    let relMod := moduleRelPathIn "" modName
    for srcRoot in lakeSrcPath do
      let full := srcRoot / System.FilePath.mk relMod
      match ← probePathShell "lean-parse: " remedy full with
      | .regularFile => return (full, full.toString)
      | _ => pure ()
    throw (mkRefusal "lean-parse: "
      s!"cannot locate .lean source file for non-sysroot module '{modName}' under repository or LEAN_SRC_PATH"
      remedy)

/-- Run full build-graph verification, content-hash `.olean` freshness, `.setup.json` option checks,
    sysroot `.olean` provenance resolution, kernel replay of every non-sysroot module, and pure
    `AspergillusV2.TypeDoctrine` + `AspergillusV2.ProofQuality` inspection against the target repository. -/
def runDoctrineCheck : ShellM CheckOutcome := do
  let repo ← read
  let root := System.FilePath.mk repo.path.raw
  let lakeRemedy := NonEmptyText.ofLiteral "ensure lakefile.toml and lean-toolchain are valid and up-to-date"
  let oleanRemedy := NonEmptyText.ofLiteral "run `lake build` to compile up-to-date .olean artifacts with strict options"
  let envRemedy := NonEmptyText.ofLiteral "run `lake build` and ensure Lean toolchain matches lean-toolchain"
  match ← discoverBuildGraph repo with
  | none =>
    return .clean {
      packageName     := .unnamed
      concepts        := []
      checkedDecls    := 0
      checkedTheorems := 0
    }
  | some disc =>
    let snapViols := checkBuildGraphSnapshot disc.snapshot
    if !snapViols.isEmpty then
      return .violations snapViols
    if disc.checkedModules.isEmpty then
      return .clean {
        packageName     := disc.snapshot.packageName
        concepts        := []
        checkedDecls    := 0
        checkedTheorems := 0
      }

    verifyLeanToolchain root repo.path.raw lakeRemedy

    let irDir := disc.buildDir / "ir"
    let oleanDir := disc.buildDir / "lib" / "lean"
    let _ ← verifyModulesFreshWithIsolatedCache root [oleanDir] disc.checkedModules
      disc.buildTargets.toArray oleanRemedy

    let optMismatches := (← disc.checkedModules.mapM fun m =>
      verifySetupJsonOptions irDir oleanDir m.raw).filterMap id
    if !optMismatches.isEmpty then
      throw (mkRefusal "olean: "
        s!".olean build-option mismatch detected: {String.intercalate "; " optMismatches}"
        oleanRemedy)

    let sysroot ← liftIOExcept "lean-env: " envRemedy (findLeanSysroot (some root))
    let lakeSearchPath ← liftIOExcept "lean-env: " envRemedy (findLeanSearchPath (some root))
    let lakeSrcPath ← liftIOExcept "lean-env: " envRemedy (findLeanSrcPath (some root))
    let sysrootLib := sysroot / "lib" / "lean"
    let canonSysrootLib ← tryShellIO "lean-env: " envRemedy (IO.FS.realPath sysrootLib)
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
    let allLocalMods := dedupNonEmpty (disc.checkedModules ++ bg.pureModules ++ bg.shellAndExeModules)
    let alreadyChecked : Std.HashSet String := disc.checkedModules.foldl (fun s m => s.insert m.raw) {}
    let extraTransitive := allLocalMods.filter fun m => !alreadyChecked.contains m.raw
    if !extraTransitive.isEmpty then
      let resolvedExtra ← verifyModulesFreshWithIsolatedCache root nonSysrootOleanDirs extraTransitive
        (extraTransitive.map (·.raw)).toArray oleanRemedy
      let extraMismatches := (← resolvedExtra.mapM fun (m, modOleanDir) =>
        verifySetupJsonOptions (irDirForOleanDir irDir oleanDir modOleanDir) modOleanDir m.raw).filterMap id
      if !extraMismatches.isEmpty then
        throw (mkRefusal "olean: "
          s!".olean build-option mismatch detected on transitive module(s): {String.intercalate "; " extraMismatches}"
          oleanRemedy)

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
    let shellProcViols := checkShellSubprocessConfinement env sysrootModules bg.shellAndExeModules bg.authorizedToolModules
      bg.pureModules bg.valuesModulePrefixes
    let prodSafetyViols := checkProdSafety env sysrootModules bg.shellAndExeModules bg.authorizedToolModules
    let (conceptsRaw, conceptViols) := extractAndCheckConceptDocstrings env bg.pureModules

    -- Inspect EVERY production module's `.lean` source file (pure, shell, and exe) uniformly.
    let allProdSourceMods := dedupNonEmpty (bg.pureModules ++ bg.shellAndExeModules)
    let prodSourceFacts ← allProdSourceMods.mapM fun (modNE : NonEmptyText) => do
      let (fullPath, labelPath) ← resolveModuleSourcePath root disc lakeSrcPath modNE.raw envRemedy
      let src ← tryShellIO "lean-parse: " envRemedy (IO.FS.readFile fullPath)
      let inputCtx := Lean.Parser.mkInputContext src labelPath
      let (_, initSt, _) ← tryShellIO "lean-parse: " envRemedy (Lean.Parser.parseHeader inputCtx)
      pure (checkProdSourceCommands env modNE inputCtx initSt)
    let evalViols := prodSourceFacts.flatten
    let proofQualityViols := AspergillusV2.ProofQuality.checkProofQuality env bg.pureModules

    let allViolations :=
      bg.violations ++ shellProcViols ++ prodSafetyViols ++ evalViols ++
      conceptViols ++ rep.violations ++ proofQualityViols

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

end AspergillusV2Shell.Doctrine
