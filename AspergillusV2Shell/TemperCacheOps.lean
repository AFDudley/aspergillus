import Lean
import Lean.Data.Json
import AspergillusV2.Types.Values
import AspergillusV2.Types.Domain
import AspergillusV2.Types.Values.Count
import AspergillusV2.Types.Values.Digest
import AspergillusV2.Certificate
import AspergillusV2.Machine.Slice0
import AspergillusV2.Temper.CacheKey
import AspergillusV2Shell.ExternalTool

/-!
  Thin shell cache adapter for content-addressed `ShrinkProof` & module fixpoint stamps
  (`AspergillusV2Shell.TemperCacheOps`).

  - All pure SHA-256 hashing, closed cache-input records, and injective length-prefixed framing
    live in `AspergillusV2.Temper.CacheKey` and `AspergillusV2.Types.Values.Digest`.
  - Stamps live strictly under `<buildDir>/aspergillus-temper-cache/` (auto-cleaned by
    `lake clean`, never touching git-tracked files).
  - Zero `IO.Process`, zero `System.FilePath.pathExists` (uses `ExternalTool.probePath`),
    zero `partial`, zero `unsafe`, zero `sorry`, zero `!`/`getD`/`panic*`.
-/

namespace AspergillusV2Shell.TemperCacheOps

open AspergillusV2.Types.Values
open AspergillusV2.Types.Domain
open AspergillusV2.Certificate
open AspergillusV2.Machine.Slice0
open AspergillusV2.Temper.CacheKey
open AspergillusV2Shell.ExternalTool

/-- Resolve the temper fixpoint cache directory strictly inside Lake's decoded `buildDir`. -/
def temperCacheDir (buildDir : System.FilePath) : System.FilePath :=
  buildDir / temperCacheSubdirName

/-- Hash the raw bytes of a regular file (or symlink to a regular file) via pure SHA-256. -/
def hashFileBytes (p : System.FilePath) : IO (Except String ContentDigest) := do
  match ← probePath p with
  | .error e => return .error e
  | .ok .absent => return .error s!"file does not exist: {p}"
  | .ok .directory => return .error s!"expected file, found directory: {p}"
  | .ok .other => return .error s!"expected regular file, found special file: {p}"
  | .ok .regularFile | .ok .symlink =>
    try
      let bytes ← IO.FS.readBinFile p
      return .ok (sha256 bytes)
    catch e =>
      return .error s!"failed reading file bytes from {p}: {e}"

/-- Compute a fast deterministic identity digest of the currently executing `aspergillus` binary
    (`IO.appPath`) from `(formatVersion, canonicalPath, byteSize, modified.sec, modified.nsec)`
    without reading or SHA-256-hashing a 200+ MB executable on every parent and worker process. -/
def computeSelfBinaryDigest : IO (Except String ContentDigest) := do
  try
    let appPath ← IO.appPath
    let canon ← IO.FS.realPath appPath
    let md ← canon.metadata
    let tuple :=
      s!"{selfBinaryDigestFormatVersion}\x00{canon}\x00{md.byteSize}\x00{md.modified.sec}\x00{md.modified.nsec}"
    return .ok (sha256 tuple.toUTF8)
  catch e =>
    return .error s!"failed resolving IO.appPath metadata for self binary digest: {e}"

/-- Hash the currently executing `aspergillus` binary at most once per process `IO.Ref`. -/
def computeSelfBinaryDigestCached (cacheRef : IO.Ref (Option ContentDigest)) :
    IO (Except String ContentDigest) := do
  if let some cached ← cacheRef.get then
    return .ok cached
  match ← computeSelfBinaryDigest with
  | .error e => return .error e
  | .ok d =>
    cacheRef.set (some d)
    return .ok d

/-- Hash `<repoRoot>/lean-toolchain` bytes via pure SHA-256. -/
def computeLeanToolchainDigest (repoRoot : System.FilePath) : IO (Except String ContentDigest) :=
  hashFileBytes (repoRoot / "lean-toolchain")

private def isSysrootOleanPath (modName : Lean.Name) (oleanPath : System.FilePath) : IO Bool := do
  if !isSysrootModuleName modName then
    return false
  let pStr := oleanPath.toString
  if (pStr.splitOn ".lake/build").length > 1 then
    return false
  if let some sr ← IO.getEnv "LEAN_SYSROOT" then
    if pStr.startsWith sr then
      return true
  return (pStr.splitOn "/lib/lean/").length > 1

/-- Hash one non-sysroot imported module's Lake `.trace` file (when present) or its `.olean`
    file bytes directly. Returns `none` for sysroot `.olean`s already pinned by
    `leanToolchainDigest`. -/
private def hashImportArtifact (modName : Lean.Name) (oleanPath : System.FilePath) :
    IO (Option (String × ContentDigest)) := do
  if ← isSysrootOleanPath modName oleanPath then
    return none
  let tracePath := oleanPath.withExtension "trace"
  let targetPath ←
    match ← probePath tracePath with
    | .ok .regularFile | .ok .symlink => pure tracePath
    | _ => pure oleanPath
  match ← hashFileBytes targetPath with
  | .ok dig => return some (targetPath.toString, dig)
  | .error _ => return none

/-- Hash each non-sysroot imported module's `.trace` (preferred) or `.olean` file resolved from
    `searchPath` (zero mutation of global `Lean.searchPathRef`), skipping sysroot `.olean`s
    (`Init`, `Std`, `Lean`, `Lake`) already pinned by `leanToolchainDigest`, and returning
    deterministically sorted `DepDigestEntry` records. -/
def computeImportsOleanDigests (searchPath : Lean.SearchPath) (imports : Array Lean.Import) :
    IO (List DepDigestEntry) := do
  let mut entries : List DepDigestEntry := []
  for imp in imports do
    if let .ok modNe := NonEmptyText.parse imp.module.toString then
      if let some oleanPath ← searchPath.findModuleWithExt "olean" imp.module then
        if let some (_, dig) ← hashImportArtifact imp.module oleanPath then
          entries := { moduleName := modNe, oleanDigest := dig } :: entries
  return sortDepDigests entries

/-- Same as `computeImportsOleanDigests`, memoizing each hashed artifact's SHA-256 digest in
    `memoRef` for the duration of a single phase (never reuse across a `lake build`). -/
def computeImportsOleanDigestsMemo (memoRef : IO.Ref (Std.HashMap String ContentDigest))
    (searchPath : Lean.SearchPath) (imports : Array Lean.Import) :
    IO (List DepDigestEntry) := do
  let mut entries : List DepDigestEntry := []
  for imp in imports do
    if let .ok modNe := NonEmptyText.parse imp.module.toString then
      if let some oleanPath ← searchPath.findModuleWithExt "olean" imp.module then
        if ← isSysrootOleanPath imp.module oleanPath then
          continue
        let tracePath := oleanPath.withExtension "trace"
        let targetPath ←
          match ← probePath tracePath with
          | .ok .regularFile | .ok .symlink => pure tracePath
          | _ => pure oleanPath
        let key := targetPath.toString
        let memo ← memoRef.get
        match memo[key]? with
        | some dig =>
          entries := { moduleName := modNe, oleanDigest := dig } :: entries
        | none =>
          if let .ok dig ← hashFileBytes targetPath then
            memoRef.set (memo.insert key dig)
            entries := { moduleName := modNe, oleanDigest := dig } :: entries
  return sortDepDigests entries

private def isStampPresent (stampPath : System.FilePath) : IO Bool := do
  match ← probePath stampPath with
  | .ok .regularFile => return true
  | _ => return false

private def writeStampAtomic (cacheDir : System.FilePath) (fileName : String)
    (key : ContentDigest) : IO Unit := do
  IO.FS.createDirAll cacheDir
  let target := cacheDir / fileName
  let nonce ← IO.monoNanosNow
  let tmp := cacheDir / s!".{fileName}.tmp.{nonce}"
  IO.FS.writeFile tmp (key.raw ++ "\n")
  IO.FS.rename tmp target

/-- Check whether a module-level fixpoint clean stamp exists for `key`. -/
def isModuleFixpointCached (cacheDir : System.FilePath) (key : ContentDigest) : IO Bool :=
  isStampPresent (cacheDir / moduleStampFileName key)

/-- Atomically record that a module-level fixpoint check was clean for `key`. -/
def recordModuleFixpointClean (cacheDir : System.FilePath) (key : ContentDigest) : IO Unit :=
  writeStampAtomic cacheDir (moduleStampFileName key) key

/-- Check whether a declaration-level fixpoint clean stamp exists for `key`. -/
def isDeclFixpointCached (cacheDir : System.FilePath) (key : ContentDigest) : IO Bool :=
  isStampPresent (cacheDir / declStampFileName key)

/-- Atomically record that a declaration-level fixpoint check was clean for `key`. -/
def recordDeclFixpointClean (cacheDir : System.FilePath) (key : ContentDigest) : IO Unit :=
  writeStampAtomic cacheDir (declStampFileName key) key

private def maxRepoScanDepth : Nat := 64

private def isSkippedRepoDir (name : String) : Bool :=
  name == ".lake" || name == ".git" || name == ".scratch"

/-- Recursively collect and SHA-256-hash all regular `.lean` files under `dir`, skipping `.lake`,
    `.git`, `.scratch`, and symlinks (fail-closed on unreadable entries or depth overflow). -/
private def scanLeanFilesRec (rem : Nat) (dir : System.FilePath) (relPrefix : String)
    (acc : List (NonEmptyText × ContentDigest)) :
    IO (Except String (List (NonEmptyText × ContentDigest))) := do
  match rem with
  | 0 =>
    return .error s!"repo scan exceeded maximum directory depth ({maxRepoScanDepth}) at '{dir}'"
  | rem' + 1 =>
    let entries ←
      match ← dir.readDir.toBaseIO with
      | .ok es => pure es
      | .error e => return .error s!"failed reading directory '{dir}': {e}"
    let mut cur := acc
    for entry in entries do
      let name := entry.fileName
      let child := dir / name
      let relPath := if relPrefix.isEmpty then name else s!"{relPrefix}/{name}"
      match ← probePath child with
      | .error e => return .error e
      | .ok .absent => pure ()
      | .ok .symlink =>
        -- Intentionally skip symlinked dirs and files for bounded deterministic hashing.
        pure ()
      | .ok .directory =>
        if !isSkippedRepoDir name then
          match ← scanLeanFilesRec rem' child relPath cur with
          | .ok next => cur := next
          | .error e => return .error e
      | .ok .regularFile =>
        if name.endsWith ".lean" then
          match NonEmptyText.parse relPath with
          | .error e => return .error s!"invalid relative path '{relPath}': {e}"
          | .ok relNe =>
            match ← hashFileBytes child with
            | .ok dig => cur := (relNe, dig) :: cur
            | .error e => return .error e
      | .ok .other =>
        if name.endsWith ".lean" then
          return .error s!"expected regular file for '{child}', found special file"
    return .ok cur

private def hashOptionalRepoFile (p : System.FilePath) : IO (Except String ContentDigest) := do
  match ← probePath p with
  | .error e => return .error e
  | .ok .absent => return .ok (sha256 ByteArray.empty)
  | .ok .directory => return .error s!"expected optional file, found directory: {p}"
  | .ok .other => return .error s!"expected optional file, found special file: {p}"
  | .ok .regularFile | .ok .symlink => hashFileBytes p

private def hashOptionalGlossaryDigest (repoRoot : System.FilePath) :
    IO (Except String ContentDigest) := do
  let p1 := repoRoot / "glossary.md"
  match ← probePath p1 with
  | .error e => return .error e
  | .ok .regularFile | .ok .symlink => hashFileBytes p1
  | .ok .directory => return .error s!"expected file, found directory: {p1}"
  | .ok .other => return .error s!"expected regular file, found special file: {p1}"
  | .ok .absent => hashOptionalRepoFile (repoRoot / "docs" / "glossary.md")

private def hashRepoLakefileDigest (repoRoot : System.FilePath) :
    IO (Except String ContentDigest) := do
  let toml := repoRoot / "lakefile.toml"
  match ← probePath toml with
  | .error e => return .error e
  | .ok .regularFile | .ok .symlink => hashFileBytes toml
  | .ok .directory => return .error s!"expected file, found directory: {toml}"
  | .ok .other => return .error s!"expected regular file, found special file: {toml}"
  | .ok .absent => hashFileBytes (repoRoot / "lakefile.lean")

/-- Compute the content-addressed repo-level fixpoint cache key in pure Lean I/O (zero `lake`
    subprocesses). Fails closed if the binary identity, toolchain, lakefile, or any `.lean` source
    file cannot be read. -/
def computeRepoFixpointKey (repoRoot : System.FilePath) : IO (Except String ContentDigest) := do
  let binDig ←
    match ← computeSelfBinaryDigest with
    | .ok d => pure d
    | .error e => return .error e
  let tcDig ←
    match ← computeLeanToolchainDigest repoRoot with
    | .ok d => pure d
    | .error e => return .error e
  let lkDig ←
    match ← hashRepoLakefileDigest repoRoot with
    | .ok d => pure d
    | .error e => return .error e
  let invDig ←
    match ← hashOptionalRepoFile (repoRoot / "docs" / "invariants.md") with
    | .ok d => pure d
    | .error e => return .error e
  let glossDig ←
    match ← hashOptionalGlossaryDigest repoRoot with
    | .ok d => pure d
    | .error e => return .error e
  let files ←
    match ← scanLeanFilesRec maxRepoScanDepth repoRoot "" [] with
    | .ok fs => pure fs
    | .error e => return .error e
  return .ok (computeRepoCacheKey {
    aspergillusBinDigest := binDig
    leanToolchainDigest  := tcDig
    lakefileDigest       := lkDig
    invariantsDigest     := invDig
    glossaryDigest       := glossDig
    sourceFiles          := sortRepoSourceFiles files
  })

private def parseFiniteCountField (j : Lean.Json) (field : String) : Option FiniteCount :=
  match j.getObjVal? field with
  | .error _ => none
  | .ok v =>
    match v.getNat? with
    | .error _ => none
    | .ok n =>
      match FiniteCount.parse n with
      | .ok c => some c
      | .error _ => none

private def parseDiagnosticsField (j : Lean.Json) : Option (List NonEmptyText) :=
  match j.getObjVal? "diagnostics" with
  | .error _ => none
  | .ok (.arr arr) =>
    arr.toList.mapM fun item =>
      match item.getStr? with
      | .error _ => none
      | .ok s =>
        match NonEmptyText.parse s with
        | .ok ne => some ne
        | .error _ => none
  | .ok _ => none

private def decodeCachedCleanSummary (repoKey : ContentDigest) (j : Lean.Json) :
    Option TemperSummary := do
  let okBool ← (j.getObjVal? "ok" >>= Lean.Json.getBool?).toOption
  if !okBool then none
  let cmd ← (j.getObjVal? "command" >>= Lean.Json.getStr?).toOption
  if cmd != "temper" then none
  let keyStr ← (j.getObjVal? "repoKey" >>= Lean.Json.getStr?).toOption
  if keyStr != repoKey.raw then none
  let verdictStr ← (j.getObjVal? "certVerdict" >>= Lean.Json.getStr?).toOption
  if verdictStr != CertVerdict.code .unchangedExact then none
  let pkgRaw ← (j.getObjVal? "packageName" >>= Lean.Json.getStr?).toOption
  let pkg : PackageName :=
    if pkgRaw.isEmpty then .unnamed
    else
      match NonEmptyText.parse pkgRaw with
      | .ok ne => .named ne
      | .error _ => .unnamed
  let dedupeDefClones         ← parseFiniteCountField j "dedupeDefClones"
  let dedupeTheoremClones     ← parseFiniteCountField j "dedupeTheoremClones"
  let stitchAbstractions      ← parseFiniteCountField j "stitchAbstractions"
  let cstCloneGroups          ← parseFiniteCountField j "cstCloneGroups"
  let proofBloatHotspots      ← parseFiniteCountField j "proofBloatHotspots"
  let proofBloatHotspotsTotal ← parseFiniteCountField j "proofBloatHotspotsTotal"
  let contractionCandidates   ← parseFiniteCountField j "contractionCandidates"
  let protectedRoots          ← parseFiniteCountField j "protectedRoots"
  let diagnostics             ← parseDiagnosticsField j
  some {
    packageName             := pkg
    dedupeDefClones         := dedupeDefClones
    dedupeTheoremClones     := dedupeTheoremClones
    stitchAbstractions      := stitchAbstractions
    cstCloneGroups          := cstCloneGroups
    proofBloatHotspots      := proofBloatHotspots
    proofBloatHotspotsTotal := proofBloatHotspotsTotal
    contractionCandidates   := contractionCandidates
    protectedRoots          := protectedRoots
    certVerdict             := .unchangedExact
    diagnostics             := diagnostics
  }

/-- Read a cached clean repo-level `TemperSummary` for `repoKey` from
    `<buildDir>/aspergillus-temper-cache/repo-<hex>.json`. Fails closed (`none`) on miss,
    corruption, key mismatch, non-clean verdict, or schema mismatch. -/
def readRepoFixpointSummary (buildDir : System.FilePath) (repoKey : ContentDigest) :
    IO (Option TemperSummary) := do
  let p := temperCacheDir buildDir / repoStampFileName repoKey
  match ← probePath p with
  | .ok .regularFile =>
    match ← (IO.FS.readFile p).toBaseIO with
    | .error _ => return none
    | .ok txt =>
      match Lean.Json.parse txt with
      | .error _ => return none
      | .ok j => return decodeCachedCleanSummary repoKey j
  | _ => return none

/-- Atomically persist a clean repo-level `TemperSummary` JSON entry under
    `<buildDir>/aspergillus-temper-cache/repo-<hex>.json`. Only `.unchangedExact` runs are
    ever written; any other verdict is ignored. -/
def writeRepoFixpointSummary (buildDir : System.FilePath) (repoKey : ContentDigest)
    (summary : TemperSummary) : IO Unit := do
  match summary.certVerdict with
  | .unchangedExact =>
    let cacheDir := temperCacheDir buildDir
    IO.FS.createDirAll cacheDir
    let fileName := repoStampFileName repoKey
    let target := cacheDir / fileName
    let nonce ← IO.monoNanosNow
    let tmp := cacheDir / s!".{fileName}.tmp.{nonce}"
    let payload := Lean.Json.mkObj [
      ("ok", Lean.Json.bool true),
      ("repoKey", Lean.Json.str repoKey.raw),
      ("command", Lean.Json.str "temper"),
      ("packageName", Lean.Json.str summary.packageName.rawOrEmpty),
      ("dedupeDefClones", Lean.Json.num summary.dedupeDefClones.val),
      ("dedupeTheoremClones", Lean.Json.num summary.dedupeTheoremClones.val),
      ("stitchAbstractions", Lean.Json.num summary.stitchAbstractions.val),
      ("cstCloneGroups", Lean.Json.num summary.cstCloneGroups.val),
      ("proofBloatHotspots", Lean.Json.num summary.proofBloatHotspots.val),
      ("proofBloatHotspotsTotal", Lean.Json.num summary.proofBloatHotspotsTotal.val),
      ("contractionCandidates", Lean.Json.num summary.contractionCandidates.val),
      ("protectedRoots", Lean.Json.num summary.protectedRoots.val),
      ("certVerdict", Lean.Json.str (CertVerdict.code .unchangedExact)),
      ("diagnostics", Lean.Json.arr (summary.diagnostics.map (fun d => Lean.Json.str d.raw)).toArray)
    ]
    IO.FS.writeFile tmp (payload.compress ++ "\n")
    IO.FS.rename tmp target
  | .entailedByBridge _ | .refused _ =>
    pure ()

end AspergillusV2Shell.TemperCacheOps
