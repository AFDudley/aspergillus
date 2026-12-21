import Lean
import AspergillusV2.Types.Values
import AspergillusV2.Types.Values.Digest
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

end AspergillusV2Shell.TemperCacheOps
