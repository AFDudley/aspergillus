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

/-- Hash the currently executing `aspergillus` binary (`IO.appPath`). -/
def computeSelfBinaryDigest : IO (Except String ContentDigest) := do
  try
    let appPath ← IO.appPath
    let canon ← IO.FS.realPath appPath
    hashFileBytes canon
  catch e =>
    return .error s!"failed resolving IO.appPath for self binary digest: {e}"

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

/-- Hash each imported module's `.olean` file resolved from `searchPath` (zero mutation of global
    `Lean.searchPathRef`), returning deterministically sorted `DepDigestEntry` records. -/
def computeImportsOleanDigests (searchPath : Lean.SearchPath) (imports : Array Lean.Import) :
    IO (List DepDigestEntry) := do
  let mut entries : List DepDigestEntry := []
  for imp in imports do
    if let .ok modNe := NonEmptyText.parse imp.module.toString then
      if let some oleanPath ← searchPath.findModuleWithExt "olean" imp.module then
        if let .ok dig ← hashFileBytes oleanPath then
          entries := { moduleName := modNe, oleanDigest := dig } :: entries
  return sortDepDigests entries

/-- Same as `computeImportsOleanDigests`, memoizing each `.olean` file's SHA-256 digest in
    `memoRef` for the duration of a single phase (never reuse across a `lake build`). -/
def computeImportsOleanDigestsMemo (memoRef : IO.Ref (Std.HashMap String ContentDigest))
    (searchPath : Lean.SearchPath) (imports : Array Lean.Import) :
    IO (List DepDigestEntry) := do
  let mut entries : List DepDigestEntry := []
  for imp in imports do
    if let .ok modNe := NonEmptyText.parse imp.module.toString then
      if let some oleanPath ← searchPath.findModuleWithExt "olean" imp.module then
        let key := oleanPath.toString
        let memo ← memoRef.get
        match memo[key]? with
        | some dig =>
          entries := { moduleName := modNe, oleanDigest := dig } :: entries
        | none =>
          if let .ok dig ← hashFileBytes oleanPath then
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
