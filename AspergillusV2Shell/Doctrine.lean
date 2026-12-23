import AspergillusV2Shell.DoctrineOps
import AspergillusV2Shell.ExternalTool
import AspergillusV2Shell.Store

/-!
  Default `AspergillusV2Shell.ExternalTool`-backed wiring for `AspergillusV2Shell.DoctrineOps`.
  - All build-graph, freshness, sysroot, replay, and doctrine logic lives in the single
    authoritative `AspergillusV2Shell.DoctrineOps` module (which does not import
    `AspergillusV2Shell.ExternalTool`, so downstream consumers can supply their own
    authorized `ExternalTool` without triggering `INV-ARCH-10` subprocess confinement violations).
  - This module binds `defaultDoctrineOps` to `AspergillusV2Shell.ExternalTool` and
    `AspergillusV2Shell.Store` and exposes `runDoctrineCheck` for `AspergillusV2Shell.Trampoline`.
-/

namespace AspergillusV2Shell.Doctrine

open AspergillusV2.Types.Values
open AspergillusV2.Types.Domain
open AspergillusV2.WorkspaceLayout
open AspergillusV2Shell.ExternalTool
open AspergillusV2Shell.Store

private def toToolOutput : ProbedToolOutput → ToolOutput
  | .exitedZero stdout stderr            => .exitedZero stdout stderr
  | .exitedNonZero code stdout stderr    => .exitedNonZero code stdout stderr

private def resolveAspergillusXdgStateSubdir (sub : String) : IO (Except String System.FilePath) := do
  if let some s ← IO.getEnv "XDG_STATE_HOME" then
    let t := s.trimAscii.toString
    if !t.isEmpty then
      if !t.startsWith "/" then
        return .error s!"XDG_STATE_HOME must be an absolute path: {t}"
      return .ok (System.FilePath.mk t / "aspergillus" / sub)
  match ← IO.getEnv "HOME" with
  | none => return .error "HOME environment variable is unset"
  | some h =>
    let t := h.trimAscii.toString
    if t.isEmpty then return .error "HOME environment variable is empty"
    if !t.startsWith "/" then return .error s!"HOME must be an absolute path: {t}"
    return .ok (System.FilePath.mk t / ".local" / "state" / "aspergillus" / sub)

private def listRepoLeanFilesAt (repoRoot : System.FilePath) : IO (Except String (List String)) := do
  match NonEmptyText.parse repoRoot.toString with
  | .error e => return .error e
  | .ok pathNE =>
    match ← (listRepoLeanFiles.run { path := pathNE }).run with
    | .ok files => return .ok files
    | .error r  => return .error r.reason.raw

/-- Default `DoctrineOps` backed by `AspergillusV2Shell.ExternalTool` and `AspergillusV2Shell.Store`. -/
def defaultDoctrineOps : DoctrineOps where
  runGit args cwd := do
    return (← runTool .git args .probeExitStatus cwd).map toToolOutput
  runLake args cwd extraEnv := do
    return (← runTool .lake args .probeExitStatus cwd extraEnv).map toToolOutput
  resolveLakeBin := resolveToolPath .lake
  resolveXdgStateSubdir := resolveAspergillusXdgStateSubdir
  listRepoLeanFiles := listRepoLeanFilesAt

/-- Discover `lakefile.toml` using `defaultDoctrineOps`. -/
def discoverBuildGraph (repoRoot : System.FilePath) (pkgScope : PackageScope := .repoRoot) :
    ExceptT Refusal IO (Option DiscoveredBuildGraph) :=
  discoverBuildGraphWith defaultDoctrineOps repoRoot pkgScope

/-- Check build-graph invariants and `.olean` freshness using `defaultDoctrineOps`. -/
def checkBuildGraph (repoRoot : System.FilePath) (pkgScope : PackageScope := .repoRoot) :
    ExceptT Refusal IO BuildGraphCheckOutcome :=
  checkBuildGraphWith defaultDoctrineOps repoRoot pkgScope

/-- Load the repository's compiled `Lean.Environment` and verified metadata once using
    `defaultDoctrineOps`. -/
def loadRepoLeanEnv (repoRoot : System.FilePath) (disc : DiscoveredBuildGraph) :
    ExceptT Refusal IO LoadedRepoEnv :=
  loadRepoLeanEnvWith defaultDoctrineOps repoRoot disc

/-- Inspect an already-loaded `LoadedRepoEnv` using `defaultDoctrineOps` without
    re-importing `loaded.disc.checkedModules`. -/
def inspectLoadedLeanEnv (repoRoot : System.FilePath) (loaded : LoadedRepoEnv)
    (replayExternal : ExternalReplayPolicy := .localOnly) :
    ExceptT Refusal IO CheckOutcome :=
  inspectLoadedLeanEnvWith defaultDoctrineOps repoRoot loaded replayExternal

/-- Inspect the compiled `Lean.Environment` using `defaultDoctrineOps`. -/
def inspectLeanEnv (repoRoot : System.FilePath) (disc : DiscoveredBuildGraph)
    (replayExternal : ExternalReplayPolicy := .localOnly) :
    ExceptT Refusal IO CheckOutcome :=
  inspectLeanEnvWith defaultDoctrineOps repoRoot disc replayExternal

/-- Run full build-graph verification, content-hash `.olean` freshness, `.setup.json` option checks,
    pinned-`lake` sysroot verification, sysroot `.olean` provenance resolution, kernel replay of
    every local module (and optionally cached pinned external deps), and pure
    `AspergillusV2.TypeDoctrine` + `AspergillusV2.ProofQuality` inspection against the target
    repository. -/
def runDoctrineCheck : ShellM CheckOutcome :=
  fun repo =>
    runDoctrineCheckWith defaultDoctrineOps (System.FilePath.mk repo.path.raw)
      repo.pkgScope repo.replayExternal

end AspergillusV2Shell.Doctrine
