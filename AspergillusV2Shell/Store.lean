import AspergillusV2.Types.Values
import AspergillusV2.Types.Domain
import AspergillusV2Shell.ExternalTool

/-!
  Thin shell monad and repository file-listing helpers (`AspergillusV2Shell.Store`).
  Zero `System.FilePath.pathExists`; all subprocesses routed through `ExternalTool.runTool`.
-/

namespace AspergillusV2Shell.Store

open AspergillusV2.Types.Values
open AspergillusV2.Types.Domain
open AspergillusV2Shell.ExternalTool

/-- Primary monad transformer stack for shell operations against a `TargetRepo`. -/
abbrev ShellM := ReaderT TargetRepo (ExceptT Refusal IO)

/-- Construct a closed `Refusal` without any silent fallback. -/
def mkRefusal (tag msg : String) (remedy : NonEmptyText) (h : tag ≠ "" := by decide) : Refusal :=
  let reason :=
    match NonEmptyText.parse msg with
    | .ok t => t
    | .error _ => NonEmptyText.prependLiteral tag msg h
  { reason := reason, remedy := remedy }

/-- Lift a pure `Except String α` into `ExceptT Refusal IO α` with a typed `Refusal`. -/
def liftExcept {α : Type} (tag : String) (remedy : NonEmptyText) (res : Except String α)
    (h : tag ≠ "" := by decide) : ExceptT Refusal IO α :=
  match res with
  | .ok a => pure a
  | .error e => throw (mkRefusal tag e remedy h)

/-- Lift a pure `Except String α` into `ShellM α`. -/
def liftPure {α : Type} (tag : String) (remedy : NonEmptyText) (res : Except String α)
    (h : tag ≠ "" := by decide) : ShellM α :=
  fun _ => liftExcept tag remedy res h

/-- Lift an `IO (Except String α)` into `ShellM α`. -/
def liftIOExcept {α : Type} (tag : String) (remedy : NonEmptyText) (act : IO (Except String α))
    (h : tag ≠ "" := by decide) : ShellM α :=
  fun _ => do
    let res ← act
    liftExcept tag remedy res h

/-- Execute a raw `IO` action catching any `IO.Error` into a typed `Refusal`. -/
def tryIO {α : Type} (tag : String) (remedy : NonEmptyText) (act : IO α)
    (h : tag ≠ "" := by decide) : ExceptT Refusal IO α := do
  let ioAct : IO (Except String α) := do
    try
      let a ← act
      return .ok a
    catch e =>
      return .error s!"{tag}{e}"
  let res ← (ioAct : IO (Except String α))
  liftExcept tag remedy res h

/-- Execute a raw `IO` action inside `ShellM`, catching any `IO.Error` into a typed `Refusal`. -/
def tryShellIO {α : Type} (tag : String) (remedy : NonEmptyText) (act : IO α)
    (h : tag ≠ "" := by decide) : ShellM α :=
  fun _ => tryIO tag remedy act h

/-- Probe a filesystem path inside `ExceptT Refusal IO` via `symlinkMetadata.toBaseIO`. -/
def probePathExcept (tag : String) (remedy : NonEmptyText) (p : System.FilePath)
    (h : tag ≠ "" := by decide) : ExceptT Refusal IO FileProbe := do
  liftExcept tag remedy (← probePath p) h

/-- Probe a filesystem path inside `ShellM` via `symlinkMetadata.toBaseIO`. -/
def probePathShell (tag : String) (remedy : NonEmptyText) (p : System.FilePath)
    (h : tag ≠ "" := by decide) : ShellM FileProbe :=
  fun _ => probePathExcept tag remedy p h

/-- List all tracked and untracked non-ignored `.lean` files in the target git repository. -/
def listRepoLeanFiles : ShellM (List String) := do
  let repo ← read
  let dir := System.FilePath.mk repo.path.raw
  let remedy := NonEmptyText.ofLiteral "ensure git repository is readable"
  let (stdout, _) ← liftIOExcept "git: " remedy
    (runTool .git #["ls-files", "-z", "--cached", "--others", "--exclude-standard"] .requireZero (some dir))
  let nul := String.singleton (Char.ofNat 0)
  let candidates := (stdout.splitOn nul).filter fun l => !l.isEmpty && l.endsWith ".lean"
  let checked ← candidates.mapM fun (rel : String) => do
    let full := System.FilePath.mk repo.path.raw / System.FilePath.mk rel
    match ← probePathShell "git: " remedy full with
    | .regularFile => pure (some rel)
    | .absent => pure none
    | .symlink =>
      let md ← tryShellIO "git: " remedy full.metadata
      if md.type == .file then pure (some rel) else pure none
    | .directory | .other => pure none
  pure (checked.filterMap id)

end AspergillusV2Shell.Store
