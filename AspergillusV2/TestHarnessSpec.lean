import AspergillusV2.Types.Values
import AspergillusV2.Types.Values.Count

/-!
  Pure declarative test-harness schema and path/timing helpers (`AspergillusV2.TestHarnessSpec`).
  - Zero `import Lean`, zero `IO`, zero `Lean.Json`, zero `partial`, zero `sorry`, zero `unsafe`.
  - Zero raw primitives (`String`, `Nat`, `Bool`, `Option`, `ByteArray`, ...) in any `structure`
    or `inductive` field.
-/

namespace AspergillusV2.TestHarnessSpec

open AspergillusV2.Types.Values

/-- Classification of an end-to-end test case. -/
inductive E2ECaseKind where
  | violationCounterexample
  | tourTransition
  | externalBoundary
  deriving Repr, BEq, DecidableEq

namespace E2ECaseKind

def label : E2ECaseKind → String
  | .violationCounterexample => "violationCounterexample"
  | .tourTransition          => "tourTransition"
  | .externalBoundary        => "externalBoundary"

end E2ECaseKind

/-- Closed pass/fail status for a single test case outcome (replaces `Bool × Option String`). -/
inductive CaseResult where
  | passed
  | failed (reason : NonEmptyText)
  deriving Repr, BEq, DecidableEq

/-- Measured execution outcome for a single test job or E2E case (zero raw primitives). -/
structure CaseOutcome where
  name       : NonEmptyText
  kind       : E2ECaseKind
  result     : CaseResult
  durationMs : FiniteCount
  deriving Repr, BEq, DecidableEq

namespace CaseOutcome

def passed (o : CaseOutcome) : Bool :=
  match o.result with
  | .passed   => true
  | .failed _ => false

def error (o : CaseOutcome) : Option String :=
  match o.result with
  | .passed   => none
  | .failed r => some r.raw

def mkPassed (name : String) (kind : E2ECaseKind) (durationMs : Nat) : CaseOutcome :=
  let nameNE :=
    match NonEmptyText.parse name with
    | .ok ne   => ne
    | .error _ => NonEmptyText.ofLiteral "<case>"
  { name := nameNE, kind := kind, result := .passed, durationMs := FiniteCount.saturate durationMs }

def mkFailed (name : String) (kind : E2ECaseKind) (durationMs : Nat) (reason : String) : CaseOutcome :=
  let nameNE :=
    match NonEmptyText.parse name with
    | .ok ne   => ne
    | .error _ => NonEmptyText.ofLiteral "<case>"
  let reasonNE :=
    match NonEmptyText.parse reason with
    | .ok ne   => ne
    | .error _ => NonEmptyText.ofLiteral "unknown error"
  { name := nameNE, kind := kind, result := .failed reasonNE, durationMs := FiniteCount.saturate durationMs }

end CaseOutcome

/-- Aggregate outcome summary for an `E2EPlan` execution (zero raw primitives). -/
structure PlanSummary where
  passed   : FiniteCount
  failed   : FiniteCount
  totalMs  : FiniteCount
  outcomes : List CaseOutcome
  deriving Repr, BEq, DecidableEq

/-- One relative path + UTF-8 source buffer pair for a reusable template repository. -/
structure TemplateFile where
  relPath : NonEmptyText
  content : SourceBytes
  deriving Repr, BEq, DecidableEq

/-- Declarative specification of a reusable template repository built once and cloned per case
    (zero raw primitives). -/
structure TemplateRepoSpec where
  id        : NonEmptyText
  files     : List TemplateFile
  buildArgs : List NonEmptyText := [NonEmptyText.ofLiteral "build"]
  deriving Repr, BEq, DecidableEq

/-- Maximum directory nesting depth permitted when cloning a template workspace. -/
def maxCloneDepth : Nat := 256

/-- Validate a template identifier so `<scratch>/templates/<id>` cannot escape or collide. -/
def validateTemplateId (tid : String) : Except String Unit := do
  if tid.isEmpty then
    throw "template id cannot be empty"
  if tid == "." || tid == ".." then
    throw s!"invalid template id '{tid}'"
  if tid.contains '/' || tid.contains '\\' then
    throw s!"template id '{tid}' must not contain path separators"
  return ()

/-- Validate a relative path for template files, overlays, and removals (no absolute paths or `..`). -/
def validateRelPath (rel : String) : Except String Unit := do
  if rel.isEmpty then
    throw "relative fixture path cannot be empty"
  if rel.startsWith "/" || rel.startsWith "\\" then
    throw s!"fixture path '{rel}' must be relative, not absolute"
  let segs := (rel.replace "\\" "/").splitOn "/"
  if segs.any fun seg => seg == ".." then
    throw s!"fixture path '{rel}' must not contain '..' traversal segments"
  return ()

/-- Compiled artifacts inside `.lake/build` that Lean/Lake replace atomically (new inode) rather
    than truncating in place, making them safe to hardlink across parallel case workspaces.
    Mutable metadata files (`.trace`, `.hash`, `.setup.json`, `.rsp`) are copied instead so
    concurrent rebuilds cannot overwrite shared template inodes via `O_TRUNC`. -/
def isHardlinkableBuildArtifact (fileName : String) : Bool :=
  fileName.endsWith ".olean" ||
  fileName.endsWith ".olean.server" ||
  fileName.endsWith ".olean.private" ||
  fileName.endsWith ".ilean" ||
  fileName.endsWith ".o" ||
  fileName.endsWith ".c.o.export" ||
  fileName.endsWith ".c.o.noexport"

/-- Stable descending insertion by `durationMs.val` (preserves original order on ties). -/
def insertSlowestDesc (item : CaseOutcome) : List CaseOutcome → List CaseOutcome
  | [] => [item]
  | hd :: tl =>
    if item.durationMs.val > hd.durationMs.val then
      item :: hd :: tl
    else
      hd :: insertSlowestDesc item tl

/-- Return the slowest `k` outcomes in deterministic descending order of `durationMs`. -/
def topSlowest (k : Nat) (outcomes : List CaseOutcome) : List CaseOutcome :=
  let sorted := outcomes.foldl (init := []) fun acc o => insertSlowestDesc o acc
  sorted.take k

end AspergillusV2.TestHarnessSpec
