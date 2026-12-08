import AspergillusV2.Types.Values
import AspergillusV2.Types.Values.Span

/-!
  Diagnostic classification (`AspergillusV2.Mend.Classify`), ported from `lean-mend`
  `Core/Classify`. `classify` is pure and total. Lean's message `kind` decides first because it
  does not depend on wording; where Lean names no kind (`[anonymous]`, modelled as
  `OptionalText.absent`) the message text decides, compared without case.
-/

namespace AspergillusV2.Mend

open AspergillusV2.Types.Values

/-- Text that may be absent. -/
inductive OptionalText where
  | absent
  | present (value : NonEmptyText)
  deriving DecidableEq, Repr

/-- A source span that the probe may not have resolved. -/
inductive OptionalSpan where
  | absent
  | present (span : ByteSpan)
  deriving DecidableEq, Repr

inductive Severity where
  | error
  | warning
  | information
  deriving DecidableEq, Repr

/-- One message of a failed build. -/
structure Diagnostic where
  module : NonEmptyText
  span : OptionalSpan
  severity : Severity
  /-- Lean's message kind, e.g. `lean.unknownIdentifier._namedError`; absent when Lean names none. -/
  kind : OptionalText
  text : NonEmptyText
  deriving DecidableEq, Repr

/-- The error classes. Closed: a new class makes the compiler find every consumer. -/
inductive ErrorClass where
  | unknownIdentifier
  | unknownNamespace
  /-- A binder without a type repeats a section `variable`'s name (Lean v4.33+). -/
  | binderOverride
  | missingDecidable
  /-- A tactic could not act on its goal. -/
  | tacticFailed
  | typeMismatch
  | simpNoProgress
  | unsolvedGoals
  | noGoals
  /-- Deterministic (heartbeat) timeout. -/
  | heartbeat
  /-- Wall-clock timeout. -/
  | wallclock
  | unknown
  deriving DecidableEq, Repr

def ErrorClass.all : List ErrorClass :=
  [.unknownIdentifier, .unknownNamespace, .binderOverride, .missingDecidable, .tacticFailed,
   .typeMismatch, .simpNoProgress, .unsolvedGoals, .noGoals, .heartbeat, .wallclock, .unknown]

theorem ErrorClass.mem_all (c : ErrorClass) : c ∈ ErrorClass.all := by
  cases c <;> decide

theorem ErrorClass.all_nodup : ErrorClass.all.Nodup := by decide

/-- A wall-clock timeout is the host's fault and `unknown` has no rule, so no rule edits the
target for either. -/
def ErrorClass.editable : ErrorClass → Bool
  | .wallclock | .unknown => false
  | .unknownIdentifier | .unknownNamespace | .binderOverride | .missingDecidable
  | .tacticFailed | .typeMismatch | .simpNoProgress | .unsolvedGoals | .noGoals
  | .heartbeat => true

@[simp] theorem ErrorClass.editable_wallclock : ErrorClass.wallclock.editable = false := rfl
@[simp] theorem ErrorClass.editable_unknown : ErrorClass.unknown.editable = false := rfl

theorem ErrorClass.editable_eq_false_iff (c : ErrorClass) :
    c.editable = false ↔ c = .wallclock ∨ c = .unknown := by
  cases c <;> decide

/-- `s` contains `pat`, compared without case. -/
private def has (s pat : String) : Bool :=
  (s.toLower.splitOn pat.toLower).length > 1

/-- The class from Lean's named message kind, when there is one. -/
private inductive KindClass where
  | named (c : ErrorClass)
  | unnamed

/-- The message kinds Lean names that decide a class before the text does. -/
private inductive KnownKind where
  | unknownIdentifier
  | heartbeat
  | unsolvedGoals
  | synthInstanceFailed

private def KnownKind.wire : KnownKind → String
  | .unknownIdentifier => "lean.unknownIdentifier._namedError"
  | .heartbeat => "runtime.maxHeartbeats"
  | .unsolvedGoals => "Tactic.unsolvedGoals"
  | .synthInstanceFailed => "lean.synthInstanceFailed._namedError"

private def KnownKind.all : List KnownKind :=
  [.unknownIdentifier, .heartbeat, .unsolvedGoals, .synthInstanceFailed]

private def KnownKind.ofWire (kind : String) : Option KnownKind :=
  KnownKind.all.find? fun k => k.wire == kind

private def classOfKind (kind : String) (text : String) : KindClass :=
  match KnownKind.ofWire kind with
  | some .unknownIdentifier => .named .unknownIdentifier
  | some .heartbeat => .named .heartbeat
  | some .unsolvedGoals => .named .unsolvedGoals
  | some .synthInstanceFailed =>
    if has text "Decidable" then .named .missingDecidable else .named .unknown
  | none => .unnamed

/-- The class from the message text, in precedence order. -/
def classOfText (t : String) : ErrorClass :=
  if has t "(deterministic) timeout" then .heartbeat
  else if has t "timeout" then .wallclock
  else if has t "unknown identifier" || has t "unknown constant" then .unknownIdentifier
  else if has t "unknown namespace" then .unknownNamespace
  else if has t "may have their binders kinds be overridden" then .binderOverride
  else if has t "failed to synthesize" && has t "Decidable" then .missingDecidable
  else if t.startsWith "Tactic `" && has t "` failed" then .tacticFailed
  -- `omega` names no kind and does not say "Tactic `omega` failed"; it fails on its goal.
  else if t.startsWith "omega could not prove the goal" then .tacticFailed
  else if has t "type mismatch" then .typeMismatch
  else if has t "made no progress" then .simpNoProgress
  else if has t "unsolved goals" then .unsolvedGoals
  else if has t "no goals to be solved" then .noGoals
  else .unknown

/-- The error class of a diagnostic. -/
def classify (d : Diagnostic) : ErrorClass :=
  match d.kind with
  | .absent => classOfText d.text.raw
  | .present k =>
    match classOfKind k.raw d.text.raw with
    | .named c => c
    | .unnamed => classOfText d.text.raw

/-- Named kinds decide before the text, whatever the text says. -/
@[simp] theorem classify_unknownIdentifier_kind (d : Diagnostic) (k : NonEmptyText)
    (hk : d.kind = .present k) (h : k.raw = "lean.unknownIdentifier._namedError") :
    classify d = .unknownIdentifier := by
  simp [classify, hk, h, classOfKind, KnownKind.ofWire, KnownKind.all, KnownKind.wire]

@[simp] theorem classify_heartbeat_kind (d : Diagnostic) (k : NonEmptyText)
    (hk : d.kind = .present k) (h : k.raw = "runtime.maxHeartbeats") :
    classify d = .heartbeat := by
  simp [classify, hk, h, classOfKind, KnownKind.ofWire, KnownKind.all, KnownKind.wire]

@[simp] theorem classify_unsolvedGoals_kind (d : Diagnostic) (k : NonEmptyText)
    (hk : d.kind = .present k) (h : k.raw = "Tactic.unsolvedGoals") :
    classify d = .unsolvedGoals := by
  simp [classify, hk, h, classOfKind, KnownKind.ofWire, KnownKind.all, KnownKind.wire]

/-- An absent kind is classified by text alone. -/
@[simp] theorem classify_absent (d : Diagnostic) (hk : d.kind = .absent) :
    classify d = classOfText d.text.raw := by
  simp [classify, hk]

end AspergillusV2.Mend
