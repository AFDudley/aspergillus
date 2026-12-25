import Lean
import AspergillusV2.Types.Values
import AspergillusV2.Types.Values.Count
import AspergillusV2.KernelEnv
import AspergillusV2.Dedupe
import AspergillusV2.SyntaxPatch
import AspergillusV2.ShellSupport
import AspergillusV2.Temper.Local
import AspergillusV2.Temper.Hoist
import AspergillusV2.Temper.GenericSop

/-!
  Pure core for higher-order / dependent pattern anti-unification hoisting
  (`AspergillusV2.Temper.PolyHoist`, Pass A).

  Implements the pure half of the two-phase dependent pattern anti-unification pass
  (Pfenning LICS 1991 + Baumgartner, Kutsia, Levy & Villaret JAR 2017):
  - Closed domain types with ZERO raw primitives (`String`, `Nat`, `Bool`, `Option`, `ByteArray`)
    in any `structure` or `inductive` field.
  - Closed `PolyHoleKind`: `universeLevel | typeParam | instanceParam | predOrCtor | valueParam`.
  - Closed `PolyHoistSkipReason` diagnostics (zero silent swallows).
  - Pure well-founded topological hole sorter `sortPolyHoles` ordering holes strictly in
    `(dependency order, PolyHoleKind rank, PolyHoleId index)` order (zero `sorry`, zero fuel,
    zero `partial`), with kernel theorems proving permutation preservation (`sortPolyHoles_perm`)
    and topological dependency soundness (`sortPolyHoles_deps_before`).
  - General lockstep source-AST template extractor `extractAstTemplateMulti` preserving original
    source syntax, whitespace, dependent `if h :` / `match` forms, and tactic proofs verbatim
    (zero proof-term decompilation, zero `Eq.ndrec` / `fun v hv =>` / `suffices hAlias` /
    `generalize` adapter residue).
  - Pure polymorphic helper & resilient `@[simp]` unfolding lemma renderer
    (`:= rfl` → `:= by unfold <stem>; rfl` → `:= by simp [<stem>]` → omitted).

  Invariants:
  - Zero `IO`, zero `Lean.Json`, zero `partial`, zero `unsafe`, zero `sorry`, zero fuel,
    zero `!`/`getD`/`headD`/`getLastD`/`getDM`/`panic*`/`outOfBounds`, standard axioms only.
-/

namespace AspergillusV2.Temper.PolyHoist

open Lean
open AspergillusV2.Types.Values
open AspergillusV2.KernelEnv
open AspergillusV2.Dedupe
open AspergillusV2.SyntaxPatch
open AspergillusV2.ShellSupport
open AspergillusV2.Temper.Local
open AspergillusV2.Temper.Hoist

/-! ### Section 1: Closed Domain Types (Zero Raw Primitives) -/

/-- Maximum permitted total hole arity (including type/instance/predicate/constructor/value holes)
    for a synthesized polymorphic hoisted helper. -/
def maxPolyHoleArity : Nat := 10

/-- Closed identifier for a higher-order / dependent pattern hole in a `PolyHoist` telescope. -/
structure PolyHoleId where
  index : FiniteCount
  deriving Repr, BEq, DecidableEq

namespace PolyHoleId

instance : LawfulBEq PolyHoleId where
  rfl := fun {a} => by
    change (a.index.val == a.index.val) = true
    exact beq_self_eq_true a.index.val
  eq_of_beq := fun {a b} h => by
    have hv : a.index.val = b.index.val :=
      beq_iff_eq.mp (show (a.index.val == b.index.val) = true from h)
    cases a; cases b
    rename_i ia ib
    cases ia; cases ib
    dsimp only at hv
    subst hv
    rfl

instance : Ord PolyHoleId := ⟨fun a b => compare a.index.val b.index.val⟩

def ofNat (n : Nat) : PolyHoleId := ⟨FiniteCount.saturate n⟩

@[simp] theorem ofNat_index_val_eq_min (n : Nat) :
    (ofNat n).index.val = min n (UInt64.size - 1) :=
  FiniteCount.saturate_val_eq_min n

end PolyHoleId

/-- Closed classification of a polymorphic pattern hole, determining its canonical telescope
    order: `universeLevel` → `typeParam` → `instanceParam` → `predOrCtor` → `valueParam`. -/
inductive PolyHoleKind where
  | universeLevel
  | typeParam
  | instanceParam
  | predOrCtor
  | valueParam
  deriving Repr, BEq, DecidableEq

namespace PolyHoleKind

def all : List PolyHoleKind := [
  .universeLevel,
  .typeParam,
  .instanceParam,
  .predOrCtor,
  .valueParam
]

def rank : PolyHoleKind → Nat
  | .universeLevel => 0
  | .typeParam     => 1
  | .instanceParam => 2
  | .predOrCtor    => 3
  | .valueParam    => 4

def code : PolyHoleKind → NonEmptyText
  | .universeLevel => NonEmptyText.ofLiteral "universeLevel"
  | .typeParam     => NonEmptyText.ofLiteral "typeParam"
  | .instanceParam => NonEmptyText.ofLiteral "instanceParam"
  | .predOrCtor    => NonEmptyText.ofLiteral "predOrCtor"
  | .valueParam    => NonEmptyText.ofLiteral "valueParam"

@[simp] theorem mem_all (k : PolyHoleKind) : k ∈ all := by
  cases k <;> simp [all]

theorem all_nodup : all.Nodup := by decide

theorem rank_injective (a b : PolyHoleKind) (h : a.rank = b.rank) : a = b := by
  cases a <;> cases b <;> first | rfl | (exfalso; revert h; decide)

theorem code_injective (a b : PolyHoleKind) (h : a.code = b.code) : a = b := by
  cases a <;> cases b <;> first | rfl | (exfalso; revert h; decide)

end PolyHoleKind

/-- Closed binder visibility for rendering a `PolyHoleSpec` in a Lean 4 declaration header. -/
inductive PolyBinderVis where
  | levelParam
  | implicit
  | instanceImp
  | explicit
  deriving Repr, BEq, DecidableEq

namespace PolyBinderVis

def defaultForKind : PolyHoleKind → PolyBinderVis
  | .universeLevel => .levelParam
  | .typeParam     => .implicit
  | .instanceParam => .instanceImp
  | .predOrCtor    => .explicit
  | .valueParam    => .explicit

end PolyBinderVis

/-- Closed specification of one lifted higher-order / dependent pattern hole.
    Zero raw primitives (`String`, `Nat`, `Bool`, `Option`). -/
structure PolyHoleSpec where
  id         : PolyHoleId
  kind       : PolyHoleKind
  visibility : PolyBinderVis
  binderName : NonEmptyText
  typeText   : NonEmptyText
  deps       : List PolyHoleId
  boundVars  : List (List NonEmptyText)
  argTexts   : List NonEmptyText
  deriving Repr, DecidableEq

instance : BEq PolyHoleSpec := ⟨fun a b => decide (a = b)⟩

instance : LawfulBEq PolyHoleSpec where
  rfl := decide_eq_true rfl
  eq_of_beq h := of_decide_eq_true h

/-- Closed diagnostic enum explaining why a candidate polymorphic hoist was skipped or refused.
    Zero silent `.error _` swallows. -/
inductive PolyHoistSkipReason where
  | nonPatternHoleApp
  | arityExceeded
  | typeCheckFailed
  | elabOrReplayFailed
  | warningEmitted
  | escapeHatchDetected
  | noStrictShrink
  | nameCollision
  | noSharedStem
  | protectedConflict
  | cyclicDependency
  | insufficientMembers
  | missingBodyOrSig
  | anchorBuildFailed
  | adapterResidueDetected
  deriving Repr, BEq, DecidableEq

namespace PolyHoistSkipReason

def all : List PolyHoistSkipReason := [
  .nonPatternHoleApp,
  .arityExceeded,
  .typeCheckFailed,
  .elabOrReplayFailed,
  .warningEmitted,
  .escapeHatchDetected,
  .noStrictShrink,
  .nameCollision,
  .noSharedStem,
  .protectedConflict,
  .cyclicDependency,
  .insufficientMembers,
  .missingBodyOrSig,
  .anchorBuildFailed,
  .adapterResidueDetected
]

def code : PolyHoistSkipReason → NonEmptyText
  | .nonPatternHoleApp      => NonEmptyText.ofLiteral "nonPatternHoleApp"
  | .arityExceeded          => NonEmptyText.ofLiteral "arityExceeded"
  | .typeCheckFailed        => NonEmptyText.ofLiteral "typeCheckFailed"
  | .elabOrReplayFailed     => NonEmptyText.ofLiteral "elabOrReplayFailed"
  | .warningEmitted         => NonEmptyText.ofLiteral "warningEmitted"
  | .escapeHatchDetected    => NonEmptyText.ofLiteral "escapeHatchDetected"
  | .noStrictShrink         => NonEmptyText.ofLiteral "noStrictShrink"
  | .nameCollision          => NonEmptyText.ofLiteral "nameCollision"
  | .noSharedStem           => NonEmptyText.ofLiteral "noSharedStem"
  | .protectedConflict      => NonEmptyText.ofLiteral "protectedConflict"
  | .cyclicDependency       => NonEmptyText.ofLiteral "cyclicDependency"
  | .insufficientMembers    => NonEmptyText.ofLiteral "insufficientMembers"
  | .missingBodyOrSig       => NonEmptyText.ofLiteral "missingBodyOrSig"
  | .anchorBuildFailed      => NonEmptyText.ofLiteral "anchorBuildFailed"
  | .adapterResidueDetected => NonEmptyText.ofLiteral "adapterResidueDetected"

@[simp] theorem mem_all (r : PolyHoistSkipReason) : r ∈ all := by
  cases r <;> simp [all]

theorem code_injective (a b : PolyHoistSkipReason) (h : a.code = b.code) : a = b := by
  cases a <;> cases b <;> first | rfl | (exfalso; revert h; decide)

end PolyHoistSkipReason

/-- Structured diagnostic emitted whenever `PolyHoist` skips or refuses a candidate cluster. -/
structure PolyHoistDiagnostic where
  clusterStem : NonEmptyText
  reason      : PolyHoistSkipReason
  detail      : NonEmptyText
  deriving Repr, BEq, DecidableEq

namespace PolyHoistDiagnostic

def mkText (stem : String) (reason : PolyHoistSkipReason) (detail : String) :
    PolyHoistDiagnostic :=
  { clusterStem := NonEmptyText.ofOr "cluster" stem
    reason      := reason
    detail      := NonEmptyText.ofOr "skipped" detail }

def toNonEmptyText (d : PolyHoistDiagnostic) : NonEmptyText :=
  NonEmptyText.ofOr "polyHoist error"
    s!"[polyHoist:{d.reason.code.raw}] {d.clusterStem.raw}: {d.detail.raw}"

def toHoistDiagnostic (d : PolyHoistDiagnostic) : HoistDiagnostic :=
  HoistDiagnostic.mkText s!"polyHoist:{d.reason.code.raw}" s!"{d.clusterStem.raw}: {d.detail.raw}"

end PolyHoistDiagnostic

/-! ### Section 2: Pure Well-Founded Topological Hole Sorter & Kernel Proofs -/

/-- Canonical tie-breaking priority between two ready holes: kind rank first
    (`universeLevel` → `typeParam` → `instanceParam` → `predOrCtor` → `valueParam`),
    then `PolyHoleId.index.val`. -/
def polyHolePriorityLt (a b : PolyHoleSpec) : Bool :=
  a.kind.rank < b.kind.rank ||
  (a.kind.rank == b.kind.rank && a.id.index.val < b.id.index.val)

/-- True iff every dependency of `h` has already been placed (none remain in `remaining`). -/
def isPolyHoleReady (remaining : List PolyHoleSpec) (h : PolyHoleSpec) : Bool :=
  h.deps.all fun depId => !remaining.any fun r => r.id == depId

/-- Choose the highest-priority ready hole from `candidates`, keeping `best` on ties. -/
private def pickBestReady (best : PolyHoleSpec) : List PolyHoleSpec → PolyHoleSpec
  | [] => best
  | c :: rest =>
    if polyHolePriorityLt c best then pickBestReady c rest
    else pickBestReady best rest

private theorem pickBestReady_mem (best : PolyHoleSpec) (cs : List PolyHoleSpec) :
    pickBestReady best cs = best ∨ pickBestReady best cs ∈ cs := by
  induction cs generalizing best with
  | nil => exact Or.inl rfl
  | cons c rest ih =>
    simp only [pickBestReady]
    split
    · rcases ih c with hEq | hIn
      · rw [hEq]; exact Or.inr List.mem_cons_self
      · exact Or.inr (List.mem_cons_of_mem c hIn)
    · rcases ih best with hEq | hIn
      · exact Or.inl hEq
      · exact Or.inr (List.mem_cons_of_mem c hIn)

private theorem pickBestReady_preserves_pred (P : PolyHoleSpec → Bool)
    (best : PolyHoleSpec) (cs : List PolyHoleSpec)
    (hBest : P best = true) (hCs : ∀ c ∈ cs, P c = true) :
    P (pickBestReady best cs) = true := by
  rcases pickBestReady_mem best cs with hEq | hIn
  · rw [hEq]; exact hBest
  · exact hCs _ hIn

/-- Select the highest-priority ready hole in `remaining` (returns `none` iff a dependency cycle
    exists among non-empty `remaining`). -/
private def selectNextReady? (remaining : List PolyHoleSpec) : Option PolyHoleSpec :=
  match remaining.filter (isPolyHoleReady remaining) with
  | [] => none
  | first :: rest => some (pickBestReady first rest)

private theorem selectNextReady?_spec (remaining : List PolyHoleSpec) (h : PolyHoleSpec)
    (hSel : selectNextReady? remaining = some h) :
    h ∈ remaining ∧ isPolyHoleReady remaining h = true := by
  unfold selectNextReady? at hSel
  cases hFilt : remaining.filter (isPolyHoleReady remaining) with
  | nil => simp [hFilt] at hSel
  | cons first rest =>
    simp only [hFilt, Option.some.injEq] at hSel
    subst hSel
    have hMemFilt : ∀ x ∈ first :: rest, x ∈ remaining ∧ isPolyHoleReady remaining x = true := by
      intro x hx
      rw [← hFilt] at hx
      exact List.mem_filter.mp hx
    have hFirst := hMemFilt first List.mem_cons_self
    have hRest : ∀ c ∈ rest, isPolyHoleReady remaining c = true :=
      fun c hc => (hMemFilt c (List.mem_cons_of_mem first hc)).2
    have hMemPicked : pickBestReady first rest ∈ first :: rest := by
      rcases pickBestReady_mem first rest with hEq | hIn
      · rw [hEq]; exact List.mem_cons_self
      · exact List.mem_cons_of_mem first hIn
    exact ⟨(hMemFilt _ hMemPicked).1,
      pickBestReady_preserves_pred (isPolyHoleReady remaining) first rest hFirst.2 hRest⟩

/-- Pure well-founded Kahn topological sort over `PolyHoleSpec`s.
    Terminates strictly on `remaining.length` (zero fuel, zero `partial`, zero `sorry`).
    Fails closed with `.error .cyclicDependency` when a cycle prevents ordering. -/
private def sortPolyHolesGo (remaining : List PolyHoleSpec) :
    Except PolyHoistSkipReason (List PolyHoleSpec) :=
  if hEmpty : remaining.isEmpty then
    .ok []
  else
    match hSel : selectNextReady? remaining with
    | none => .error .cyclicDependency
    | some h =>
      have hMem : h ∈ remaining := (selectNextReady?_spec remaining h hSel).1
      have hLt : (remaining.erase h).length < remaining.length := by
        rw [List.length_erase_of_mem hMem]
        have hPos : 0 < remaining.length := List.length_pos_of_mem hMem
        omega
      match sortPolyHolesGo (remaining.erase h) with
      | .error e => .error e
      | .ok tail => .ok (h :: tail)
termination_by remaining.length

/-- Topologically sort a list of `PolyHoleSpec`s strictly in dependency + kind order
    (`universeLevel` → `typeParam` → `instanceParam` → `predOrCtor` → `valueParam`).
    Returns `.error .cyclicDependency` on any dependency cycle. -/
def sortPolyHoles (holes : List PolyHoleSpec) : Except PolyHoistSkipReason (List PolyHoleSpec) :=
  sortPolyHolesGo holes

private theorem sortPolyHolesGo_perm (remaining out : List PolyHoleSpec)
    (h : sortPolyHolesGo remaining = .ok out) :
    out.Perm remaining := by
  rw [sortPolyHolesGo] at h
  split at h
  · rename_i hEmpty
    injection h with hOut
    subst hOut
    have hNil : remaining = [] := List.isEmpty_iff.mp hEmpty
    subst hNil
    exact List.Perm.nil
  · split at h
    · cases h
    · rename_i next hSel
      have hMem : next ∈ remaining := (selectNextReady?_spec remaining next hSel).1
      cases hRec : sortPolyHolesGo (remaining.erase next) with
      | error e => simp [hRec] at h
      | ok tail =>
        simp only [hRec, Except.ok.injEq] at h
        subst h
        have hPermTail : tail.Perm (remaining.erase next) :=
          sortPolyHolesGo_perm (remaining.erase next) tail hRec
        exact (hPermTail.cons next).trans (List.perm_cons_erase hMem).symm
termination_by remaining.length
decreasing_by
  rw [List.length_erase_of_mem hMem]
  have hPos : 0 < remaining.length := List.length_pos_of_mem hMem
  omega

/-- Kernel theorem: `sortPolyHoles` preserves the exact multiset of holes (zero dropped or
    duplicated holes). -/
theorem sortPolyHoles_perm (holes sorted : List PolyHoleSpec)
    (hOk : sortPolyHoles holes = .ok sorted) :
    sorted.Perm holes :=
  sortPolyHolesGo_perm holes sorted hOk

/-- Predicate stating that every dependency `d ∈ h.deps` which exists somewhere in `ordered`
    strictly precedes `h` in `ordered`. -/
def IsTopologicallyOrdered (ordered : List PolyHoleSpec) : Prop :=
  ∀ (pfx : List PolyHoleSpec) (h : PolyHoleSpec) (sfx : List PolyHoleSpec),
    ordered = pfx ++ h :: sfx →
    ∀ depId ∈ h.deps,
      (∃ x ∈ ordered, x.id = depId) →
      ∃ x ∈ pfx, x.id = depId

private theorem isPolyHoleReady_no_dep_in (remaining : List PolyHoleSpec) (h : PolyHoleSpec)
    (hReady : isPolyHoleReady remaining h = true) (depId : PolyHoleId) (hDep : depId ∈ h.deps) :
    ∀ x ∈ remaining, x.id ≠ depId := by
  unfold isPolyHoleReady at hReady
  have hAll := List.all_eq_true.mp hReady depId hDep
  simp only [Bool.not_eq_true', List.any_eq_false, beq_iff_eq] at hAll
  intro x hx hEq
  exact absurd hEq (by simpa using hAll x hx)

private theorem sortPolyHolesGo_deps_before (remaining out : List PolyHoleSpec)
    (h : sortPolyHolesGo remaining = .ok out) :
    IsTopologicallyOrdered out := by
  rw [sortPolyHolesGo] at h
  split at h
  · injection h with hOut
    subst hOut
    intro pfx hd sfx hEq
    cases pfx <;> simp at hEq
  · split at h
    · cases h
    · rename_i next hSel
      have ⟨hMem, hReady⟩ := selectNextReady?_spec remaining next hSel
      cases hRec : sortPolyHolesGo (remaining.erase next) with
      | error e => simp [hRec] at h
      | ok tail =>
        simp only [hRec, Except.ok.injEq] at h
        subst h
        have hPermTail : tail.Perm (remaining.erase next) :=
          sortPolyHolesGo_perm (remaining.erase next) tail hRec
        have hTailOrd : IsTopologicallyOrdered tail :=
          sortPolyHolesGo_deps_before (remaining.erase next) tail hRec
        intro pfx hd sfx hSplit depId hDep ⟨w, hwMem, hwId⟩
        cases pfx with
        | nil =>
          simp only [List.nil_append, List.cons.injEq] at hSplit
          rcases hSplit with ⟨rfl, rfl⟩
          have hwInRem : w ∈ remaining := by
            rcases List.mem_cons.mp hwMem with rfl | hwTail
            · exact hMem
            · exact List.mem_of_mem_erase (hPermTail.subset hwTail)
          exact absurd hwId (isPolyHoleReady_no_dep_in remaining next hReady depId hDep w hwInRem)
        | cons p0 pRest =>
          simp only [List.cons_append, List.cons.injEq] at hSplit
          rcases hSplit with ⟨rfl, hTailEq⟩
          by_cases hNextEq : next.id = depId
          · exact ⟨next, List.mem_cons_self, hNextEq⟩
          · have hwInTail : w ∈ tail := by
              rcases List.mem_cons.mp hwMem with rfl | hwT
              · exact absurd hwId hNextEq
              · exact hwT
            obtain ⟨x, hxInPRest, hxId⟩ :=
              hTailOrd pRest hd sfx hTailEq depId hDep ⟨w, hwInTail, hwId⟩
            exact ⟨x, List.mem_cons_of_mem next hxInPRest, hxId⟩
termination_by remaining.length
decreasing_by
  rw [List.length_erase_of_mem hMem]
  have hPos : 0 < remaining.length := List.length_pos_of_mem hMem
  omega

/-- Kernel theorem: every hole list accepted by `sortPolyHoles` is strictly topologically ordered —
    no hole ever references a later hole in the emitted telescope. -/
theorem sortPolyHoles_deps_before (holes sorted : List PolyHoleSpec)
    (hOk : sortPolyHoles holes = .ok sorted) :
    IsTopologicallyOrdered sorted :=
  sortPolyHolesGo_deps_before holes sorted hOk

/-- Corollary: `sortPolyHoles` preserves exact hole count. -/
theorem sortPolyHoles_length (holes sorted : List PolyHoleSpec)
    (hOk : sortPolyHoles holes = .ok sorted) :
    sorted.length = holes.length :=
  (sortPolyHoles_perm holes sorted hOk).length_eq

/-! ### Section 3: Control-Flow CST Check, Lexical Ident Scan & Polymorphic Helper Rendering -/

/-- True iff `stx` contains a control-flow, local-binding, `do`, or tactic-block term at any depth. -/
def syntaxUsesControlFlow (stx : Lean.Syntax) : Bool :=
  match stx with
  | .node _ k args =>
    k == ``Lean.Parser.Term.match || k == ``termIfThenElse || k == ``termDepIfThenElse ||
    k == ``termIfLet || k == ``Lean.Parser.Term.let || k == ``Lean.Parser.Term.letrec ||
    k == ``Lean.Parser.Term.have || k == ``Lean.Parser.Term.do ||
    k == ``Lean.Parser.Term.byTactic ||
    args.attach.any fun ⟨a, _⟩ => syntaxUsesControlFlow a
  | _ => false
termination_by sizeOf stx
decreasing_by
  have := Array.sizeOf_lt_of_mem ‹_›
  simp_wf
  omega

/-- Fold over identifier-head runs in `text`, passing `(identRun, precedingDots)` for each token
    and each separator character (handles `m`, `m.field`, `.field`, `s!"{m}"`). -/
private def foldIdentRuns {α : Type} (text : String) (init : α)
    (onRun : String → Nat → α → α) (onSep : Char → α → α) : α :=
  let (cur, _, dots, acc) :=
    text.foldl (init := ("", false, 0, init)) fun (cur, quoted, dots, acc) c =>
      if quoted then (cur.push c, c != idEndEscape, dots, acc)
      else if isIdRest c && !(cur.isEmpty && (c == '!' || c == '?' || c == '\'')) then
        (cur.push c, false, dots, acc)
      else if c == idBeginEscape && cur.isEmpty then (cur.push c, true, dots, acc)
      else
        let dots' := if c != '.' then 0 else if cur.isEmpty then dots + 1 else 1
        ("", false, dots', onSep c (onRun cur dots acc))
  onRun cur dots acc

/-- True iff the atomic identifier `ident` occurs in `text` as a whole identifier token, either
    alone or as the head of a field access (`m`, `m.field`), but not as a field (`x.m`, `.m`).
    Purely lexical, so string-literal contents count (`s!"{m}"` uses `m`). -/
def identUsedInExprText (ident text : String) : Bool :=
  foldIdentRuns text false (fun cur dots found => found || (cur == ident && dots != 1))
    (fun _ a => a)

/-- Render a single term-level `PolyHoleSpec` binder according to its `PolyBinderVis`. -/
def renderPolyBinder (h : PolyHoleSpec) : NonEmptyText :=
  let txt :=
    match h.visibility with
    | .levelParam  => h.binderName.raw
    | .implicit    => "{" ++ h.binderName.raw ++ " : " ++ h.typeText.raw ++ "}"
    | .instanceImp => "[" ++ h.binderName.raw ++ " : " ++ h.typeText.raw ++ "]"
    | .explicit    => "(" ++ h.binderName.raw ++ " : " ++ h.typeText.raw ++ ")"
  NonEmptyText.ofOr h.binderName.raw txt h.binderName.valid

/-- Render the universe-level parameter suffix `.{u, v}` when `.universeLevel` holes exist. -/
def renderLevelSuffix (holes : List PolyHoleSpec) : String :=
  let levels := holes.filterMap fun h =>
    match h.kind with
    | .universeLevel => some h.binderName.raw
    | _              => none
  match levels with
  | [] => ""
  | ls => ".{" ++ String.intercalate ", " ls ++ "}"

/-- Split topologically sorted holes into `(prefixHoles, suffixValueHoles)`: the longest trailing
    suffix of `.valueParam` holes is placed after `baseBinders` for idiomatic Lean 4 call sites
    (e.g. `evalSpine n 10`), while preserving exact topological dependency order across the entire
    telescope (any `.valueParam` depended on by a later hole remains in `prefixHoles`). -/
def splitPolyHolesAroundBase (sortedHoles : List PolyHoleSpec) :
    List PolyHoleSpec × List PolyHoleSpec :=
  let trailingRev := sortedHoles.reverse.takeWhile (fun h => h.kind == .valueParam)
  let suffix := trailingRev.reverse
  let prefixLen := sortedHoles.length - suffix.length
  (sortedHoles.take prefixLen, suffix)

/-- Render a polymorphic hoisted helper definition and its companion `@[simp]` unfolding lemma
    using sorted `PolyHoleSpec` holes, base binders, return type, body, and lemma proof text,
    wrapping declaration headers onto idiomatic `<= 100`-column lines. -/
def renderPolyHelperAndLemmaWithProof
    (isPrivate : Bool)
    (hoistedName : NonEmptyText)
    (sortedHoles : List PolyHoleSpec)
    (baseBinders : List NonEmptyText)
    (baseNames : List NonEmptyText)
    (retTy : NonEmptyText)
    (bodyText : NonEmptyText)
    (proofText : String) (isEqns : Bool := false) :
    NonEmptyText × NonEmptyText :=
  let visPrefix := if isPrivate then "private " else ""
  let lvlSuffix := renderLevelSuffix sortedHoles
  let termHoles := sortedHoles.filter (fun h => h.kind != .universeLevel)
  let (prefHoles, suffHoles) := splitPolyHolesAroundBase termHoles
  let allBinders := prefHoles.map renderPolyBinder ++ baseBinders ++ suffHoles.map renderPolyBinder
  let explicitNames (hs : List PolyHoleSpec) : List NonEmptyText :=
    hs.filterMap fun h =>
      match h.visibility with
      | .explicit => some h.binderName
      | _         => none
  let allAppNames := explicitNames prefHoles ++ baseNames ++ explicitNames suffHoles
  let binderToks := allBinders.map (·.raw)
  let retToks := GenericSop.splitChunksOrWhole retTy.raw
  let defHead := s!"{visPrefix}def {hoistedName.raw}{lvlSuffix}"
  let defTail := if isEqns then ":" :: retToks else ":" :: retToks ++ [":="]
  let defHeader := GenericSop.packLineTokens 100 "" "    " (defHead :: binderToks ++ defTail)
  let defSrc := s!"{defHeader}\n  {bodyText.raw}\n"
  let namesStr := String.intercalate " " (allAppNames.map (·.raw))
  let lhsApp :=
    if namesStr.isEmpty then hoistedName.raw
    else s!"{hoistedName.raw} {namesStr}"
  let lemHead := s!"@[simp] {visPrefix}theorem {hoistedName.raw}_eq{lvlSuffix}"
  let lemSig := GenericSop.packLineTokens 100 "" "    " (lemHead :: binderToks ++ [":"])
  let eqSingle := s!"    {lhsApp} = ({bodyText.raw}) := {proofText}"
  let eqBody :=
    if eqSingle.length ≤ 100 then eqSingle
    else
      GenericSop.wrapLine 100 "    " "      " s!"{lhsApp} =" ++ "\n" ++
      GenericSop.wrapLine 100 "      " "        " s!"({bodyText.raw}) :=" ++ s!"\n  {proofText}"
  let lemSrc := s!"{lemSig}\n{eqBody}\n"
  (NonEmptyText.ofOr "def" defSrc, NonEmptyText.ofOr "@[simp] theorem" lemSrc)

/-- Render resilient candidate `(defText, simpLemmaText?)` variants in strict preference order:
    `:= rfl` → `:= by unfold <name>; rfl` → `:= by simp [<name>]` → omitted (`none`). -/
def renderPolyHelperCandidates
    (isPrivate : Bool)
    (hoistedName : NonEmptyText)
    (sortedHoles : List PolyHoleSpec)
    (baseBinders : List NonEmptyText)
    (baseNames : List NonEmptyText)
    (retTy : NonEmptyText)
    (bodyText : NonEmptyText) :
    List (NonEmptyText × Option NonEmptyText) :=
  let (defTxt, rflLem) :=
    renderPolyHelperAndLemmaWithProof isPrivate hoistedName sortedHoles baseBinders baseNames
      retTy bodyText "rfl"
  let (_, unfoldLem) :=
    renderPolyHelperAndLemmaWithProof isPrivate hoistedName sortedHoles baseBinders baseNames
      retTy bodyText s!"by unfold {hoistedName.raw}; rfl"
  let (_, simpLem) :=
    renderPolyHelperAndLemmaWithProof isPrivate hoistedName sortedHoles baseBinders baseNames
      retTy bodyText s!"by simp [{hoistedName.raw}]"
  [(defTxt, some rflLem), (defTxt, some unfoldLem), (defTxt, some simpLem), (defTxt, none)]

/-- Render a clean caller delegation expression applying only explicit term holes + base args
    (implicit `{α}`, universe `.{u}`, and instance `[inst]` holes are inferred by Lean 4), matching
    `splitPolyHolesAroundBase` order exactly. -/
def renderPolyDelegationCall (hoistedName : NonEmptyText)
    (sortedHoles : List PolyHoleSpec) (memberIdx : Nat) (baseArgs : List NonEmptyText)
    (firstBaseNames : List NonEmptyText := []) : NonEmptyText :=
  let termHoles := sortedHoles.filter (fun h => h.kind != .universeLevel)
  let (prefHoles, suffHoles) := splitPolyHolesAroundBase termHoles
  let fmtArg (h : PolyHoleSpec) (a : NonEmptyText) : NonEmptyText :=
    if h.boundVars.isEmpty then a
    else
      let rawBinders := h.boundVars.map fun slot =>
        match slot[memberIdx]? with
        | some b => b.raw
        | none =>
          match slot[0]? with
          | some bv0 =>
            match (firstBaseNames.idxOf? bv0).bind (baseArgs[·]?) with
            | some b => b.raw
            | none   => bv0.raw
          | none => "_"
      let lamBinders := rawBinders.zipIdx.map fun (m, k) =>
        if (rawBinders.drop (k + 1)).contains m || !identUsedInExprText m a.raw then "_" else m
      NonEmptyText.ofOr "_" s!"fun {String.intercalate " " lamBinders} => {a.raw}"
  let explicitArgs (hs : List PolyHoleSpec) : List NonEmptyText :=
    hs.filterMap fun h =>
      match h.visibility with
      | .explicit => (h.argTexts[memberIdx]?).map (fmtArg h)
      | _         => none
  let rawCall :=
    renderDelegationCall hoistedName (explicitArgs prefHoles ++ baseArgs ++ explicitArgs suffHoles)
  NonEmptyText.ofOr rawCall.raw (GenericSop.wrapLine 94 "" "    " rawCall.raw) rawCall.valid

/-! ### Section 4: General Lockstep AST Template Extractor (Zero Proof-Term Decompilation) -/

/-- Raw extracted hole from lockstep source-AST anti-unification, before `MetaM` dependent typing. -/
structure RawAstHole where
  paramName : NonEmptyText
  argTexts  : List NonEmptyText
  boundVars : List (List NonEmptyText)
  deriving Repr, BEq, DecidableEq

/-- Result of lockstep source-AST anti-unification across a member cluster (covering return type
    AND body simultaneously so polymorphic clusters like `DiagnosticText.parse` / `UlexText.parse`
    share a single hole `α` across return type and constructor!). -/
structure AstTemplateResult where
  templateBodyText  : NonEmptyText
  templateRetTyText : NonEmptyText
  holes             : List RawAstHole
  sharedNodes       : FiniteCount
  templateBinders   : List NonEmptyText := []
  deriving Repr, BEq, DecidableEq

/-- Extract the `idx`-th child from every `.node` in `ss` (for lockstep AST anti-unification). -/
private def extractAstChildSlice (idx : Nat) : List Lean.Syntax → Option (List Lean.Syntax)
  | [] => some []
  | .node _ _ args :: tl =>
    match args[idx]?, extractAstChildSlice idx tl with
    | some ch, some rest => some (ch :: rest)
    | _, _               => none
  | _ :: _ => none

private theorem sizeOf_extractAstChildSlice_le (idx : Nat) :
    ∀ (ss cs : List Lean.Syntax),
      extractAstChildSlice idx ss = some cs → sizeOf cs ≤ sizeOf ss
  | [], cs, h => by
    simp [extractAstChildSlice] at h; subst h; simp
  | .node _ _ args :: tl, cs, h => by
    simp only [extractAstChildSlice] at h
    cases hGet : args[idx]? with
    | none => simp [hGet] at h
    | some ch =>
      cases hTl : extractAstChildSlice idx tl with
      | none => simp [hGet, hTl] at h
      | some rest =>
        simp only [hGet, hTl, Option.some.injEq] at h
        subst h
        have hMem : ch ∈ args := by
          rcases Array.getElem?_eq_some_iff.mp hGet with ⟨hlt, heq⟩
          rw [← heq]
          exact Array.getElem_mem hlt
        have hcLt : sizeOf ch < sizeOf args := Array.sizeOf_lt_of_mem hMem
        have hTlLe := sizeOf_extractAstChildSlice_le idx tl rest hTl
        simp only [List.cons.sizeOf_spec, Syntax.node.sizeOf_spec]
        omega
  | .missing :: _, _, h | .atom .. :: _, _, h | .ident .. :: _, _, h => by
    simp [extractAstChildSlice] at h

private theorem sizeOf_extractAstChildSlice_lt (idx : Nat) (ss cs : List Lean.Syntax)
    (hne : ss ≠ []) (h : extractAstChildSlice idx ss = some cs) : sizeOf cs < sizeOf ss := by
  cases ss with
  | nil => exact absurd rfl hne
  | cons hd tl =>
    cases hd with
    | node _ _ args =>
      simp only [extractAstChildSlice] at h
      cases hGet : args[idx]? with
      | none => simp [hGet] at h
      | some ch =>
        cases hTl : extractAstChildSlice idx tl with
        | none => simp [hGet, hTl] at h
        | some rest =>
          simp only [hGet, hTl, Option.some.injEq] at h
          subst h
          have hMem : ch ∈ args := by
            rcases Array.getElem?_eq_some_iff.mp hGet with ⟨hlt, heq⟩
            rw [← heq]
            exact Array.getElem_mem hlt
          have hcLt : sizeOf ch < sizeOf args := Array.sizeOf_lt_of_mem hMem
          have hTlLe := sizeOf_extractAstChildSlice_le idx tl rest hTl
          simp only [List.cons.sizeOf_spec, Syntax.node.sizeOf_spec]
          omega
    | missing => simp [extractAstChildSlice] at h
    | atom _ _ => simp [extractAstChildSlice] at h
    | ident _ _ _ _ => simp [extractAstChildSlice] at h

private def extractAstChildSliceLt (idx : Nat) (ss : List Lean.Syntax) (hne : ss ≠ []) :
    Option { cs : List Lean.Syntax // sizeOf cs < sizeOf ss } :=
  match h : extractAstChildSlice idx ss with
  | none    => none
  | some cs => some ⟨cs, sizeOf_extractAstChildSlice_lt idx ss cs hne h⟩

private inductive AstSlotPolicy where
  | expr
  | exprList
  | structural
  | doSeqList
  | pattern
  | mustMatch
  deriving Repr, BEq, DecidableEq

/-- Nodes treated as atomic leaves during lockstep AST templating (never split into sub-holes). -/
private def isAtomicAstNode (k : Lean.SyntaxNodeKind) : Bool :=
  k == numLitKind || k == strLitKind || k == charLitKind || k == scientificLitKind ||
  k == interpolatedStrKind || k == interpolatedStrLitKind || k == `termS!_ ||
  k == ``Lean.Parser.Term.byTactic || k == ``Lean.Parser.Term.hole ||
  k == ``Lean.Parser.Term.explicit || k == ``Lean.Parser.Term.proj ||
  k == ``Lean.Parser.Term.quotedName || k == ``Lean.Parser.Term.doubleQuotedName ||
  k == ``Lean.Parser.Term.typeSpec

/-- Nodes that must never be abstracted directly as a standalone parameter hole (e.g., dot-idents
    `.ok` / `.error` without expected type, match arm wrappers, let/have/if control blocks,
    tactic proofs). -/
private def isNeverAbstractAstNode (k : Lean.SyntaxNodeKind) : Bool :=
  k == ``Lean.Parser.Term.dotIdent || k == `null ||
  k == ``Lean.Parser.Command.declValEqns || k == ``Lean.Parser.Term.matchAltsWhereDecls ||
  k == ``Lean.Parser.Term.matchAlts || k == ``Lean.Parser.Term.matchAlt ||
  k == ``Lean.Parser.Term.matchDiscr || k == ``Lean.Parser.Term.letConfig ||
  k == ``Lean.Parser.Term.letDecl || k == ``Lean.Parser.Term.letIdDecl ||
  k == ``Lean.Parser.Term.letPatDecl || k == ``Lean.Parser.Term.letRecDecl ||
  k == ``Lean.Parser.Term.letrec || k == ``Lean.Parser.Term.letId ||
  k == ``Lean.Parser.Term.basicFun || k == ``Lean.Parser.Term.have ||
  k == ``Lean.Parser.Term.let || k == `termIfThenElse || k == `termDepIfThenElse ||
  k == `termIfLet || k == ``Lean.Parser.Term.match || k == ``Lean.Parser.Term.byTactic ||
  k == ``Lean.Parser.Term.doSeq || k == ``Lean.Parser.Term.doSeqIndent ||
  k == ``Lean.Parser.Term.doSeqBracketed || k == ``Lean.Parser.Term.doSeqItem ||
  k == ``Lean.Parser.Term.doExpr || k == ``Lean.Parser.Term.doLet ||
  k == ``Lean.Parser.Term.doHave || k == ``Lean.Parser.Term.doLetRec ||
  k == ``Lean.Parser.Term.doIdDecl || k == ``Lean.Parser.Term.doPatDecl ||
  k == ``Lean.Parser.Term.doLetArrow || k == ``Lean.Parser.Term.doMatch ||
  k == ``Lean.Parser.Term.doIf || k == ``Lean.Parser.Term.doIfProp ||
  k == ``Lean.Parser.Term.doIfLet ||
  k == ``Lean.Parser.Term.structInstFields || k == ``Lean.Parser.Term.structInstField ||
  k == ``Lean.Parser.Term.structInstLVal || k == ``Lean.Parser.Term.structInstFieldDef ||
  k == ``Lean.Parser.Term.optEllipsis || k == ``Lean.Parser.Term.namedArgument ||
  k == ``Lean.binderIdent || k == ``Lean.Parser.Term.typeSpec

private def astSlotPolicy (k : Lean.SyntaxNodeKind) (i arity : Nat) (inExprList : Bool) :
    AstSlotPolicy :=
  if k == `null then
    if inExprList then .expr else .structural
  else if k == ``Lean.Parser.Term.match then
    if i == 1 || i == 2 then .mustMatch
    else if i == 3 || i == 5 then .structural
    else .expr
  else if k == ``Lean.Parser.Term.matchAlts || k == ``Lean.Parser.Command.declValEqns ||
      k == ``Lean.Parser.Term.matchAltsWhereDecls then .structural
  else if k == ``Lean.Parser.Term.matchAlt then
    if i == 1 then .pattern else if i == 3 then .expr else .structural
  else if k == ``Lean.Parser.Term.matchDiscr then
    if i == 0 then .mustMatch else .expr
  else if k == `termDepIfThenElse then
    if i == 1 then .pattern else .expr
  else if k == `termIfLet then
    if i == 2 then .pattern else if i == 4 || i == 6 || i == 8 then .expr else .structural
  else if k == ``Lean.Parser.Term.let || k == ``Lean.Parser.Term.have then
    if i == 1 || i == 2 then .structural else .expr
  else if k == ``Lean.Parser.Term.letrec then
    if i == 3 then .expr else .structural
  else if k == ``Lean.Parser.Term.letRecDecls || k == ``Lean.Parser.Term.letDecl then .structural
  else if k == ``Lean.Parser.Term.letRecDecl then
    if i == 2 then .structural else .mustMatch
  else if k == ``Lean.Parser.Term.letIdDecl then
    if i == 0 || i == 1 then .pattern else if i == 2 then .structural else .expr
  else if k == ``Lean.Parser.Term.letPatDecl then
    if i == 0 then .pattern else if i == 4 then .expr else .mustMatch
  else if k == ``Lean.Parser.Term.typeSpec then
    if i == 1 then .expr else .mustMatch
  else if k == ``Lean.Parser.Term.fun then
    if i == 1 then .structural else .expr
  else if k == ``Lean.Parser.Term.basicFun then
    if i == 0 then .pattern else if i + 1 == arity then .expr else .mustMatch
  else if (k == ``Lean.Parser.Term.doSeqIndent && i == 0) ||
      (k == ``Lean.Parser.Term.doSeqBracketed && i == 1) then .doSeqList
  else if k == ``Lean.Parser.Term.do || k == ``Lean.Parser.Term.doSeq ||
      k == ``Lean.Parser.Term.doSeqIndent || k == ``Lean.Parser.Term.doSeqBracketed ||
      k == ``Lean.Parser.Term.doSeqItem || k == ``Lean.Parser.Term.doLet ||
      k == ``Lean.Parser.Term.doHave || k == ``Lean.Parser.Term.doLetRec ||
      k == ``Lean.Parser.Term.doLetArrow || k == ``Lean.Parser.Term.doMatch ||
      k == ``Lean.Parser.Term.doIf then .structural
  else if k == ``Lean.Parser.Term.doIfProp then
    if i == 0 then .pattern else .expr
  else if k == ``Lean.Parser.Term.doIfLet then
    if i == 1 then .pattern else .structural
  else if k == ``Lean.Parser.Term.doExpr then .expr
  else if k == ``Lean.Parser.Term.doIdDecl then
    match i with
    | 0 => .pattern
    | 1 => .structural
    | _ => if i + 1 == arity then .expr else .mustMatch
  else if k == ``Lean.Parser.Term.doPatDecl then
    if i == 0 then .pattern else if i == 3 then .expr else .mustMatch
  else if k == ``Lean.Parser.Term.structInst then
    if i == 2 then .structural else if i == 1 || i == 3 || i == 4 then .mustMatch else .expr
  else if k == ``Lean.Parser.Term.structInstFields || k == ``Lean.Parser.Term.structInstField then
    if k == ``Lean.Parser.Term.structInstField && i == 0 then .mustMatch else .structural
  else if k == ``Lean.Parser.Term.structInstFieldDef then
    if i == 2 then .expr else .mustMatch
  else if k == ``Lean.Parser.Term.namedArgument then
    if i == 1 then .mustMatch else .expr
  else if k == ``Lean.Parser.Term.app then
    if i == 1 then .exprList else .expr
  else if k == ``Lean.Parser.Term.anonymousCtor || k == `«term[_]» ||
      k == `«term#[_,]» || k == ``Lean.Parser.Term.tuple ||
      k == ``Lean.Parser.Term.paren then
    if i == 1 then .exprList else .expr
  else if k == ``Lean.Parser.Term.dotIdent then .mustMatch
  else .expr

/-- Resolve `hd` to its innermost (largest) slot index in outermost-to-innermost `scopes`. -/
def resolveScopeSlot? (scopes : List (List NonEmptyText)) (j : Nat) (hd : String) :
    Option Nat :=
  scopes.zipIdx.foldl (init := none) fun best (slot, idx) =>
    if (slot[j]?.map (·.raw)) == some hd then some idx else best

/-- α-normalize a hole's per-member argument texts by replacing each captured binder head token
    with its positional slot index `#k` via `resolveScopeSlot?` (Baumgartner et al. 2017 linear
    store), preserving dot-projected field names verbatim. -/
def alphaNormHoleKey (bvars : List (List NonEmptyText)) (texts : List String) : List String :=
  if bvars.isEmpty then texts
  else
    texts.zipIdx.map fun (text, j) =>
      foldIdentRuns text ""
        (fun cur dots out =>
          if dots != 1 && !cur.isEmpty then
            match resolveScopeSlot? bvars j cur with
            | some k => out ++ s!"#{k}"
            | none   => out ++ cur
          else out ++ cur)
        (fun c out => out.push c)

/-- Kernel theorem: holes without captured binders have identity α-normalization keys. -/
theorem alphaNormHoleKey_empty (texts : List String) :
    alphaNormHoleKey [] texts = texts := rfl

/-- Reuse an existing `RawAstHole` when the α-normalized argument tuple and captured binder arity
    match, or allocate a fresh `p{holes.length}` respecting `maxPolyHoleArity` (`10`). -/
private def internAstHole (texts : List String) (holes : List RawAstHole)
    (bvars : List (List NonEmptyText)) :
    Except PolyHoistSkipReason (NonEmptyText × List RawAstHole) :=
  if texts.any (·.isEmpty) then .error .missingBodyOrSig
  else
    let wrapped := texts.map (NonEmptyText.ofOr "0")
    let key := alphaNormHoleKey bvars texts
    match holes.find? (fun h =>
        h.boundVars.length == bvars.length &&
        alphaNormHoleKey h.boundVars (h.argTexts.map (·.raw)) == key) with
    | some existing => .ok (existing.paramName, holes)
    | none =>
      if holes.length ≥ maxPolyHoleArity then .error .arityExceeded
      else
        let pName := NonEmptyText.ofOr "p" s!"p{holes.length}"
        let hole : RawAstHole := { paramName := pName, argTexts := wrapped, boundVars := bvars }
        .ok (pName, holes ++ [hole])

/-- Apply disjoint byte-range replacements inside `[rootStart, rootEnd)` of `src`, preserving all
    untouched bytes verbatim (whitespace, indentation, comments, tactics, dot-notation). -/
private def applyAstByteEdits (src : SourceBytes) (rootStart rootEnd : Nat)
    (edits : List (Nat × Nat × String)) : String :=
  let sorted := edits.mergeSort fun a b => a.1 < b.1 || (a.1 == b.1 && a.2.1 ≤ b.2.1)
  let (acc, cursor) := sorted.foldl (init := ("", rootStart)) fun (out, pos) (s, e, repl) =>
    if s < pos || e < s || e > rootEnd then (out, pos)
    else (out ++ sliceSourceUtf8 src pos s ++ repl, e)
  (acc ++ sliceSourceUtf8 src cursor rootEnd).trimAscii.toString

/-- Collect identifier head names in expression positions of `stx`, skipping dot-identifiers,
    projection field names, named-argument labels, and plain literals. -/
private def collectExprIdentHeads (stx : Lean.Syntax) : List String :=
  match stx with
  | .ident _ _ nm _ => if nm.isAnonymous then [] else [nm.getRoot.toString]
  | .node _ k args =>
    let go (idx : Nat) :=
      match args.attach[idx]? with
      | some ⟨a, _⟩ => collectExprIdentHeads a
      | none => []
    if k == ``Lean.Parser.Term.dotIdent then []
    else if k == ``Lean.Parser.Term.proj then go 0
    else if k == ``Lean.Parser.Term.namedArgument then go 3
    else if k == ``Lean.Parser.Term.structInstField then
      match (args[1]? : Option Lean.Syntax) with
      | some a => if a.getArgs.isEmpty then go 0 else go 1
      | none => go 0
    else (args.attach.toList.map fun ⟨a, _⟩ => collectExprIdentHeads a).flatten
  | _ => []
termination_by sizeOf stx
decreasing_by
  all_goals
    have := Array.sizeOf_lt_of_mem ‹_›
    simp_wf
    omega

/-- Collect all outermost-to-innermost captured binder scope slots referenced by any cluster
    member in `stxs`, resolving each identifier head to its innermost binding in `scopes`.
    Returns `none` (fail-closed) if any captured slot is shadowed in member 0. -/
def collectCapturedScopeSlots (stxs : List Lean.Syntax)
    (scopes : List (List NonEmptyText)) : Option (List (List NonEmptyText)) :=
  if scopes.isEmpty then some []
  else
    let usedIdxs : List Nat :=
      stxs.zipIdx.flatMap fun (stx, j) =>
        (collectExprIdentHeads stx).filterMap (resolveScopeSlot? scopes j)
    let kept : List (List NonEmptyText × Nat) :=
      scopes.zipIdx.filter fun (_, idx) => usedIdxs.contains idx
    if kept.all fun (slot, idx) =>
        match slot[0]? with
        | some nm0 => resolveScopeSlot? scopes 0 nm0.raw == some idx
        | none     => false then
      some (kept.map (·.1))
    else none

/-- Kernel theorem: empty binder scope captures zero slots. -/
theorem collectCapturedScopeSlots_empty (stxs : List Lean.Syntax) :
    collectCapturedScopeSlots stxs [] = some [] := rfl

/-- Kernel theorem: every captured slot returned by `collectCapturedScopeSlots` comes from
    `scopes` (no fabricated binder slots). -/
theorem collectCapturedScopeSlots_subset (stxs : List Lean.Syntax)
    (scopes caps : List (List NonEmptyText))
    (h : collectCapturedScopeSlots stxs scopes = some caps) :
    ∀ slot ∈ caps, slot ∈ scopes := by
  unfold collectCapturedScopeSlots at h
  split at h
  · injection h with hNil
    subst hNil
    intro _ hMem
    cases hMem
  · dsimp only at h
    split at h
    · injection h with hEq
      subst hEq
      intro slot hMem
      rcases List.mem_map.mp hMem with ⟨⟨s, idx⟩, hKept, rfl⟩
      have hZ := List.mem_zipIdx (List.mem_filter.mp hKept).1
      exact hZ.2.2 ▸ List.getElem_mem (by omega)
    · cases h

/-- Collect locally bound variable names from any Lean 4 binder, pattern, `let`/`have`/`do`
    declaration, or `if h :`/`if let` binding form. When `allIdents` is `false` on `letIdDecl`,
    returns its local parameter binders (`args[1]`); when `true`, returns the bound name. -/
private def binderPatternNames (stx : Lean.Syntax) (allIdents : Bool) : List NonEmptyText :=
  match stx with
  | .ident _ _ nm _ =>
    let s := nm.toString
    let ignoreIdent := s.isEmpty || s == "_" ||
      (!allIdents && (s.front.isUpper || ["true", "false", "none", "nil", "zero"].contains s))
    if nm.isAtomic && !ignoreIdent then [NonEmptyText.ofOr "x" s] else []
  | .node _ k args =>
    let go (idx : Nat) (b : Bool) :=
      match args.attach[idx]? with
      | some ⟨a, _⟩ => binderPatternNames a b
      | none => []
    let all (b : Bool) := (args.attach.toList.map fun ⟨a, _⟩ => binderPatternNames a b).flatten
    if k == ``Lean.Parser.Term.letId then
      match (args[0]? : Option Lean.Syntax) with
      | some (.node _ `hygieneInfo _) => [NonEmptyText.ofLiteral "this"]
      | _ => go 0 true
    else if k == ``Lean.Parser.Term.letIdDecl then go (if allIdents then 0 else 1) true
    else if k == ``Lean.Parser.Term.app then if allIdents then all true else go 1 false
    else if k == ``Lean.Parser.Term.typeAscription then go 1 allIdents
    else if [``Lean.Parser.Term.explicitBinder, ``Lean.Parser.Term.implicitBinder,
        ``Lean.Parser.Term.strictImplicitBinder, ``Lean.Parser.Term.instBinder,
        ``Lean.Parser.Term.doLetRec, ``Lean.Parser.Term.letrec,
        `termDepIfThenElse].contains k then go 1 true
    else if k == ``Lean.Parser.Term.matchAlt || k == ``Lean.Parser.Term.doIfLet then go 1 false
    else if k == ``Lean.Parser.Term.doIf then go 1 false
    else if k == ``Lean.Parser.Term.doIfProp then go 0 true
    else if k == ``Lean.Parser.Term.namedPattern then go 0 true ++ go 2 false
    else if [``Lean.Parser.Term.basicFun, ``Lean.Parser.Term.letEqnsDecl,
        ``Lean.Parser.Term.doIdDecl, ``Lean.Parser.Term.doSeqItem].contains k then go 0 true
    else if k == ``Lean.Parser.Term.letPatDecl || k == ``Lean.Parser.Term.doPatDecl then
      go 0 false
    else if [``Lean.Parser.Term.let, ``Lean.Parser.Term.have,
        ``Lean.Parser.Term.letRecDecl, ``Lean.Parser.Term.doHave].contains k then go 2 true
    else if k == `termIfLet then go 2 false
    else if k == ``Lean.Parser.Term.doLet || k == ``Lean.Parser.Term.doLetArrow then go 3 true
    else if [``Lean.Parser.Term.letDecl, ``Lean.Parser.Term.letRecDecls,
        ``Lean.binderIdent, `null, ``Lean.Parser.Term.tuple,
        ``Lean.Parser.Term.anonymousCtor, ``Lean.Parser.Term.paren,
        `«term[_]», `«term_::_», `«term_+_»].contains k then
      all (allIdents || k == ``Lean.binderIdent)
    else []
  | _ => []
termination_by sizeOf stx
decreasing_by
  all_goals
    have := Array.sizeOf_lt_of_mem ‹_›
    simp_wf
    omega

/-- Transpose equal-length per-member binder lists into parallel scope slots (fail-closed). -/
private def transposeBinderSlots (perMember : List (List NonEmptyText)) :
    Option (List (List NonEmptyText)) :=
  match perMember with
  | [] => some []
  | ns0 :: rest =>
    if rest.all (·.length == ns0.length) then
      some ((List.range ns0.length).map fun k => perMember.filterMap (·[k]?))
    else none

/-- True iff `stx` contains a `by` tactic block (never abstracted as a hole — zero proof-term
    decompilation). -/
def containsByTacticAst (stx : Lean.Syntax) : Bool :=
  match stx with
  | .node _ k args =>
    k == ``Lean.Parser.Term.byTactic || args.attach.any fun ⟨a, _⟩ => containsByTacticAst a
  | _ => false
termination_by sizeOf stx
decreasing_by
  have := Array.sizeOf_lt_of_mem ‹_›
  simp_wf
  omega

/-- Kernel theorem: every `by` tactic block is unconditionally detected and kept fail-closed. -/
theorem containsByTacticAst_byTactic (info : SourceInfo) (args : Array Lean.Syntax) :
    containsByTacticAst (.node info ``Lean.Parser.Term.byTactic args) = true := by
  simp [containsByTacticAst]

/-- Abstract a differing AST site into a `RawAstHole`, taking the union of captured scope slots
    across all members and rejecting shadowed captures, tactic blocks, and arity overflow. -/
private def tryAbstractAstHole (src0 : SourceBytes) (stxs : List Lean.Syntax)
    (texts : List String) (holes : List RawAstHole) (localScopes : List (List NonEmptyText))
    (canAbstractHere : Bool) :
    Except PolyHoistSkipReason (List (Nat × Nat × String) × List RawAstHole × Nat) :=
  match stxs with
  | [] => .error .insufficientMembers
  | first :: _ =>
    if !canAbstractHere then .error .nonPatternHoleApp
    else if stxs.any containsByTacticAst then .error .nonPatternHoleApp
    else
      let okNodes := stxs.all fun
        | .node _ k _ => !isNeverAbstractAstNode k
        | .ident ..   => true
        | .missing    => false
        | .atom ..    => false
      if !okNodes then .error .nonPatternHoleApp
      else
        match first.getPos?, first.getTailPos? with
        | some p, some q =>
          if p.byteIdx < q.byteIdx && q.byteIdx ≤ src0.raw.size then
            match collectCapturedScopeSlots stxs localScopes with
            | none => .error .nonPatternHoleApp
            | some capturedSlots =>
              let firstCaptured := capturedSlots.filterMap (·[0]?)
              if firstCaptured.length != capturedSlots.length then .error .nonPatternHoleApp
              else
                match internAstHole texts holes capturedSlots with
                | .error e => .error e
                | .ok (pName, hs') =>
                  let repl :=
                    if firstCaptured.isEmpty then pName.raw
                    else s!"({pName.raw} {String.intercalate " " (firstCaptured.map (·.raw))})"
                  .ok ([(p.byteIdx, q.byteIdx, repl)], hs', 0)
          else .error .anchorBuildFailed
        | _, _ => .error .anchorBuildFailed

/-- General lockstep recursive AST anti-unifier over ANY `Lean.Syntax.node kind args`.
    Tracks parallel per-member local binder scope slots across all Lean 4 binding forms
    (`fun`, `match`, `let`, `have`, `let rec`, `do`, `if h :`, `if let`) for α-equivalence. -/
private def astAntiUnifyGoMulti (srcs : List SourceBytes) (stxs : List Lean.Syntax)
    (holes : List RawAstHole) (localScopes : List (List NonEmptyText))
    (canAbstractHere : Bool) (inExprList : Bool)
    (memberParams : List (List (NonEmptyText × Bool)) := [])
    (allowHoles : Bool := true) (inDoSeq : Bool := false) :
    Except PolyHoistSkipReason (List (Nat × Nat × String) × List RawAstHole × Nat) :=
  match srcs, stxs with
  | _, [] => .error .insufficientMembers
  | [], _ => .error .insufficientMembers
  | src0 :: _, first :: rest =>
    let texts := (srcs.zip stxs).map fun (s, stx) => syntaxText s stx
    match texts with
    | [] => .error .insufficientMembers
    | t0 :: tRest =>
      let bareProj0 :=
        match memberParams with
        | ps0 :: _ => ps0.any fun (p, b) => b && t0.startsWith (p.raw ++ ".")
        | [] => false
      let splitHeadSuffix (t : String) : String × String :=
        match t.splitOn "." with
        | [] => ("", "")
        | hd :: tl => (hd, if tl.isEmpty then "" else "." ++ String.intercalate "." tl)
      let scopeMatch :=
        match texts.zipIdx.mapM fun (t, j) =>
          let (hd, suf) := splitHeadSuffix t
          if hd.isEmpty then none
          else
            let bare :=
              match memberParams[j]? with
              | some ps => ps.any fun (p, b) => b && p.raw == hd && !suf.isEmpty
              | none => false
            if bare then none
            else (resolveScopeSlot? localScopes j hd).map (·, suf) with
        | some ((idx0, suf0) :: sRest) => sRest.all fun (idx, suf) => idx == idx0 && suf == suf0
        | _ => false
      let scopeAligned :=
        localScopes.isEmpty ||
        (collectExprIdentHeads first).all fun hd =>
          let s0 := resolveScopeSlot? localScopes 0 hd
          (List.range texts.length).all fun j =>
            resolveScopeSlot? localScopes j hd == s0
      let alphaMatch :=
        match memberParams with
        | ps0 :: _ =>
          (List.range ps0.length).any fun k =>
            match (memberParams.zip texts).mapM (fun (ps, t) =>
              match ps[k]? with
              | some (p, b) =>
                if t == p.raw then some ""
                else if !b && t.startsWith (p.raw ++ ".") then some (t.drop p.raw.length).toString
                else none
              | none => none) with
            | some (s0 :: sr) => sr.all (· == s0)
            | _ => false
        | [] => false
      let isEmptyOk :=
        t0.isEmpty == false || first.isMissing ||
        (match first with
        | .node _ `null args => args.isEmpty
        | _ => false)
      let allIdentsMatch :=
        scopeMatch || alphaMatch ||
        (!allowHoles &&
          (match first with | .ident .. => true | _ => false) &&
          rest.all fun | .ident .. => true | _ => false)
      if allIdentsMatch || (!bareProj0 && scopeAligned && tRest.all (· == t0) && isEmptyOk) then
        .ok ([], holes, countCstNodes first)
      else
        let atomMatch :=
          match first with
          | .atom _ av => rest.all fun | .atom _ v => v == av | _ => false
          | _          => false
        if atomMatch then
          .ok ([], holes, 1)
        else
          let childRes :
              Except PolyHoistSkipReason (List (Nat × Nat × String) × List RawAstHole × Nat) :=
            match hFirst : first with
            | .node info k0 a0 =>
              if isAtomicAstNode k0 && k0 != ``Lean.Parser.Term.typeSpec then
                .error .nonPatternHoleApp
              else
                let allSameNode :=
                  rest.all fun
                    | .node _ k a => k == k0 && a.size == a0.size
                    | _           => false
                if !allSameNode then .error .nonPatternHoleApp
                else
                  let arity := a0.size
                  let allNodes := Syntax.node info k0 a0 :: rest
                  let bindIdxs :=
                    if [``Lean.Parser.Term.basicFun, ``Lean.Parser.Term.matchAlt,
                        ``Lean.Parser.Term.letrec, ``Lean.Parser.Term.doLetRec,
                        ``Lean.Parser.Term.letId].contains k0 then
                      [0, 1, 2, 3]
                    else if k0 == ``Lean.Parser.Term.let || k0 == ``Lean.Parser.Term.have then [4]
                    else if k0 == ``Lean.Parser.Term.letIdDecl then [1, 4]
                    else if [``Lean.Parser.Term.letPatDecl, ``Lean.Parser.Term.doIdDecl,
                        ``Lean.Parser.Term.doPatDecl].contains k0 then [0]
                    else if k0 == `termDepIfThenElse then [1, 5, 7]
                    else if k0 == `termIfLet then [2, 6]
                    else if k0 == ``Lean.Parser.Term.doIf then
                      match (a0[1]? : Option Lean.Syntax) with
                      | some (.node _ ``Lean.Parser.Term.doIfProp _) => [3, 5]
                      | _ => [3]
                    else []
                  match (if bindIdxs.isEmpty then some []
                      else transposeBinderSlots (allNodes.map (binderPatternNames · false))) with
                  | none => .error .nonPatternHoleApp
                  | some nodeSlots =>
                    let folded := (List.range arity).foldl
                      (init := Except.ok (ε := PolyHoistSkipReason)
                        (([] : List (Nat × Nat × String)), holes, 0, localScopes))
                      fun acc i =>
                      acc.bind fun (editsAcc, hs, sharedAcc, curScopes) =>
                        match extractAstChildSliceLt i allNodes (by simp) with
                        | none => .error .nonPatternHoleApp
                        | some ⟨colStxs, _hColLt⟩ =>
                          let childScopes :=
                            if bindIdxs.contains i then curScopes ++ nodeSlots else curScopes
                          match astSlotPolicy k0 i arity inExprList with
                          | .mustMatch =>
                            let colTexts := (srcs.zip colStxs).map fun (s, s') => syntaxText s s'
                            match colTexts with
                            | [] => .error .missingBodyOrSig
                            | ct0 :: ctRest =>
                              let colAtoms :=
                                match colStxs with
                                | .atom _ av :: _ =>
                                  colStxs.all fun | .atom _ v => v == av | _ => false
                                | _ => false
                              let colEmpty :=
                                match colStxs with
                                | .missing :: _ => colStxs.all (·.isMissing)
                                | .node _ `null as :: _ =>
                                  as.isEmpty && colStxs.all fun
                                    | .node _ `null bs => bs.isEmpty
                                    | _                => false
                                | _ => false
                              if colAtoms || colEmpty ||
                                  (!ct0.isEmpty && ctRest.all (· == ct0)) then
                                let colSh :=
                                  match colStxs with | c0 :: _ => countCstNodes c0 | [] => 0
                                .ok (editsAcc, hs, sharedAcc + colSh, curScopes)
                              else .error .nonPatternHoleApp
                          | pol =>
                            (astAntiUnifyGoMulti srcs colStxs hs childScopes
                                (pol == .expr && allowHoles) (pol == .exprList) memberParams
                                (allowHoles && pol != .pattern) (pol == .doSeqList)).bind
                              fun (ce, hs', cs) =>
                              match (if k0 == `null && inDoSeq then
                                  (transposeBinderSlots
                                    (colStxs.map (binderPatternNames · true))).map
                                      (curScopes ++ ·)
                                else some curScopes) with
                              | some ns => .ok (editsAcc ++ ce, hs', sharedAcc + cs, ns)
                              | none    => .error .nonPatternHoleApp
                    folded.map fun (es, hs', sh, _) => (es, hs', sh + 1)
            | _ => .error .nonPatternHoleApp
          match childRes with
          | .ok r    => .ok r
          | .error _ =>
            tryAbstractAstHole src0 stxs texts holes localScopes (canAbstractHere && allowHoles)
termination_by sizeOf stxs
decreasing_by
  simpa [hFirst, allNodes] using _hColLt

/-- Extract a unified polymorphic AST template across BOTH member return-type syntaxes AND body
    syntaxes simultaneously (sharing a single hole `pᵢ` whenever the same type/constructor/value
    tuple differs in both positions, e.g. `DiagnosticText` in return type AND `DiagnosticText.mk`
    in body). Returns explicit `PolyHoistSkipReason` on any refusal. -/
def extractAstTemplateMulti
    (pairs : List (SourceBytes × Lean.Syntax × Option Lean.Syntax))
    (memberSigs : List Lean.Syntax := []) :
    Except PolyHoistSkipReason AstTemplateResult :=
  match pairs with
  | [] | [_] => .error .insufficientMembers
  | (src0, body0, ret0?) :: _ =>
    let srcs := pairs.map (·.1)
    let bodies := pairs.map (·.2.1)
    -- Step 0: anti-unify explicit base binder types when `memberSigs` is supplied.
    let rawNames : List (List NonEmptyText) := (srcs.zip memberSigs).map fun (s, sg) => (extractBinderParams s sg).2
    let sigCols : List (List Lean.Syntax) := memberSigs.map fun sg => (sigBinderList sg).filterMap fun
      | .node _ ``Lean.Parser.Term.explicitBinder args => (args[2]? : Option Lean.Syntax).bind (·.getArgs[1]?)
      | _ => none
    let (tmplBinders, holesAfterBinders, bareFlags) : List NonEmptyText × List RawAstHole × List Bool :=
      match sigCols, rawNames with
      | c0 :: _, n0 :: _ =>
        if memberSigs.length == pairs.length && sigCols.all (·.length == c0.length) && n0.length == c0.length then
          (List.range c0.length).foldl (init := ([], [], [])) fun (bs, hs, bf) k =>
            match sigCols.mapM (·[k]?), c0[k]?, n0[k]? with
            | some col, some ty0, some nm0 => match ty0.getPos?, ty0.getTailPos?, astAntiUnifyGoMulti srcs col hs [] true false with
              | some tp, some tq, .ok (es, hs', _) =>
                let gt := applyAstByteEdits src0 tp.byteIdx tq.byteIdx es
                (bs ++ [NonEmptyText.ofOr "_" s!"({nm0.raw} : {gt})"], hs', bf ++ [hs'.any (·.paramName.raw == gt)])
              | _, _, _ => (bs, hs, bf)
            | _, _, _ => (bs, hs, bf)
        else ([], [], [])
      | _, _ => ([], [], [])
    let memberParams := rawNames.map fun ns => ns.zip bareFlags
    let initScopes := match transposeBinderSlots rawNames with | some s => s | none => []
    -- Step 1: anti-unify return types first when every member provides an explicit typeSpec.
    let retStep : Except PolyHoistSkipReason (String × List RawAstHole × Nat) :=
      match ret0?, pairs.mapM (·.2.2) with
      | some r0, some rets =>
        match r0.getPos?, r0.getTailPos? with
        | some rp0, some rq0 =>
          if rp0.byteIdx ≥ rq0.byteIdx || rq0.byteIdx > src0.raw.size then
            .ok (syntaxText src0 r0, holesAfterBinders, 0)
          else
            match astAntiUnifyGoMulti srcs rets holesAfterBinders [] true false with
            | .ok (rEdits, rHoles, rShared) =>
              .ok (applyAstByteEdits src0 rp0.byteIdx rq0.byteIdx rEdits, rHoles, rShared)
            | .error e =>
              -- Return type differed in an un-abstractable way: refuse cleanly.
              .error e
        | _, _ => .ok (syntaxText src0 r0, holesAfterBinders, 0)
      | _, _ => .error .missingBodyOrSig
    match retStep with
    | .error e => .error e
    | .ok (tmplRetTy, holesAfterRet, retShared) =>
      match body0.getPos?, body0.getTailPos? with
      | some p0, some q0 =>
        if p0.byteIdx ≥ q0.byteIdx || q0.byteIdx > src0.raw.size then .error .anchorBuildFailed
        else
          match astAntiUnifyGoMulti srcs bodies holesAfterRet
              initScopes true false memberParams with
          | .error e => .error e
          | .ok (bEdits, finalHoles, bodyShared) =>
            let totalShared := retShared + bodyShared
            if totalShared < 2 then .error .noStrictShrink
            else
              let tmplBody := applyAstByteEdits src0 p0.byteIdx q0.byteIdx bEdits
              if finalHoles.any (fun h => h.paramName.raw == tmplBody.trimAscii.toString) then
                .error .noStrictShrink
              else
                match NonEmptyText.parse tmplBody, NonEmptyText.parse tmplRetTy with
                | .ok bodyNe, .ok retNe =>
                  .ok {
                    templateBodyText  := bodyNe
                    templateRetTyText := retNe
                    holes             := finalHoles
                    sharedNodes       := FiniteCount.saturate totalShared
                    templateBinders   := tmplBinders
                  }
                | _, _ => .error .missingBodyOrSig
      | _, _ => .error .anchorBuildFailed

/-- Extract the underlying type syntax child from a `declSig`/`optDeclSig`'s `typeSpec`. -/
def extractTypeSpecSyntax? (sig : Lean.Syntax) : Option Lean.Syntax :=
  match sigTypeSpec? sig with
  | some (.node _ `Lean.Parser.Term.typeSpec args) => args[1]?
  | _ => none

/-- Extract RHS from `declValSimple` (`false`) or `declValEqns` (`true`, ≥ 2 arms, non-empty span). -/
def declValBodyOrEqns? (val : Lean.Syntax) : Option (Lean.Syntax × Bool) :=
  match declValSimpleRhs? val with
  | some rhs => some (rhs, false)
  | none => match val with
    | .node _ ``Lean.Parser.Command.declValEqns #[.node _ _ mArgs] =>
      match (mArgs[0]? : Option Lean.Syntax), val.getPos?, val.getTailPos? with
      | some (.node _ ``Lean.Parser.Term.matchAlts #[.node _ `null arms]), some p, some q =>
        if arms.size ≥ 2 && p.byteIdx < q.byteIdx then some (val, true) else none
      | _, _, _ => none
    | _ => none

/-- True iff `stx` is a function arrow (`A → B` or `(x : A) → B`). -/
def isArrowTypeSyntax (stx : Lean.Syntax) : Bool :=
  stx.getKind == ``Lean.Parser.Term.arrow || stx.getKind == ``Lean.Parser.Term.depArrow

/-- Sum CST nodes of `declValSimple` RHSs or `declValEqns` bodies for `names` in `cmds`. -/
def sumNamespacedCstNodesWithEqns (cmds : List ParsedCommand) (names : List String) (nsPrefix : Name) : Nat :=
  (collectCommandsWithNamespace cmds).foldl (init := 0) fun acc (tc, _, fullNm) =>
    if names.any fun wn => fullNm.toString == wn || (!nsPrefix.isAnonymous && fullNm == nsPrefix ++ wn.toName) then
      match (commandSigAndVal? tc.stx).bind (fun (_, val) => declValBodyOrEqns? val) with
      | some (r, _) => acc + countCstNodes r
      | none => acc
    else acc

/-- Pure structural AST skeleton key grouping declarations with identical outer shape (allowing
    identifiers, constructors, and literals to differ) for discovering polymorphic multi-declaration
    clusters beyond mono-typed `DedupeIR`. -/
def computeAstSkeletonKey (stx : Lean.Syntax) (maxDepth : Nat := 6) : String :=
  let rec go (s : Lean.Syntax) (d : Nat) : String :=
    if d == 0 then "_"
    else
      match s with
      | .missing => "∅"
      | .atom _ v => v
      | .ident .. => "I"
      | .node _ k args =>
        if isAtomicAstNode k then s!"A({k})"
        else
          let kids := args.attach.toList.map fun ⟨a, _⟩ => go a (d - 1)
          s!"({k.toString}:{String.intercalate "," kids})"
  go stx maxDepth

/-- Compute deterministic stem name for a polymorphic cluster, delegating directly to the single
    authoritative `Hoist.resolveHoistName` (zero `_1`/`_2` collision suffixes ever). -/
def resolvePolyHoistName (memberNames : List String) (skeleton : LggSkeleton)
    (existingNames : List String) : HoistNamingOutcome :=
  resolveHoistName memberNames skeleton existingNames

/-- Kernel theorem: `resolvePolyHoistName` never emits a trailing numeric suffix (`_1`, `_2`, ...)
    and never collides with `existingNames`. -/
theorem resolvePolyHoistName_no_numeric_suffix_and_fresh
    (memberNames : List String) (skeleton : LggSkeleton) (existingNames : List String)
    (ident : NonEmptyText)
    (h : resolvePolyHoistName memberNames skeleton existingNames = .named ident) :
    hasTrailingNumericSuffix ident.raw = false ∧
    collidesWithExisting existingNames ident.raw = false :=
  resolveHoistName_no_numeric_suffix_and_fresh memberNames skeleton existingNames ident h

/-! ### Section 5: Pure `Expr` Lockstep Diff Collector & Token Replacement -/

/-- Pure local binder captured while descending under `lam`/`forallE`/`letE` in `Expr`. -/
structure PureLocalDecl where
  fvarId    : FVarId
  userNames : List Name
  domExprs  : List Expr
  deriving BEq

/-- One disagreeing subterm tuple discovered by pure lockstep `Expr` traversal, paired with the
    active local binder scope in declaration (ascending de Bruijn) order. -/
structure PureExprDiff where
  exprs      : List Expr
  localScope : List PureLocalDecl

/-- Find the innermost `PureLocalDecl` in `localScope` whose per-member macro-scope-erased binder
    names match `slot`. -/
private def findCapturedLocalDecl (localScope : List PureLocalDecl)
    (slot : List NonEmptyText) : Option PureLocalDecl :=
  localScope.reverse.find? fun d =>
    d.userNames.length == slot.length &&
    (d.userNames.zip slot).all fun (nm, b) => nm.eraseMacroScopes.toString == b.raw

/-- Resolve each parallel binder slot in `boundVars` to its innermost matching `PureLocalDecl`
    in `localScope`, failing closed (`none`) if any captured slot is unresolved. -/
def resolveCapturedLocalDecls (localScope : List PureLocalDecl) :
    List (List NonEmptyText) → Option (List PureLocalDecl)
  | [] => some []
  | slot :: rest =>
    match findCapturedLocalDecl localScope slot, resolveCapturedLocalDecls localScope rest with
    | some d, some ds => some (d :: ds)
    | _, _            => none

/-- Kernel theorem: empty captured binder slots resolve to zero local declarations. -/
theorem resolveCapturedLocalDecls_nil (localScope : List PureLocalDecl) :
    resolveCapturedLocalDecls localScope [] = some [] := rfl

/-- Kernel theorem: `resolveCapturedLocalDecls` preserves exact captured binder arity. -/
theorem resolveCapturedLocalDecls_length (localScope : List PureLocalDecl) :
    ∀ (boundVars : List (List NonEmptyText)) (decls : List PureLocalDecl),
      resolveCapturedLocalDecls localScope boundVars = some decls →
      decls.length = boundVars.length
  | [], _, h => by cases h; rfl
  | slot :: rest, decls, h => by
    simp only [resolveCapturedLocalDecls] at h
    split at h <;> cases h
    simp [resolveCapturedLocalDecls_length localScope rest _ ‹_›]

/-- Kernel theorem: every declaration returned by `resolveCapturedLocalDecls` belongs to
    `localScope` (zero fabricated local binders). -/
theorem resolveCapturedLocalDecls_subset (localScope : List PureLocalDecl) :
    ∀ (boundVars : List (List NonEmptyText)) (decls : List PureLocalDecl),
      resolveCapturedLocalDecls localScope boundVars = some decls →
      ∀ d ∈ decls, d ∈ localScope
  | [], _, h => by cases h; intro _ hm; cases hm
  | slot :: rest, decls, h => by
    simp only [resolveCapturedLocalDecls] at h
    split at h <;> cases h
    intro x hm
    rcases List.mem_cons.mp hm with rfl | hx
    · exact List.mem_reverse.mp (List.mem_of_find?_eq_some ‹_›)
    · exact resolveCapturedLocalDecls_subset localScope rest _ ‹_› x hx

/-- Pure well-founded lockstep `Expr` diff collector (zero `MetaM`, zero `IO`, zero `partial`). -/
private def collectPureExprDiffsGo (depth : Nat) (nextId : Nat) (scope : List PureLocalDecl)
    (es : List Expr) (acc : List PureExprDiff) : List PureExprDiff :=
  match depth with
  | 0 => acc
  | depth' + 1 =>
    match es.map Expr.consumeMData with
    | [] | [_] => acc
    | e0 :: rest =>
      if rest.all (fun e => e == e0) then acc
      else
        match e0 with
        | .app .. =>
          let args0 := e0.getAppArgs
          let fn0 := e0.getAppFn
          let sameShape := rest.all fun e => e.isApp && e.getAppArgs.size == args0.size
          let acc0 := { exprs := e0 :: rest, localScope := scope } :: acc
          if sameShape then
            let fns := fn0 :: rest.map (·.getAppFn)
            let fnSame :=
              match fns with
              | f0 :: fr => fr.all (fun f => f == f0)
              | []       => true
            let acc1 := if fnSame then acc0 else { exprs := fns, localScope := scope } :: acc0
            (List.range args0.size).foldl (init := acc1) fun a idx =>
              let col := (e0 :: rest).map fun e =>
                let as := e.getAppArgs
                if h : idx < as.size then as[idx] else e
              collectPureExprDiffsGo depth' nextId scope col a
          else acc0
        | .proj s0 i0 b0 =>
          let acc0 := { exprs := e0 :: rest, localScope := scope } :: acc
          if rest.all (fun | .proj s i _ => s == s0 && i == i0 | _ => false) then
            collectPureExprDiffsGo depth' nextId scope (b0 :: rest.map fun | .proj _ _ b => b | x => x) acc0
          else acc0
        | .lam nm d0 b0 _ =>
          if rest.all (fun | .lam .. => true | _ => false) then
            let doms := d0 :: rest.map fun | .lam _ d _ _ => d | x => x
            let acc1 := collectPureExprDiffsGo depth' nextId scope doms acc
            let fid : FVarId := ⟨Name.mkNum `_aspPolyFv nextId⟩
            let fv := Expr.fvar fid
            let decl : PureLocalDecl := { fvarId := fid, userNames := nm :: rest.map (fun | .lam n _ _ _ => n | _ => nm), domExprs := doms }
            let bodies := b0 :: rest.map fun | .lam _ _ b _ => b | x => x
            collectPureExprDiffsGo depth' (nextId + 1) (scope ++ [decl]) (bodies.map (·.instantiate1 fv)) acc1
          else
            { exprs := e0 :: rest, localScope := scope } :: acc
        | .forallE nm d0 b0 _ =>
          if rest.all (fun | .forallE .. => true | _ => false) then
            let doms := d0 :: rest.map fun | .forallE _ d _ _ => d | x => x
            let acc1 := collectPureExprDiffsGo depth' nextId scope doms acc
            let fid : FVarId := ⟨Name.mkNum `_aspPolyFv nextId⟩
            let fv := Expr.fvar fid
            let decl : PureLocalDecl := { fvarId := fid, userNames := nm :: rest.map (fun | .forallE n _ _ _ => n | _ => nm), domExprs := doms }
            let bodies := b0 :: rest.map fun | .forallE _ _ b _ => b | x => x
            collectPureExprDiffsGo depth' (nextId + 1) (scope ++ [decl]) (bodies.map (·.instantiate1 fv)) acc1
          else
            { exprs := e0 :: rest, localScope := scope } :: acc
        | .letE nm t0 v0 b0 _ =>
          if rest.all (fun | .letE .. => true | _ => false) then
            let tys := t0 :: rest.map fun | .letE _ t _ _ _ => t | x => x
            let vals := v0 :: rest.map fun | .letE _ _ v _ _ => v | x => x
            let acc1 := collectPureExprDiffsGo depth' nextId scope tys acc
            let acc2 := collectPureExprDiffsGo depth' nextId scope vals acc1
            let fid : FVarId := ⟨Name.mkNum `_aspPolyFv nextId⟩
            let fv := Expr.fvar fid
            let decl : PureLocalDecl := { fvarId := fid, userNames := nm :: rest.map (fun | .letE n _ _ _ _ => n | _ => nm), domExprs := tys }
            let bodies := b0 :: rest.map fun | .letE _ _ _ b _ => b | x => x
            collectPureExprDiffsGo depth' (nextId + 1) (scope ++ [decl]) (bodies.map (·.instantiate1 fv)) acc2
          else
            { exprs := e0 :: rest, localScope := scope } :: acc
        | _ =>
          { exprs := e0 :: rest, localScope := scope } :: acc
termination_by depth

/-- Collect pure lockstep `Expr` diffs across both member declaration types and values. -/
def collectPureExprDiffs (valList tyList : List Expr) : List PureExprDiff :=
  let fromTypes := collectPureExprDiffsGo 14 0 [] tyList []
  let fromVals := collectPureExprDiffsGo 18 100 [] valList fromTypes
  fromVals.reverse

/-- True iff `suffix` is a nonempty trailing component sequence of `full` (reflexive). Text that is
    not an identifier parses to `.anonymous` and never matches. -/
def isNonemptyNameSuffix (suffix full : Name) : Bool :=
  !suffix.isAnonymous && suffix.isSuffixOf full

/-- Scan the text following an opening `quote`: true iff the first unescaped `quote` is the very
    last character, so one literal spans the whole text (`"a\"b"` but not `"a" ++ "b"`). -/
def closesQuoteAtEnd (quote : Char) : List Char → Bool
  | []                => false
  | '\\' :: _ :: rest => closesQuoteAtEnd quote rest
  | c :: rest         => if c == quote then rest.isEmpty else closesQuoteAtEnd quote rest

/-- Kernel expression denoted by source text consisting of exactly one natural, string, or
    character literal, with escapes decoded by Lean's own literal decoders. -/
def sourceLiteralExpr? (txt : String) : Option Expr :=
  let t := txt.trimAscii.toString
  match t.toList with
  | '"' :: rest =>
    if closesQuoteAtEnd '"' rest then
      (Lean.Syntax.decodeStrLit t).map fun s => .lit (.strVal s)
    else none
  | '\'' :: rest =>
    if closesQuoteAtEnd '\'' rest then
      (Lean.Syntax.decodeCharLit t).map fun c =>
        .app (.const ``Char.ofNat []) (.lit (.natVal c.toNat))
    else none
  | _ => (Lean.Syntax.decodeNatLitVal? t).map fun n => .lit (.natVal n)

/-- Name after the leading dot of a dot-identifier token (`.foo`, `.foo.bar`). -/
def dotIdentName? (tok : String) : Option Name :=
  match tok.toList with
  | '.' :: rest =>
    let nm := (String.ofList rest).toName
    if nm.isAnonymous then none else some nm
  | _ => none

/-- Match a closed `Expr` against source text naming a constant (`c`, `Ns.c`, `.c`), spelling a
    literal (including `OfNat.ofNat` numerals), or applying `Except.error` to a dot-ident. -/
def exprMatchesClosedText (enclosingNs : Name) (e : Expr) (txt : String) : Bool :=
  match e.consumeMData with
  | .const nm _ =>
    let t := txt.trimAscii.toString
    let u := userName nm
    match dotIdentName? t with
    | some leaf => isNonemptyNameSuffix leaf u
    | none      =>
      let id := t.toName
      id == nm || isNonemptyNameSuffix id u || (!id.isAnonymous && enclosingNs ++ id == u)
  | lit@(.lit _) => sourceLiteralExpr? txt == some lit
  | appE@(.app fn arg) =>
    if appE.getAppFn.isConstOf ``Except.error then
      match ((txt.splitToList Char.isWhitespace).filter (!·.isEmpty)).map dotIdentName? with
      | [some `error, some ctor] =>
        match arg.getAppFn with
        | .const anm _ => isNonemptyNameSuffix ctor (userName anm)
        | _            => false
      | _ => false
    else if appE.getAppFn.isConstOf ``OfNat.ofNat then
      match appE.getAppArgs[1]? with
      | some lit => sourceLiteralExpr? txt == some lit.consumeMData
      | none     => false
    else fn.isConstOf ``Char.ofNat && sourceLiteralExpr? txt == some appE
  | _ => false

/-- Split whitespace-separated application tokens while keeping balanced `(...)`/`[...]`/`"..."`
    groups intact so nested parenthesized arguments match recursively. -/
private def splitAppTokens (s : String) : List String :=
  let (cur, _, _, acc) :=
    s.foldl (init := ("", (0 : Nat), false, ([] : List String))) fun (cur, d, inStr, acc) c =>
      if inStr then (cur.push c, d, c != '"', acc)
      else if c == '"' then (cur.push c, d, true, acc)
      else if "([{⟨".contains c then (cur.push c, d + 1, false, acc)
      else if ")]}⟩".contains c then (cur.push c, d - 1, false, acc)
      else if c.isWhitespace && d == 0 then
        ("", 0, false, if cur.isEmpty then acc else cur :: acc)
      else (cur.push c, d, false, acc)
  (if cur.isEmpty then acc else cur :: acc).reverse

/-- True iff `fid` is bound in `scope` with macro-scope-erased name `tok` at member `idx`. -/
private def fvarMatchesText (scope : List PureLocalDecl) (idx : Nat) (fid : FVarId)
    (tok : String) : Bool :=
  scope.any fun d =>
    d.fvarId == fid &&
    match d.userNames[idx]? with
    | some n => n.eraseMacroScopes.toString == tok
    | none   => false

mutual
  /-- Match an `FVar`-rooted projection or compound application (`x`, `x.f`, `x.f.g`,
      `.ctor x.f`, `f x.a y.b 2`, `f (g x.a)`) against source text. -/
  def exprMatchesProjText (env : Environment) (scope : List PureLocalDecl) (idx : Nat)
      (e : Expr) (txt : String) : Bool :=
    let t0 := txt.trimAscii.toString
    let t := if isOuterParenthesized t0 then ((t0.drop 1).dropEnd 1).trimAscii.toString else t0
    let leafOf : Name → String | .str _ s => s | nm => nm.toString
    match e with
    | .mdata _ b => exprMatchesProjText env scope idx b t
    | .fvar fid => fvarMatchesText scope idx fid t
    | .proj sNm i inner =>
      let fNm :=
        match (Lean.getStructureFields env sNm)[i]? with
        | some n => n.toString
        | none   => toString (i + 1)
      match [s!".{fNm}", s!".{i + 1}"].find? (t.endsWith ·) with
      | some suf => exprMatchesProjText env scope idx inner (t.dropEnd suf.length).toString
      | none     => false
    | .app fn0 arg0 =>
      let appE := Expr.app fn0 arg0
      if exprMatchesClosedText .anonymous appE t then true
      else
        match appE.getAppFn.consumeMData, splitAppTokens t with
        | headE@(.const fnNm _), hd :: rest =>
          let leaf := leafOf fnNm
          let restOk := rest.all fun tok =>
            exprMatchesProjText env scope idx arg0 tok ||
            exprSpineHasArg env scope idx fn0 tok
          let headConstOk := exprMatchesClosedText .anonymous headE hd && !rest.isEmpty && restOk
          let methodCallOk :=
            hd.endsWith ("." ++ leaf) && hd.length > leaf.length + 1 &&
            let pfx := (hd.dropEnd (leaf.length + 1)).toString
            (exprMatchesProjText env scope idx arg0 pfx ||
              exprSpineHasArg env scope idx fn0 pfx) && restOk
          headConstOk || methodCallOk
        | .fvar fid, hd :: rest =>
          fvarMatchesText scope idx fid hd && !rest.isEmpty &&
          rest.all fun tok =>
            exprMatchesProjText env scope idx arg0 tok ||
            exprSpineHasArg env scope idx fn0 tok
        | _, _ => false
    | _ => exprMatchesClosedText .anonymous e t
  private def exprSpineHasArg (env : Environment) (scope : List PureLocalDecl) (idx : Nat)
      (e : Expr) (tok : String) : Bool :=
    match e with
    | .app f a =>
      exprMatchesProjText env scope idx a tok || exprSpineHasArg env scope idx f tok
    | _ => false
end

/-- Whole-identifier token replacement (pure, total, well-founded; zero regex). -/
def replaceWholeToken (hay needle repl : String) : String :=
  let isIdentCh (c : Char) : Bool :=
    c.isAlphanum || c == '_' || c == '.' || c == '\''
  let nChars := needle.toList
  let nLen := nChars.length
  if nLen == 0 then hay
  else
    let chars := hay.toList.toArray
    let total := chars.size
    let rec scan (i : Nat) (acc : List Char) : List Char :=
      if i ≥ total then acc.reverse
      else
        let prevOk :=
          if i == 0 then true
          else
            match chars[i - 1]? with
            | some pc => !isIdentCh pc
            | none    => true
        let nextOk :=
          if i + nLen ≥ total then true
          else
            match chars[i + nLen]? with
            | some nc => !isIdentCh nc
            | none    => true
        let matchesHere :=
          prevOk && nextOk && i + nLen ≤ total &&
          (List.range nLen).all fun k =>
            match chars[i + k]?, nChars[k]? with
            | some a, some b => a == b
            | _, _           => false
        if matchesHere then
          if _hPos : nLen > 0 then
            scan (i + nLen) (repl.toList.reverse ++ acc)
          else
            acc.reverse
        else
          let ch := match chars[i]? with | some c => c | none => ' '
          scan (i + 1) (ch :: acc)
    termination_by total - i
    String.ofList (scan 0 [])

/-- True iff `cmd.stx` is a computational `def` declaration (never a `theorem`, `axiom`,
    `structure`, `inductive`, or `instance`). -/
def isDefCommandSyntax (stx : Lean.Syntax) : Bool :=
  match stx with
  | .node _ ``Lean.Parser.Command.declaration args =>
    args.any fun a =>
      match a with
      | .node _ k _ => k == ``Lean.Parser.Command.definition
      | _           => false
  | _ => false

/-- Collect same-file tactic patches extending `unfold <member>` / `simp [<member>]` with
    `helperName` outside the hoisted declarations themselves so sibling proofs stay valid. -/
def collectSameFileUnfoldPatches (src : SourceBytes) (cmds : List ParsedCommand)
    (memberNames : List String) (helperName : NonEmptyText) : List RawSpanPatch :=
  let members := memberNames.map String.toName
  let memberStarts := (collectCommandsWithNamespace cmds).filterMap fun (c, _, fullNm) =>
    if members.any (isNonemptyNameSuffix · fullNm) then
      some c.anchor.span.startByte.val else none
  let patchTok (stx : Lean.Syntax) (sep : String) : Option RawSpanPatch :=
    let tok := syntaxText src stx
    if members.any (isNonemptyNameSuffix tok.toName ·) then
      (mkExactAnchor? src stx).bind fun anc => mkTextPatch? anc s!"{tok}{sep}{helperName.raw}"
    else none
  let rec walk : Lean.Syntax → List RawSpanPatch
    | stx@(.node _ kind args) =>
      if kind == ``Lean.Parser.Tactic.unfold then
        match (args[1]? : Option Lean.Syntax) with
        | some (.node _ _ idents) =>
          if idents.any (fun s => syntaxText src s == helperName.raw) then []
          else idents.toList.filterMap (patchTok · " ")
        | _ => []
      else if kind == `Lean.Parser.Tactic.simpLemma then
        (patchTok stx ", ").toList
      else (args.attach.toList.map fun ⟨a, _⟩ => walk a).flatten
    | _ => []
  termination_by s => sizeOf s
  decreasing_by have := Array.sizeOf_lt_of_mem ‹_›; simp_wf; omega
  cmds.flatMap fun cmd =>
    if memberStarts.contains cmd.anchor.span.startByte.val then [] else walk cmd.stx

end AspergillusV2.Temper.PolyHoist
