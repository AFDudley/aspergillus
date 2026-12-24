import Lean
import AspergillusV2.Types.NonEmpty
import AspergillusV2.Types.Values
import AspergillusV2.Types.Values.Count

/-!
  Pure Lean 4 added-CST-node commit budget engine (`AspergillusV2.CstBudget`).

  Single authoritative core shared by both the `aspergillus budget` CLI (in-container live
  `PostToolUse` meter) and `exophial5`'s in-process host verifier:
  - `CstNodeTag` captures `Lean.Syntax` node kinds, syntactic atoms, and a single normalized
    `.ident` tag — stripping source spans, comments/whitespace trivia, docstring body prose, and
    identifier spellings so formatting, comments, docstring edits, and descriptive renames cost
    0 added CST nodes.
  - `flattenCstTags` carries the kernel theorem `(flattenCstTags stx).length = countCstNodes stx`
    (re-exported as `AspergillusV2.Temper.Hoist.countCstNodes`).
  - `subtractBaseCstTags` performs 1-to-1 multiset subtraction in `O(|base| + |head|)` time via
    `Std.HashMap`, with kernel proofs of exact multiset multiplicity, unchanged-zero, soundness,
    completeness, and exact acceptance characterization.
  - Zero `IO`, zero `Lean.Json`, zero `partial`, zero `sorry`, zero `unsafe`, zero arbitrary fuel,
    zero raw primitives in any `structure` or `inductive` field, standard axioms only.
-/

namespace AspergillusV2.CstBudget

open Lean
open AspergillusV2.Types
open AspergillusV2.Types.Values

/-! ### Section 1: Authoritative CST Node Counter & Normalized Tag -/

/-- Default maximum added CST nodes permitted per worker refinement slice. -/
def defaultMaxAddedCstNodes : Nat := 2300

/-- Validated `FiniteCount` wrapper for `defaultMaxAddedCstNodes`. -/
def defaultMaxAddedCstNodesCount : FiniteCount :=
  FiniteCount.ofLiteral defaultMaxAddedCstNodes

/-- Count total concrete CST syntax nodes inside `stx` (structural recursion, zero fuel). -/
def countCstNodes (stx : Lean.Syntax) : Nat :=
  match stx with
  | .node _ _ args =>
    1 + (args.attach.toList.map fun ⟨a, _⟩ => countCstNodes a).foldl (· + ·) 0
  | .ident .. => 1
  | .atom ..  => 1
  | .missing  => 0
termination_by sizeOf stx
decreasing_by
  have := Array.sizeOf_lt_of_mem ‹_›
  simp_wf
  omega

/-- Closed normalized CST node tag stripping source spans, whitespace/comment trivia,
    docstring body prose, and identifier spellings (zero raw primitives). -/
inductive CstNodeTag where
  | node      (kind : Lean.SyntaxNodeKind)
  | atom      (val : NonEmptyText)
  | atomEmpty
  | ident
  deriving Repr, DecidableEq

namespace CstNodeTag

instance : BEq CstNodeTag where
  beq a b := decide (a = b)

instance : LawfulBEq CstNodeTag where
  rfl := by
    intro a
    change decide (a = a) = true
    exact decide_eq_true rfl
  eq_of_beq := by
    intro a b h
    exact of_decide_eq_true h

instance : Hashable CstNodeTag where
  hash
    | .node k    => mixHash 1 (hash k)
    | .atom val  => mixHash 2 (hash val.raw)
    | .atomEmpty => 3
    | .ident     => 4

instance : LawfulHashable CstNodeTag where
  hash_eq _ _ h := by
    rw [eq_of_beq h]

end CstNodeTag

/-- Normalize a `Lean.Syntax` atom string into a closed `CstNodeTag`. -/
def atomTag (val : String) : CstNodeTag :=
  match NonEmptyText.parse val with
  | .ok ne   => .atom ne
  | .error _ => .atomEmpty

/-- Flatten a `Lean.Syntax` tree into a multiset-ready list of normalized `CstNodeTag`s,
    stripping source spans, comments/whitespace trivia, docstring body prose, and identifier
    spellings (structural recursion, zero fuel). -/
def flattenCstTags (stx : Lean.Syntax) : List CstNodeTag :=
  match stx with
  | .node _ kind args =>
    if kind == ``Lean.Parser.Command.docComment || kind == ``Lean.Parser.Command.moduleDoc then
      .node kind ::
        (args.attach.toList.map fun ⟨a, _⟩ => List.replicate (countCstNodes a) .atomEmpty).flatten
    else
      .node kind :: (args.attach.toList.map fun ⟨a, _⟩ => flattenCstTags a).flatten
  | .ident ..   => [.ident]
  | .atom _ val => [atomTag val]
  | .missing    => []
termination_by sizeOf stx
decreasing_by
  have := Array.sizeOf_lt_of_mem ‹_›
  simp_wf
  omega

/-- Flatten a list of top-level syntax trees (e.g. header + commands) into normalized tags. -/
def flattenCommandsCstTags (stxs : List Lean.Syntax) : List CstNodeTag :=
  stxs.flatMap flattenCstTags

private theorem foldl_add_eq_sum (xs : List Nat) (init : Nat) :
    xs.foldl (· + ·) init = init + xs.sum := by
  induction xs generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.sum_cons, ih]
    omega

/-- 1-to-1 kernel binding between `flattenCstTags` and `countCstNodes` (also re-exported as
    `AspergillusV2.Temper.Hoist.countCstNodes`). -/
@[simp] theorem flattenCstTags_length_eq_countCstNodes (stx : Lean.Syntax) :
    (flattenCstTags stx).length = countCstNodes stx := by
  match stx with
  | .node _ kind args =>
    rw [flattenCstTags, countCstNodes]
    split
    · simp only [List.length_cons, List.length_flatten, List.map_map, foldl_add_eq_sum,
        Nat.zero_add]
      have hmap :
          (args.attach.toList.map (List.length ∘ fun x : { a // a ∈ args } =>
            List.replicate (countCstNodes x.1) CstNodeTag.atomEmpty)) =
          (args.attach.toList.map fun x : { a // a ∈ args } => countCstNodes x.1) := by
        apply List.map_congr_left
        intro x _
        simp
      rw [hmap]
      omega
    · simp only [List.length_cons, List.length_flatten, List.map_map, foldl_add_eq_sum,
        Nat.zero_add]
      have hmap :
          (args.attach.toList.map (List.length ∘ fun x : { a // a ∈ args } =>
            flattenCstTags x.1)) =
          (args.attach.toList.map fun x : { a // a ∈ args } => countCstNodes x.1) := by
        apply List.map_congr_left
        intro ⟨a, ha⟩ _
        exact flattenCstTags_length_eq_countCstNodes a
      rw [hmap]
      omega
  | .ident .. => simp [flattenCstTags, countCstNodes]
  | .atom ..  => simp [flattenCstTags, countCstNodes]
  | .missing  => simp [flattenCstTags, countCstNodes]
termination_by sizeOf stx
decreasing_by
  have := Array.sizeOf_lt_of_mem ha
  simp_wf
  omega

@[simp] theorem flattenCommandsCstTags_length (stxs : List Lean.Syntax) :
    (flattenCommandsCstTags stxs).length = (stxs.map countCstNodes).sum := by
  induction stxs with
  | nil => rfl
  | cons s ss _ =>
    simp [flattenCommandsCstTags]

/-- Parse all top-level commands starting at `initSt` using `Lean.Parser.parseCommand`, failing
    closed on any syntax error, missing syntax node, or parser stall, and returning flattened
    normalized `CstNodeTag`s (terminates strictly on remaining bytes, zero fuel). -/
def parseCommandsCstTagsPure (env : Lean.Environment) (inputCtx : Lean.Parser.InputContext)
    (totalBytes : Nat) (initSt : Lean.Parser.ModuleParserState) :
    Except String (List CstNodeTag) :=
  let pmctx : Lean.Parser.ParserModuleContext := { env := env, options := {} }
  let rec go (st : Lean.Parser.ModuleParserState) (accRev : List (List CstNodeTag)) :
      Except String (List CstNodeTag) :=
    if _hlt : st.pos.byteIdx < totalBytes then
      let (cmd, st', msgs) := Lean.Parser.parseCommand inputCtx pmctx st {}
      if msgs.hasErrors || cmd.hasMissing then
        .error s!"syntax parse error near byte {st.pos.byteIdx}"
      else if cmd.getKind == ``Lean.Parser.Command.eoi then
        .ok accRev.reverse.flatten
      else if _hprog : st.pos.byteIdx < st'.pos.byteIdx then
        go st' (flattenCstTags cmd :: accRev)
      else
        .error s!"Lean parser stalled near byte {st.pos.byteIdx}"
    else
      .ok accRev.reverse.flatten
  termination_by totalBytes - st.pos.byteIdx
  decreasing_by omega
  go initSt []

/-! ### Section 2: `O(|base| + |head|)` 1-to-1 Multiset Subtraction -/

private def lookupCount (m : Std.HashMap CstNodeTag Nat) (x : CstNodeTag) : Nat :=
  match m[x]? with
  | some k => k
  | none   => 0

@[simp] private theorem lookupCount_empty (x : CstNodeTag) :
    lookupCount ({} : Std.HashMap CstNodeTag Nat) x = 0 := by
  simp [lookupCount]

private theorem lookupCount_insert (m : Std.HashMap CstNodeTag Nat)
    (k x : CstNodeTag) (v : Nat) :
    lookupCount (m.insert k v) x = if k == x then v else lookupCount m x := by
  unfold lookupCount
  rw [Std.HashMap.getElem?_insert]
  by_cases h : (k == x) = true <;> simp [h]

/-- Build an exact tag-multiplicity table in a single `O(|tags|)` pass. -/
def tagCounts (tags : List CstNodeTag) : Std.HashMap CstNodeTag Nat :=
  tags.foldl (init := {}) fun m t =>
    m.insert t (lookupCount m t + 1)

private theorem lookupCount_tagCounts_aux (tags : List CstNodeTag)
    (init : Std.HashMap CstNodeTag Nat) (x : CstNodeTag) :
    lookupCount (tags.foldl (fun m t => m.insert t (lookupCount m t + 1)) init) x =
      lookupCount init x + tags.count x := by
  induction tags generalizing init with
  | nil => simp
  | cons t ts ih =>
    simp only [List.foldl_cons, ih, lookupCount_insert, List.count_cons]
    by_cases h : t = x
    · subst h
      simp
      omega
    · have hne : (t == x) = false := beq_false_of_ne h
      simp [hne]

@[simp] theorem lookupCount_tagCounts (tags : List CstNodeTag) (x : CstNodeTag) :
    lookupCount (tagCounts tags) x = tags.count x := by
  unfold tagCounts
  rw [lookupCount_tagCounts_aux]
  simp

private def subtractBaseCstTagsGo (rem : Std.HashMap CstNodeTag Nat) :
    List CstNodeTag → List CstNodeTag
  | [] => []
  | t :: ts =>
    match rem[t]? with
    | some (k + 1) => subtractBaseCstTagsGo (rem.insert t k) ts
    | _            => t :: subtractBaseCstTagsGo rem ts

/-- 1-to-1 multiset subtraction `headTags \ baseTags` in `O(|base| + |head|)` time:
    each occurrence in `baseTags` cancels at most one identical tag in `headTags`. -/
def subtractBaseCstTags (headTags baseTags : List CstNodeTag) : List CstNodeTag :=
  subtractBaseCstTagsGo (tagCounts baseTags) headTags

/-- Exact count of added CST nodes in `headTags` relative to `baseTags`. -/
def addedCstNodes (baseTags headTags : List CstNodeTag) : Nat :=
  (subtractBaseCstTags headTags baseTags).length

private theorem count_subtractBaseCstTagsGo (rem : Std.HashMap CstNodeTag Nat)
    (headTags : List CstNodeTag) (x : CstNodeTag) :
    (subtractBaseCstTagsGo rem headTags).count x = headTags.count x - lookupCount rem x := by
  induction headTags generalizing rem with
  | nil => simp [subtractBaseCstTagsGo]
  | cons t ts ih =>
    unfold subtractBaseCstTagsGo
    cases hget : rem[t]? with
    | none =>
      dsimp only
      rw [List.count_cons, ih, List.count_cons]
      by_cases h : t = x
      · subst h
        have hlk : lookupCount rem t = 0 := by simp [lookupCount, hget]
        simp [hlk]
      · simp [h]
    | some v =>
      cases v with
      | zero =>
        dsimp only
        rw [List.count_cons, ih, List.count_cons]
        by_cases h : t = x
        · subst h
          have hlk : lookupCount rem t = 0 := by simp [lookupCount, hget]
          simp [hlk]
        · simp [h]
      | succ k =>
        dsimp only
        rw [ih, lookupCount_insert, List.count_cons]
        by_cases h : t = x
        · subst h
          have hlk : lookupCount rem t = k + 1 := by simp [lookupCount, hget]
          simp [hlk]
        · have hne : (t == x) = false := beq_false_of_ne h
          simp [hne]

/-- Exact multiset multiplicity law: `subtractBaseCstTags` cancels `baseTags` 1-to-1 from
    `headTags` for every `CstNodeTag`. -/
@[simp] theorem count_subtractBaseCstTags (headTags baseTags : List CstNodeTag)
    (x : CstNodeTag) :
    (subtractBaseCstTags headTags baseTags).count x =
      headTags.count x - baseTags.count x := by
  unfold subtractBaseCstTags
  rw [count_subtractBaseCstTagsGo, lookupCount_tagCounts]

private theorem list_eq_nil_of_count_zero {α : Type} [BEq α] [LawfulBEq α]
    (xs : List α) (h : ∀ x, xs.count x = 0) : xs = [] := by
  cases xs with
  | nil => rfl
  | cons a as =>
    have ha := h a
    simp [List.count_cons_self] at ha

@[simp] theorem subtractBaseCstTags_self (tags : List CstNodeTag) :
    subtractBaseCstTags tags tags = [] :=
  list_eq_nil_of_count_zero _ fun x => by
    rw [count_subtractBaseCstTags]
    omega

@[simp] theorem addedCstNodes_self (tags : List CstNodeTag) :
    addedCstNodes tags tags = 0 := by
  simp [addedCstNodes]

private theorem subtractBaseCstTagsGo_empty (headTags : List CstNodeTag) :
    subtractBaseCstTagsGo ({} : Std.HashMap CstNodeTag Nat) headTags = headTags := by
  induction headTags with
  | nil => rfl
  | cons t ts ih =>
    simp [subtractBaseCstTagsGo, ih]

@[simp] theorem subtractBaseCstTags_nil_right (headTags : List CstNodeTag) :
    subtractBaseCstTags headTags [] = headTags :=
  subtractBaseCstTagsGo_empty headTags

@[simp] theorem addedCstNodes_nil_left (headTags : List CstNodeTag) :
    addedCstNodes [] headTags = headTags.length := by
  simp [addedCstNodes]

@[simp] theorem subtractBaseCstTags_nil_left (baseTags : List CstNodeTag) :
    subtractBaseCstTags [] baseTags = [] := rfl

@[simp] theorem addedCstNodes_nil_right (baseTags : List CstNodeTag) :
    addedCstNodes baseTags [] = 0 := rfl

private theorem subtractBaseCstTagsGo_length_le (rem : Std.HashMap CstNodeTag Nat)
    (headTags : List CstNodeTag) :
    (subtractBaseCstTagsGo rem headTags).length ≤ headTags.length := by
  induction headTags generalizing rem with
  | nil => simp [subtractBaseCstTagsGo]
  | cons t ts ih =>
    unfold subtractBaseCstTagsGo
    cases rem[t]? with
    | none =>
      simp only [List.length_cons]
      exact Nat.succ_le_succ (ih rem)
    | some v =>
      cases v with
      | zero =>
        simp only [List.length_cons]
        exact Nat.succ_le_succ (ih rem)
      | succ k =>
        simp only [List.length_cons]
        exact Nat.le_trans (ih (rem.insert t k)) (Nat.le_succ _)

theorem addedCstNodes_le_head (baseTags headTags : List CstNodeTag) :
    addedCstNodes baseTags headTags ≤ headTags.length :=
  subtractBaseCstTagsGo_length_le (tagCounts baseTags) headTags

/-! ### Section 3: Closed Domain Types & Cap Checker (Zero Raw Primitives) -/

/-- Raw UTF-8 source pair for one `.lean` file passed into in-process `CstBudgetOps`. -/
structure CstSourceDiff where
  path       : NonEmptyText
  baseSource : SourceBytes
  headSource : SourceBytes
  deriving Repr, DecidableEq

/-- Parsed normalized CST tag pair for one `.lean` file (zero raw primitives). -/
structure CstFileDiff where
  path     : NonEmptyText
  baseTags : List CstNodeTag
  headTags : List CstNodeTag
  deriving Repr, BEq, DecidableEq

/-- Per-file positive added CST node tally (zero raw primitives). -/
structure CstFileAddedNodes where
  path       : NonEmptyText
  addedNodes : PosNat
  deriving Repr, BEq, DecidableEq

namespace CstFileAddedNodes

def describe (f : CstFileAddedNodes) : String :=
  s!"{f.path.raw}: +{f.addedNodes.val}"

end CstFileAddedNodes

/-- Proof-carrying summary when total added CST nodes are within `cap` (`totalAddedNodes ≤ cap`). -/
structure CstBudgetWithin where
  totalAddedNodes : FiniteCount
  cap             : FiniteCount
  files           : List CstFileAddedNodes
  withinCap       : totalAddedNodes.val ≤ cap.val
  deriving Repr, DecidableEq

namespace CstBudgetWithin

instance : BEq CstBudgetWithin where
  beq a b := decide (a = b)

def describe (s : CstBudgetWithin) : String :=
  let breakdown :=
    if s.files.isEmpty then "no CST additions"
    else String.intercalate ", " (s.files.map CstFileAddedNodes.describe)
  s!"CST budget OK: {s.totalAddedNodes.val} / {s.cap.val} added CST node(s) [{breakdown}]"

end CstBudgetWithin

/-- Proof-carrying violation when total added CST nodes exceed `cap` (`cap < totalAddedNodes`). -/
structure CstBudgetViolation where
  totalAddedNodes : PosNat
  cap             : FiniteCount
  files           : NonEmpty CstFileAddedNodes
  exceededCap     : cap.val < totalAddedNodes.val
  deriving Repr, DecidableEq

namespace CstBudgetViolation

instance : BEq CstBudgetViolation where
  beq a b := decide (a = b)

def describe (v : CstBudgetViolation) : String :=
  let breakdown := String.intercalate ", " (v.files.toList.map CstFileAddedNodes.describe)
  s!"CST budget exceeded: {v.totalAddedNodes.val} / {v.cap.val} added CST node(s) " ++
  s!"across {v.files.length} file(s) [{breakdown}]. " ++
  "Decompose this work into smaller atomic refinement slices connected via `--after` " ++
  "dependencies, or remove unnecessary boilerplate."

end CstBudgetViolation

/-- Closed verdict of `checkAddedCstNodesCap` (zero raw `Bool`/`Option`). -/
inductive CstBudgetVerdict where
  | withinCap (summary : CstBudgetWithin)
  | exceeded  (violation : CstBudgetViolation)
  deriving Repr, DecidableEq

instance : BEq CstBudgetVerdict where
  beq a b := decide (a = b)

/-- Collect per-file positive added CST node tallies across `diffs`. -/
def collectAddedCstFiles : List CstFileDiff → List CstFileAddedNodes
  | [] => []
  | d :: rest =>
    let tail := collectAddedCstFiles rest
    let n := addedCstNodes d.baseTags d.headTags
    if hPos : 0 < n then
      { path := d.path, addedNodes := PosNat.ofProof n hPos } :: tail
    else tail

/-- Total added CST nodes across all file diffs in `diffs`. -/
def totalAddedCstNodes (diffs : List CstFileDiff) : Nat :=
  ((collectAddedCstFiles diffs).map fun f => f.addedNodes.val).sum

@[simp] theorem totalAddedCstNodes_eq_sum (diffs : List CstFileDiff) :
    totalAddedCstNodes diffs = (diffs.map fun d => addedCstNodes d.baseTags d.headTags).sum := by
  induction diffs with
  | nil => rfl
  | cons d rest ih =>
    unfold totalAddedCstNodes collectAddedCstFiles
    dsimp only
    split
    · rename_i hPos
      simp only [List.map_cons, List.sum_cons, PosNat.ofProof_val]
      change addedCstNodes d.baseTags d.headTags + totalAddedCstNodes rest = _
      rw [ih]
    · rename_i hNotPos
      have hZero : addedCstNodes d.baseTags d.headTags = 0 := by omega
      change totalAddedCstNodes rest = _
      rw [ih, List.map_cons, List.sum_cons, hZero, Nat.zero_add]

private theorem collectAddedCstFiles_ne_nil_of_total_pos (diffs : List CstFileDiff)
    (hPos : 0 < totalAddedCstNodes diffs) :
    collectAddedCstFiles diffs ≠ [] := by
  intro hNil
  unfold totalAddedCstNodes at hPos
  rw [hNil] at hPos
  simp at hPos

/-- Total pure check enforcing `totalAddedCstNodes diffs ≤ cap.val` across all changed `.lean`
    files, returning proof-carrying `.withinCap` or `.exceeded` verdicts with per-file breakdown. -/
def checkAddedCstNodesCap (diffs : List CstFileDiff)
    (cap : FiniteCount := defaultMaxAddedCstNodesCount) : CstBudgetVerdict :=
  let files := collectAddedCstFiles diffs
  let total := (files.map fun f => f.addedNodes.val).sum
  if hOver : cap.val < total then
    match hFiles : files with
    | [] =>
      have hZero : total = 0 := by
        simp [total, hFiles]
      absurd hOver (by omega)
    | hd :: tl =>
      have hPos : 0 < total := Nat.lt_of_le_of_lt (Nat.zero_le _) hOver
      .exceeded {
        totalAddedNodes := PosNat.ofProof total hPos
        cap             := cap
        files           := ⟨hd, tl⟩
        exceededCap     := hOver
      }
  else
    have hLe : total ≤ cap.val := Nat.le_of_not_lt hOver
    have hLt : total < UInt64.size := Nat.lt_of_le_of_lt hLe cap.valid
    .withinCap {
      totalAddedNodes := FiniteCount.ofProof total hLt
      cap             := cap
      files           := files
      withinCap       := hLe
    }

/-! ### Section 4: Kernel Soundness, Completeness, and Unchanged-Zero Theorems -/

/-- Soundness: every `.exceeded v` verdict certifies `cap.val < totalAddedCstNodes diffs`
    with exact total and per-file breakdown. -/
theorem checkAddedCstNodesCap_sound (diffs : List CstFileDiff) (cap : FiniteCount)
    (v : CstBudgetViolation) (h : checkAddedCstNodesCap diffs cap = .exceeded v) :
    cap.val < totalAddedCstNodes diffs ∧
    v.totalAddedNodes.val = totalAddedCstNodes diffs ∧
    v.cap = cap ∧
    v.files.toList = collectAddedCstFiles diffs := by
  unfold checkAddedCstNodesCap at h
  dsimp only at h
  split at h
  · rename_i hOver
    split at h
    · rename_i hFiles
      have hZero : ((collectAddedCstFiles diffs).map fun f => f.addedNodes.val).sum = 0 := by
        simp [hFiles]
      omega
    · rename_i hd tl hFiles
      injection h with hEq
      subst hEq
      refine ⟨hOver, rfl, rfl, ?_⟩
      simp [NonEmpty.toList, hFiles]
  · cases h

/-- Completeness: any diff list whose total added CST nodes exceed `cap.val` produces an
    `.exceeded v` verdict with the exact total. -/
theorem checkAddedCstNodesCap_complete (diffs : List CstFileDiff) (cap : FiniteCount)
    (hGt : cap.val < totalAddedCstNodes diffs) :
    ∃ v, checkAddedCstNodesCap diffs cap = .exceeded v ∧
      v.totalAddedNodes.val = totalAddedCstNodes diffs := by
  have hNe : collectAddedCstFiles diffs ≠ [] :=
    collectAddedCstFiles_ne_nil_of_total_pos diffs (Nat.lt_of_le_of_lt (Nat.zero_le _) hGt)
  unfold checkAddedCstNodesCap
  dsimp only
  split
  · split
    · rename_i _ hFiles
      exact absurd hFiles hNe
    · exact ⟨_, rfl, rfl⟩
  · rename_i hNotGt
    exact absurd hGt hNotGt

/-- Exact acceptance characterization: `checkAddedCstNodesCap diffs cap` returns `.withinCap`
    iff `totalAddedCstNodes diffs ≤ cap.val`. -/
theorem checkAddedCstNodesCap_withinCap_iff (diffs : List CstFileDiff) (cap : FiniteCount) :
    (∃ s, checkAddedCstNodesCap diffs cap = .withinCap s ∧
      s.totalAddedNodes.val = totalAddedCstNodes diffs) ↔
    totalAddedCstNodes diffs ≤ cap.val := by
  constructor
  · rintro ⟨s, hs, _⟩
    unfold checkAddedCstNodesCap at hs
    dsimp only at hs
    split at hs
    · split at hs
      · rename_i hOver hFiles
        have hZero : ((collectAddedCstFiles diffs).map fun f => f.addedNodes.val).sum = 0 := by
          simp [hFiles]
        omega
      · cases hs
    · rename_i hNotGt
      exact Nat.le_of_not_lt hNotGt
  · intro hLe
    unfold checkAddedCstNodesCap
    dsimp only
    split
    · rename_i hGt
      exact absurd hGt (Nat.not_lt.mpr hLe)
    · exact ⟨_, rfl, rfl⟩

private theorem finiteCount_eq_of_val_eq {a b : FiniteCount} (h : a.val = b.val) : a = b := by
  have ha : FiniteCount.parse a.val = .ok a := (FiniteCount.parse_eq_ok_iff a.val a).mpr rfl
  have hb : FiniteCount.parse a.val = .ok b := (FiniteCount.parse_eq_ok_iff a.val b).mpr h.symm
  exact Except.ok.inj (ha.symm.trans hb)

private theorem collectAddedCstFiles_unchanged (diffs : List CstFileDiff)
    (h : ∀ d ∈ diffs, d.headTags = d.baseTags) :
    collectAddedCstFiles diffs = [] := by
  induction diffs with
  | nil => rfl
  | cons d rest ih =>
    have hd : d.headTags = d.baseTags := h d (List.mem_cons_self ..)
    have hrest : ∀ x ∈ rest, x.headTags = x.baseTags := fun x hx =>
      h x (List.mem_cons_of_mem d hx)
    unfold collectAddedCstFiles
    rw [hd, addedCstNodes_self]
    simp [ih hrest]

/-- Unchanged-zero: when every file's normalized CST tags are unchanged (including formatting,
    comment, docstring-prose, and identifier-rename diffs), `checkAddedCstNodesCap` returns
    `.withinCap` with `totalAddedNodes = 0` and empty file breakdown for any `cap`. -/
theorem checkAddedCstNodesCap_unchanged_clean (diffs : List CstFileDiff) (cap : FiniteCount)
    (h : ∀ d ∈ diffs, d.headTags = d.baseTags) :
    ∃ s, checkAddedCstNodesCap diffs cap = .withinCap s ∧
      s.totalAddedNodes = FiniteCount.zero ∧
      s.files = [] := by
  have hFiles : collectAddedCstFiles diffs = [] := collectAddedCstFiles_unchanged diffs h
  have hNotGt : ¬ cap.val < ((collectAddedCstFiles diffs).map fun f => f.addedNodes.val).sum := by
    rw [hFiles]
    simp
  unfold checkAddedCstNodesCap
  dsimp only
  split
  · rename_i hGt
    exact absurd hGt hNotGt
  · refine ⟨_, rfl, ?_, hFiles⟩
    apply finiteCount_eq_of_val_eq
    simp [hFiles]

end AspergillusV2.CstBudget
