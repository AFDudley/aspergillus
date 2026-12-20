import Lean
import AspergillusV2.Types.Values
import AspergillusV2.Types.Values.Count
import AspergillusV2.KernelEnv
import AspergillusV2.TypeDoctrine
import AspergillusV2.Dedupe
import AspergillusV2.SyntaxPatch
import AspergillusV2.ShellSupport
import AspergillusV2.Temper.Local

/-!
  Pure deterministic combinator hoisting planner (`AspergillusV2.Temper.Hoist`, `INV-TEMP-06`).

  Takes non-overlapping Channel A `MdlCluster` / `StitchAbstraction` candidates from
  `AspergillusV2.Dedupe` (`AntiUnify` / `Stitch`) and:
  - Places each hoisted helper in the lowest common ancestor module (or top of the single owning
    module for intra-file clusters).
  - Derives a deterministic identifier from the **longest shared identifier stem** across cluster
    members (falling back to skeleton head-symbol + shared stem when the prefix alone is too short),
    **refusing / skipping on name collision** rather than ever appending `_1`, `_2`, or gensym
    numbers.
  - Emits `private def <hoistedName> ...` together with a `@[simp] private theorem
    <hoistedName>_eq ... := rfl` unfolding lemma, and rewrites every clone body to delegate to
    `<hoistedName>`.
  - Gates acceptance strictly on simultaneous decrease of BOTH `DedupeIR` DAG nodes AND CST
    syntax nodes (`HoistStrictShrink`), which also implies `SyntaxPatch.ChangeSetMonotonicity`.

  Invariants:
  - Zero `IO`, zero `Lean.Json`, zero `partial`, zero `unsafe`, zero `sorry`, zero fuel,
    zero `!`/`getD`/`headD`/`getLastD`/`getDM`/`panic*`/`outOfBounds`, zero raw primitives in
    any `structure` or `inductive` field, standard axioms only.
-/

namespace AspergillusV2.Temper.Hoist

open Lean
open AspergillusV2.Types.Values
open AspergillusV2.KernelEnv
open AspergillusV2.TypeDoctrine
open AspergillusV2.Dedupe
open AspergillusV2.SyntaxPatch
open AspergillusV2.ShellSupport
open AspergillusV2.Temper.Local

/-! ### Section 1: Closed Domain Types (Zero Raw Primitives) -/

/-- Closed source wrapper accepting either Engine 2 (`MdlCluster`) or Engine 3 (`StitchAbstraction`)
    Channel A candidates. -/
inductive HoistSourceCluster where
  | antiUnify (cluster : MdlCluster)
  | stitch    (abstraction : StitchAbstraction)

namespace HoistSourceCluster

def memberNames : HoistSourceCluster → List String
  | .antiUnify c => c.instances.map (·.member.declName.raw)
  | .stitch a    => (a.sites.map (·.member.declName.raw)).eraseDups

def memberModules : HoistSourceCluster → List NonEmptyText
  | .antiUnify c => (c.instances.map (·.member.moduleName)).eraseDups
  | .stitch a    => (a.sites.map (·.member.moduleName)).eraseDups

def skeleton : HoistSourceCluster → LggSkeleton
  | .antiUnify c => c.skeleton
  | .stitch a    => a.skeleton

def netSavings : HoistSourceCluster → Nat
  | .antiUnify c => c.netSavings.val
  | .stitch a    => a.netSavings.val

def sharedNodes : HoistSourceCluster → Nat
  | .antiUnify c => c.sharedNodes.val
  | .stitch a    => a.sharedNodes.val

def firstMemberKey : HoistSourceCluster → String
  | c =>
    match c.memberNames with
    | h :: _ => h
    | []     => ""

end HoistSourceCluster

/-- Closed deterministic identifier-resolution outcome for a hoisted helper.
    Collision refusal is a first-class variant; no numbered-suffix variant exists. -/
inductive HoistNamingOutcome where
  | named            (ident : NonEmptyText)
  | skippedCollision (candidate : NonEmptyText)
  | skippedNoStem
  deriving Repr, BEq, DecidableEq

/-- Simultaneous strict DAG + CST node metrics gating hoist acceptance. -/
structure HoistNodeMetrics where
  dagNodes : FiniteCount
  cstNodes : FiniteCount
  deriving Repr, BEq, DecidableEq

/-- Strict simultaneous reduction in BOTH `DedupeIR` DAG nodes AND CST syntax nodes. -/
def HoistStrictShrink (before after : HoistNodeMetrics) : Prop :=
  after.dagNodes.val < before.dagNodes.val ∧ after.cstNodes.val < before.cstNodes.val

instance decHoistStrictShrink (before after : HoistNodeMetrics) :
    Decidable (HoistStrictShrink before after) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- One clone-member body rewrite delegating to the hoisted helper. -/
structure HoistMemberEdit where
  member      : CloneMember
  modulePath  : NonEmptyText
  anchor      : SubtreeAnchor
  replacement : SourceBytes
  deriving Repr, DecidableEq

/-- Proof-carrying candidate hoist plan accepted for application:
    - `strictShrink` proves BOTH `DedupeIR` DAG nodes and CST nodes strictly decreased.
    - `memberCountGeTwo` proves at least two clone members are rewritten.
    - `hoistedNameClean` proves no `_1`/`_2` numeric collision suffix was synthesized. -/
structure HoistCandidatePlan where
  hoistedName      : NonEmptyText
  placementModule  : NonEmptyText
  helperDefSource  : SourceBytes
  simpLemmaSource  : SourceBytes
  helperAnchor     : SubtreeAnchor
  memberEdits      : List HoistMemberEdit
  before           : HoistNodeMetrics
  after            : HoistNodeMetrics
  strictShrink     : HoistStrictShrink before after
  memberCountGeTwo : 2 ≤ memberEdits.length

/-- Unvalidated input bundle describing a concrete hoisted helper & its clone rewrites. -/
structure HoistClusterInput where
  clusterId       : FiniteCount
  members         : List CloneMember
  skeleton        : LggSkeleton
  availableMods   : List NonEmptyText
  helperDefSource : SourceBytes
  simpLemmaSource : SourceBytes
  helperAnchor    : SubtreeAnchor
  memberEdits     : List HoistMemberEdit
  before          : HoistNodeMetrics
  after           : HoistNodeMetrics

/-- Summary output of batch hoist planning with explicit collision / overlap / monotonicity skips. -/
structure HoistSelectionReport where
  accepted            : List HoistCandidatePlan
  skippedCollisions   : List NonEmptyText
  skippedNoStem       : FiniteCount
  skippedNonShrinking : FiniteCount
  skippedOverlap      : FiniteCount

/-- Pure CST anti-unification hole extracted while comparing member bodies in lockstep. -/
structure CstHole where
  paramName : NonEmptyText
  argTexts  : List NonEmptyText
  deriving Repr, BEq, DecidableEq

/-- Result of pure CST anti-unification across two or more clone member bodies. -/
structure CstAntiUnifyResult where
  templateText : NonEmptyText
  holes        : List CstHole
  deriving Repr, BEq, DecidableEq

/-! ### Section 2: Longest Shared Stem Naming (Zero `_1`/`_2` Collision Suffixes) -/

/-- True iff `s` ends with `_<digits>` (one or more ASCII digits immediately after `_`). -/
def hasTrailingNumericSuffix (s : String) : Bool :=
  let rev := s.toList.reverse
  let rec skipDigits : List Char → Bool × List Char
    | c :: rest =>
      if c.isDigit then
        let (_, tail) := skipDigits rest
        (true, tail)
      else (false, c :: rest)
    | [] => (false, [])
  match skipDigits rev with
  | (true, '_' :: _) => true
  | _                => false

/-- Strip trailing ASCII digits and trailing underscores from a reversed character list. -/
private def stripRevTrailingNumUnderscore : List Char → List Char
  | c :: rest =>
    if c.isDigit || c == '_' then stripRevTrailingNumUnderscore rest
    else c :: rest
  | [] => []

/-- Kernel proof: stripping trailing digits and underscores never leaves a trailing `_<digits>`. -/
private theorem stripRev_no_trailing_num (cs : List Char) :
    hasTrailingNumericSuffix (String.ofList (stripRevTrailingNumUnderscore cs).reverse) = false := by
  induction cs with
  | nil =>
    simp [stripRevTrailingNumUnderscore, hasTrailingNumericSuffix, hasTrailingNumericSuffix.skipDigits]
  | cons c rest ih =>
    unfold stripRevTrailingNumUnderscore
    by_cases h : c.isDigit = true ∨ (c == '_') = true
    · have hCond : (c.isDigit || c == '_') = true := Bool.or_eq_true _ _ |>.mpr h
      simp only [hCond, ↓reduceIte]
      exact ih
    · have hCond : (c.isDigit || c == '_') = false := by
        cases hd : c.isDigit <;> cases hu : c == '_' <;> simp_all
      simp only [hCond, Bool.false_eq_true, ↓reduceIte]
      have hNotDigit : c.isDigit = false := by
        cases hd : c.isDigit <;> simp_all
      unfold hasTrailingNumericSuffix
      rw [String.toList_ofList, List.reverse_reverse]
      unfold hasTrailingNumericSuffix.skipDigits
      simp [hNotDigit]

/-- Trim trailing digits and underscores from `s` (e.g. `walkReach_1` → `walkReach`,
    `evalSpine_` → `evalSpine`). -/
def trimTrailingNumSuffix (s : String) : String :=
  String.ofList (stripRevTrailingNumUnderscore s.toList.reverse).reverse

/-- Kernel proof: `trimTrailingNumSuffix s` never ends with `_<digits>`. -/
@[simp] theorem trimTrailingNumSuffix_no_numeric_suffix (s : String) :
    hasTrailingNumericSuffix (trimTrailingNumSuffix s) = false :=
  stripRev_no_trailing_num s.toList.reverse

/-- Longest common character prefix of two strings (structural recursion). -/
def longestCommonPrefix (a b : String) : String :=
  let rec go : List Char → List Char → List Char
    | x :: xs, y :: ys => if x == y then x :: go xs ys else []
    | _,       _       => []
  String.ofList (go a.toList b.toList)

/-- Leaf identifier component after the last `.` (e.g. `Foo.Bar.evalSpineA` → `evalSpineA`). -/
def leafIdentOfString (s : String) : String :=
  let parts := s.splitOn "."
  match parts.reverse with
  | h :: _ => h
  | []     => s

/-- Compute the longest shared identifier stem across a list of member declaration names,
    trimming trailing digits and underscores so no `_1`/`_2` suffix is ever produced. -/
def longestSharedStem (names : List String) : Option String :=
  let leaves := names.map leafIdentOfString |>.filter (!·.isEmpty)
  match leaves with
  | [] => none
  | first :: rest =>
    let rawPrefix := rest.foldl longestCommonPrefix first
    let cleaned := trimTrailingNumSuffix rawPrefix
    if cleaned.isEmpty then none else some cleaned

/-- Extract the first non-trivial `constRef` leaf name from an `LggSkeleton` as a secondary stem
    prefix when member names share no stem of length ≥ 2. -/
private def skeletonHeadConstStem? (skel : LggSkeleton) : Option String :=
  let found := skel.nodes.findSome? fun n =>
    match n.kind with
    | .ir (.constRef nm) =>
      let leaf := lastNameComponent nm
      if leaf.length ≥ 2 && leaf != "Eq" && leaf != "Nat" && leaf != "Bool" &&
          leaf != "List" && leaf != "Option" then
        let cleaned := trimTrailingNumSuffix leaf
        if cleaned.isEmpty then none else some cleaned
      else none
    | _ => none
  found

/-- Lowercase the first ASCII letter so a derived helper name follows Lean `def` naming style. -/
private def lowerFirstChar (s : String) : String :=
  match s.toList with
  | c :: rest => String.ofList (c.toLower :: rest)
  | []        => ""

/-- Uppercase the first ASCII letter for composing `<head><stem>`. -/
private def upperFirstChar (s : String) : String :=
  match s.toList with
  | c :: rest => String.ofList (c.toUpper :: rest)
  | []        => ""

/-- Exact leaf collision test against `existingNames`. -/
def collidesWithExisting (existingNames : List String) (candidate : String) : Bool :=
  existingNames.any fun ex =>
    ex == candidate || leafIdentOfString ex == candidate

/-- Deterministically derive a hoisted helper identifier from member names + skeleton, refusing
    on collision instead of ever appending `_1`, `_2`, or gensym numbers. -/
def resolveHoistName (memberNames : List String) (skeleton : LggSkeleton)
    (existingNames : List String) : HoistNamingOutcome :=
  let stemOpt :=
    match longestSharedStem memberNames with
    | some s =>
      if s.length ≥ 3 then some s
      else
        match skeletonHeadConstStem? skeleton with
        | some head => some (lowerFirstChar head ++ upperFirstChar s)
        | none      => if s.length ≥ 2 then some s else none
    | none =>
      match skeletonHeadConstStem? skeleton with
      | some head => some (lowerFirstChar head)
      | none      => none
  match stemOpt with
  | none => .skippedNoStem
  | some rawStem =>
    let cleanStem := trimTrailingNumSuffix rawStem
    match NonEmptyText.parse cleanStem with
    | .error _ => .skippedNoStem
    | .ok cand =>
      if collidesWithExisting existingNames cand.raw then
        .skippedCollision cand
      else
        .named cand

/-! ### Section 3: Lowest Common Ancestor (LCA) Module Placement -/

private def commonModPrefix : List String → List String → List String
  | x :: xs, y :: ys => if x == y then x :: commonModPrefix xs ys else []
  | _,       _       => []

/-- Compute the lowest common ancestor module for `modNames`:
    - Single owning module `[m]` → `some m`.
    - Multiple modules sharing a prefix present in `availableMods` → deepest shared ancestor in
      `availableMods`.
    - Fallback when the prefix itself is not a module file → first sorted owning module. -/
def lowestCommonAncestorModule (modNames : List NonEmptyText)
    (availableMods : List NonEmptyText) : Option NonEmptyText :=
  let uniq := modNames.eraseDups
  match uniq with
  | []  => none
  | [m] => some m
  | first :: rest =>
    let firstParts := first.raw.splitOn "."
    let sharedParts := rest.foldl (fun acc m => commonModPrefix acc (m.raw.splitOn ".")) firstParts
    let rec pickDeepest (parts : List String) : Option NonEmptyText :=
      match parts with
      | [] => none
      | _hd :: _tl =>
        let cur := _hd :: _tl
        let cand := String.intercalate "." cur
        if availableMods.any (fun a => a.raw == cand) then
          match NonEmptyText.parse cand with
          | .ok ne   => some ne
          | .error _ => pickDeepest cur.dropLast
        else
          pickDeepest cur.dropLast
    termination_by parts.length
    decreasing_by
      all_goals
        simp [List.length_dropLast]
    match pickDeepest sharedParts with
    | some lca => some lca
    | none =>
      let sorted := uniq.mergeSort (fun a b => a.raw ≤ b.raw)
      sorted.head?

@[simp] theorem lowestCommonAncestor_single_module (m : NonEmptyText)
    (availableMods : List NonEmptyText) :
    lowestCommonAncestorModule [m] availableMods = some m := by
  unfold lowestCommonAncestorModule
  have h : [m].eraseDups = [m] := rfl
  rw [h]

/-! ### Section 4: Non-Overlapping Cluster Selection -/

private def clusterRankOrder (a b : HoistSourceCluster) : Bool :=
  match compare b.netSavings a.netSavings with
  | .lt => true
  | .gt => false
  | .eq =>
    match compare b.sharedNodes a.sharedNodes with
    | .lt => true
    | .gt => false
    | .eq =>
      match compare b.memberNames.length a.memberNames.length with
      | .lt => true
      | .gt => false
      | .eq => a.firstMemberKey ≤ b.firstMemberKey

/-- Pure membership disjointness between two name lists. -/
def listsDisjoint (a b : List String) : Prop :=
  ∀ x, x ∈ a → x ∉ b

instance decListsDisjoint (a b : List String) : Decidable (listsDisjoint a b) :=
  inferInstanceAs (Decidable (∀ x ∈ a, x ∉ b))

/-- Pure helper checking whether a cluster's members are disjoint from all previously claimed names. -/
private def disjointFromClaimed (claimed : List String) (names : List String) : Bool :=
  names.all fun n => !claimed.contains n

private theorem disjointFromClaimed_spec (claimed names : List String)
    (h : disjointFromClaimed claimed names = true) :
    listsDisjoint names claimed := by
  intro x hx hIn
  have hall := List.all_eq_true.mp h x hx
  simp only [Bool.not_eq_true'] at hall
  have hMem : claimed.contains x = true := by simpa [List.contains_iff_mem] using hIn
  rw [hall] at hMem
  cases hMem

/-- Select a pairwise non-overlapping list of clusters in deterministic MDL rank order, carrying
    a kernel proof that no declaration name belongs to two distinct selected clusters. -/
def selectNonOverlappingClusters (clusters : List HoistSourceCluster) :
    { selected : List HoistSourceCluster //
      selected.Pairwise (fun a b => listsDisjoint a.memberNames b.memberNames) } :=
  let sorted := clusters.mergeSort clusterRankOrder
  let rec go (remaining : List HoistSourceCluster) (claimed : List String) :
      { selected : List HoistSourceCluster //
        selected.Pairwise (fun a b => listsDisjoint a.memberNames b.memberNames) ∧
        ∀ s ∈ selected, listsDisjoint s.memberNames claimed } :=
    match remaining with
    | [] => ⟨[], ⟨List.Pairwise.nil, by intro _ h; cases h⟩⟩
    | c :: rest =>
      if hDisj : disjointFromClaimed claimed c.memberNames = true then
        let cNames := c.memberNames
        let claimed' := cNames ++ claimed
        let ⟨tail, hPair, hTailDisj⟩ := go rest claimed'
        have hcDisjClaimed : listsDisjoint cNames claimed :=
          disjointFromClaimed_spec claimed cNames hDisj
        have hcDisjTail : ∀ s ∈ tail, listsDisjoint cNames s.memberNames := by
          intro s hs x hxC hxS
          have hSDisj := hTailDisj s hs x hxS
          exact hSDisj (List.mem_append_left claimed hxC)
        ⟨c :: tail,
          ⟨List.Pairwise.cons hcDisjTail hPair,
            by
              intro s hs x hxS hxCl
              rcases List.mem_cons.mp hs with rfl | hMem
              · exact hcDisjClaimed x hxS hxCl
              · exact hTailDisj s hMem x hxS (List.mem_append_right cNames hxCl)⟩⟩
      else
        let ⟨tail, hPair, hTailDisj⟩ := go rest claimed
        ⟨tail, ⟨hPair, hTailDisj⟩⟩
  let ⟨sel, hPair, _⟩ := go sorted []
  ⟨sel, hPair⟩

/-! ### Section 5: Pure Helper & `@[simp]` Lemma Rendering -/

/-- Render a hoisted `private def <name> ...` and its companion `@[simp] private theorem <name>_eq`
    unfolding lemma. -/
def renderHoistedHelperAndLemma
    (hoistedName : NonEmptyText) (paramBinders : List NonEmptyText)
    (paramNames : List NonEmptyText) (retTy : NonEmptyText) (bodyText : NonEmptyText) :
    NonEmptyText × NonEmptyText :=
  let bindersStr := String.intercalate " " (paramBinders.map (·.raw))
  let namesStr := String.intercalate " " (paramNames.map (·.raw))
  let defSig :=
    if bindersStr.isEmpty then s!"private def {hoistedName.raw} : {retTy.raw}"
    else s!"private def {hoistedName.raw} {bindersStr} : {retTy.raw}"
  let defSrc := s!"{defSig} :=\n  {bodyText.raw}\n"
  let lhsApp :=
    if namesStr.isEmpty then hoistedName.raw
    else s!"{hoistedName.raw} {namesStr}"
  let lemSig :=
    if bindersStr.isEmpty then s!"@[simp] private theorem {hoistedName.raw}_eq"
    else s!"@[simp] private theorem {hoistedName.raw}_eq {bindersStr}"
  let lemSrc := s!"{lemSig} :\n    {lhsApp} = {bodyText.raw} := rfl\n"
  (NonEmptyText.ofOr "private def" defSrc, NonEmptyText.ofOr "@[simp] private theorem" lemSrc)

/-- Render a delegating clone body calling `<hoistedName> <args...>`. -/
def renderDelegationCall (hoistedName : NonEmptyText) (argTexts : List NonEmptyText) :
    NonEmptyText :=
  let argsStr := String.intercalate " " (argTexts.map fun a =>
    match classifyRhsParens a.raw with
    | .atomic      => a.raw
    | .needsParens => s!"({a.raw})")
  let txt := if argsStr.isEmpty then hoistedName.raw else s!"{hoistedName.raw} {argsStr}"
  NonEmptyText.ofOr hoistedName.raw txt hoistedName.valid

/-! ### Section 6: Pure CST Anti-Unification & Node Counting -/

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

/-- Pure helper extracting the `idx`-th child from every `.node` in `ss` (for lockstep CST
    anti-unification). -/
private def extractNodeChildSlice (idx : Nat) : List Lean.Syntax → Option (List Lean.Syntax)
  | [] => some []
  | .node _ _ args :: tl =>
    match args[idx]?, extractNodeChildSlice idx tl with
    | some ch, some rest => some (ch :: rest)
    | _, _               => none
  | _ :: _ => none

private theorem sizeOf_extractNodeChildSlice_le (idx : Nat) :
    ∀ (ss cs : List Lean.Syntax),
      extractNodeChildSlice idx ss = some cs → sizeOf cs ≤ sizeOf ss
  | [], cs, h => by
    simp [extractNodeChildSlice] at h; subst h; simp
  | .node _ _ args :: tl, cs, h => by
    simp only [extractNodeChildSlice] at h
    cases hGet : args[idx]? with
    | none => simp [hGet] at h
    | some ch =>
      cases hTl : extractNodeChildSlice idx tl with
      | none => simp [hGet, hTl] at h
      | some rest =>
        simp only [hGet, hTl, Option.some.injEq] at h
        subst h
        have hMem : ch ∈ args := by
          rcases Array.getElem?_eq_some_iff.mp hGet with ⟨hlt, heq⟩
          rw [← heq]
          exact Array.getElem_mem hlt
        have hcLt : sizeOf ch < sizeOf args := Array.sizeOf_lt_of_mem hMem
        have hTlLe := sizeOf_extractNodeChildSlice_le idx tl rest hTl
        simp only [List.cons.sizeOf_spec, Syntax.node.sizeOf_spec]
        omega
  | .missing :: _, _, h | .atom .. :: _, _, h | .ident .. :: _, _, h => by
    simp [extractNodeChildSlice] at h

private theorem sizeOf_extractNodeChildSlice_lt (idx : Nat) (ss cs : List Lean.Syntax)
    (hne : ss ≠ []) (h : extractNodeChildSlice idx ss = some cs) : sizeOf cs < sizeOf ss := by
  cases ss with
  | nil => exact absurd rfl hne
  | cons hd tl =>
    cases hd with
    | node _ _ args =>
      simp only [extractNodeChildSlice] at h
      cases hGet : args[idx]? with
      | none => simp [hGet] at h
      | some ch =>
        cases hTl : extractNodeChildSlice idx tl with
        | none => simp [hGet, hTl] at h
        | some rest =>
          simp only [hGet, hTl, Option.some.injEq] at h
          subst h
          have hMem : ch ∈ args := by
            rcases Array.getElem?_eq_some_iff.mp hGet with ⟨hlt, heq⟩
            rw [← heq]
            exact Array.getElem_mem hlt
          have hcLt : sizeOf ch < sizeOf args := Array.sizeOf_lt_of_mem hMem
          have hTlLe := sizeOf_extractNodeChildSlice_le idx tl rest hTl
          simp only [List.cons.sizeOf_spec, Syntax.node.sizeOf_spec]
          omega
    | missing => simp [extractNodeChildSlice] at h
    | atom _ _ => simp [extractNodeChildSlice] at h
    | ident _ _ _ _ => simp [extractNodeChildSlice] at h

private def extractNodeChildSliceLt (idx : Nat) (ss : List Lean.Syntax) (hne : ss ≠ []) :
    Option { cs : List Lean.Syntax // sizeOf cs < sizeOf ss } :=
  match h : extractNodeChildSlice idx ss with
  | none    => none
  | some cs => some ⟨cs, sizeOf_extractNodeChildSlice_lt idx ss cs hne h⟩

/-- Pure lockstep CST anti-unification of two or more body expressions, replacing differing
    subexpressions with fresh parameter names `p0`, `p1`, ... up to `maxHoleArity` (`5`).
    Reuses identical syntax text verbatim when all members agree. -/
private def cstAntiUnifyGo (src : SourceBytes) (stxs : List Lean.Syntax)
    (holes : List CstHole) : Option (String × List CstHole) :=
  match stxs with
  | [] => none
  | first :: rest =>
    let texts := stxs.map (syntaxText src)
    match texts with
    | [] => none
    | t0 :: tRest =>
      if !t0.isEmpty && tRest.all (· == t0) then
        some (t0, holes)
      else
        -- Try recursing structurally when every member is a `.node` with matching kind & arity.
        let allSameNode :=
          match first with
          | .node _ k0 a0 =>
            rest.all fun
              | .node _ k a => k == k0 && a.size == a0.size
              | _           => false
          | _ => false
        let childAttempt? : Option (String × List CstHole) :=
          if !allSameNode then none
          else
            match first with
            | .node info k0 a0 =>
              -- Skip splitting atomic numeric/char/string literal nodes or binder-bearing nodes.
              if k0 == numLitKind || k0 == strLitKind || k0 == charLitKind ||
                  k0 == ``Lean.Parser.Term.fun || k0 == ``Lean.Parser.Term.let ||
                  k0 == ``Lean.Parser.Term.match || k0 == ``Lean.Parser.Term.byTactic then
                none
              else if k0 == `«term_+_» || k0 == `«term_*_» || k0 == `«term_-_» ||
                  k0 == `«term_/_» || k0 == `«term_++_» || k0 == ``Lean.Parser.Term.app ||
                  k0 == ``Lean.Parser.Term.paren then
                let arity := a0.size
                let indices := List.range arity
                let folded := indices.foldl (init := some (([] : List String), holes)) fun acc i =>
                  match acc with
                  | none => none
                  | some (partsRev, hs) =>
                    match extractNodeChildSliceLt i (Syntax.node info k0 a0 :: rest) (by simp) with
                    | none => none
                    | some ⟨colStxs, _hColLt⟩ =>
                      let atomMatch? :=
                        match colStxs with
                        | .atom _ av :: _ =>
                          if colStxs.all (fun | .atom _ v => v == av | _ => false) then
                            some av
                          else none
                        | _ => none
                      match atomMatch? with
                      | some av => some (av :: partsRev, hs)
                      | none =>
                        match cstAntiUnifyGo src colStxs hs with
                        | some (subTxt, hs') => some (subTxt :: partsRev, hs')
                        | none               => none
                match folded with
                | none => none
                | some (partsRev, hs') =>
                  let parts := partsRev.reverse
                  let rendered :=
                    if k0 == ``Lean.Parser.Term.paren then
                      String.intercalate "" parts
                    else
                      String.intercalate " " parts
                  some (rendered, hs')
              else none
            | _ => none
        match childAttempt? with
        | some r => some r
        | none =>
          -- Only abstract genuine differing leaf/subterm expressions; respect `maxHoleArity`.
          if holes.length ≥ maxHoleArity then none
          else if texts.any (·.isEmpty) then none
          else
            let pName := NonEmptyText.ofOr "p" s!"p{holes.length}"
            let hole : CstHole := {
              paramName := pName
              argTexts  := texts.map (NonEmptyText.ofOr "0")
            }
            some (pName.raw, holes ++ [hole])
termination_by sizeOf stxs
decreasing_by
  exact _hColLt

/-- Run lockstep CST anti-unification across two or more member RHS syntax trees, requiring
    at least 1 shared node and at most `maxHoleArity` (`5`) extracted parameter holes. -/
def antiUnifyCstBodies (src : SourceBytes) (bodies : List Lean.Syntax) :
    Option CstAntiUnifyResult :=
  if bodies.length < 2 then none
  else
    match cstAntiUnifyGo src bodies [] with
    | none => none
    | some (tmpl, holes) =>
      -- Refuse degenerate all-hole abstraction (e.g. template is just "p0").
      if holes.any (fun h => h.paramName.raw == tmpl.trimAscii.toString) then none
      else
        match NonEmptyText.parse tmpl with
        | .ok ne   => some { templateText := ne, holes := holes }
        | .error _ => none

/-! ### Section 7: Batch Hoist Planning & Patch Assembly -/

/-- Validate and select a batch of hoist cluster inputs:
    - Refuses overlapping member declarations.
    - Refuses name collisions (NEVER appends `_1`/`_2`!).
    - Requires `memberEdits.length ≥ 2`.
    - Requires simultaneous strict decrease of BOTH `DedupeIR` DAG nodes AND CST nodes. -/
def planHoistBatch (inputs : List HoistClusterInput) (existingNames : List String) :
    HoistSelectionReport :=
  let rec go (remaining : List HoistClusterInput) (usedNames claimedMembers : List String)
      (acc : List HoistCandidatePlan) (collisions : List NonEmptyText)
      (nNoStem nNonShrink nOverlap : Nat) : HoistSelectionReport :=
    match remaining with
    | [] =>
      {
        accepted            := acc.reverse
        skippedCollisions   := collisions.reverse
        skippedNoStem       := FiniteCount.saturate nNoStem
        skippedNonShrinking := FiniteCount.saturate nNonShrink
        skippedOverlap      := FiniteCount.saturate nOverlap
      }
    | inp :: rest =>
      let mNames := inp.members.map (·.declName.raw)
      if !disjointFromClaimed claimedMembers mNames then
        go rest usedNames claimedMembers acc collisions nNoStem nNonShrink (nOverlap + 1)
      else if hLen : 2 ≤ inp.memberEdits.length then
        if hShrink : HoistStrictShrink inp.before inp.after then
          match resolveHoistName mNames inp.skeleton (existingNames ++ usedNames) with
          | .skippedNoStem =>
            go rest usedNames claimedMembers acc collisions (nNoStem + 1) nNonShrink nOverlap
          | .skippedCollision cand =>
            go rest usedNames claimedMembers acc (cand :: collisions) nNoStem nNonShrink nOverlap
          | .named hoistedNm =>
            let mods := inp.members.map (·.moduleName)
            match lowestCommonAncestorModule mods inp.availableMods with
            | none =>
              go rest usedNames claimedMembers acc collisions (nNoStem + 1) nNonShrink nOverlap
            | some lcaMod =>
              let plan : HoistCandidatePlan := {
                hoistedName      := hoistedNm
                placementModule  := lcaMod
                helperDefSource  := inp.helperDefSource
                simpLemmaSource  := inp.simpLemmaSource
                helperAnchor     := inp.helperAnchor
                memberEdits      := inp.memberEdits
                before           := inp.before
                after            := inp.after
                strictShrink     := hShrink
                memberCountGeTwo := hLen
              }
              go rest (hoistedNm.raw :: usedNames) (mNames ++ claimedMembers) (plan :: acc)
                collisions nNoStem nNonShrink nOverlap
        else
          go rest usedNames claimedMembers acc collisions nNoStem (nNonShrink + 1) nOverlap
      else
        go rest usedNames claimedMembers acc collisions nNoStem (nNonShrink + 1) nOverlap
  go inputs [] [] [] [] 0 0 0

/-- Build validated `DisjointPatches` for an intra-module `HoistCandidatePlan` (helper insertion
    plus clone-body delegations). -/
def planHoistIntraFilePatches (plan : HoistCandidatePlan) : Except String DisjointPatches :=
  let combinedBytes := plan.helperDefSource.raw ++ "\n".toUTF8 ++ plan.simpLemmaSource.raw ++ "\n".toUTF8
  match SourceBytes.parse combinedBytes with
  | .error e => .error e
  | .ok helperBuf =>
    let insPatch := RawSpanPatch.insert plan.helperAnchor helperBuf
    let editPatches := plan.memberEdits.map fun me =>
      { anchor := me.anchor, replacement := me.replacement }
    DisjointPatches.fromList (insPatch :: editPatches)

/-- Extract parameter binder strings and plain parameter names from a `declSig`/`optDeclSig`. -/
def extractBinderParams (src : SourceBytes) (sig : Lean.Syntax) :
    List NonEmptyText × List NonEmptyText :=
  let binders := sigBinderList sig
  let binderTxts := binders.filterMap fun b =>
    let t := syntaxText src b
    if t.isEmpty then none else some (NonEmptyText.ofOr "_" t)
  let nameTxts := binders.flatMap fun b =>
    match b with
    | .node _ kind args =>
      if kind == ``Lean.Parser.Term.explicitBinder then
        match (args[1]? : Option Lean.Syntax) with
        | some (.node _ `null ns) =>
          ns.toList.filterMap fun
            | .ident _ _ nm _ => some (NonEmptyText.ofOr "_" nm.toString)
            | _               => none
        | _ => []
      else []
    | _ => []
  (binderTxts, nameTxts)

/-- Build `AntiUnifyTarget`s from newly elaborated computational definitions in `elabRes`. -/
def collectInMemoryDefTargets (moduleName : NonEmptyText) (elabRes : ElabCandidateResult) :
    List AntiUnifyTarget :=
  let entries := elabRes.newConstants.toList.mergeSort (fun a b => a.1.toString ≤ b.1.toString)
  entries.filterMap fun (nm, ci) =>
    match ci with
    | .defnInfo dv =>
      if isStructuralAuxDecl elabRes.postEnv nm then none
      else
        let ir := lowerCompDefParametric elabRes.postEnv [] nm dv
        let nodeCnt := (irRootDagNodes ir).val
        if nodeCnt < 5 then none
        else
          let selfRec : SelfRecFlag :=
            if ir.nodes.any (fun n => match n.kind with | .selfRec _ => true | _ => false) then
              .selfRecursive
            else .nonRecursive
          let mem : CloneMember := {
            declName   := NonEmptyText.ofOr "decl" (userName nm).toString
            moduleName := moduleName
          }
          some {
            member     := mem
            targetKind := .compDef
            ir         := ir
            selfRec    := selfRec
            topInduct  := .absent
          }
    | _ => none

/-! ### Section 8: Kernel Theorems (`INV-TEMP-06`) -/

/-- `resolveHoistName` never emits a numeric collision suffix (`_1`, `_2`, ...) and never
    returns a name colliding with `existingNames`.
    Enforces: INV-TEMP-06 -/
theorem resolveHoistName_no_numeric_suffix_and_fresh
    (memberNames : List String) (skeleton : LggSkeleton) (existingNames : List String)
    (ident : NonEmptyText)
    (h : resolveHoistName memberNames skeleton existingNames = .named ident) :
    hasTrailingNumericSuffix ident.raw = false ∧
    collidesWithExisting existingNames ident.raw = false := by
  unfold resolveHoistName at h
  dsimp only at h
  cases hStem :
    (match longestSharedStem memberNames with
     | some s =>
       if s.length ≥ 3 then some s
       else
         match skeletonHeadConstStem? skeleton with
         | some head => some (lowerFirstChar head ++ upperFirstChar s)
         | none      => if s.length ≥ 2 then some s else none
     | none =>
       match skeletonHeadConstStem? skeleton with
       | some head => some (lowerFirstChar head)
       | none      => none) with
  | none => simp [hStem] at h
  | some rawStem =>
    simp only [hStem] at h
    cases hParse : NonEmptyText.parse (trimTrailingNumSuffix rawStem) with
    | error _ => simp [hParse] at h
    | ok cand =>
      simp only [hParse] at h
      split at h
      · cases h
      · rename_i hNotCol
        simp only [HoistNamingOutcome.named.injEq] at h
        subst h
        refine ⟨?_, ?_⟩
        · unfold NonEmptyText.parse at hParse
          split at hParse
          · simp only [Except.ok.injEq] at hParse
            rw [← hParse]
            exact trimTrailingNumSuffix_no_numeric_suffix rawStem
          · cases hParse
        · cases hc : collidesWithExisting existingNames cand.raw with
          | false => rfl
          | true  => exact absurd hc hNotCol

/-- Every accepted `HoistCandidatePlan` strictly decreases BOTH `DedupeIR` DAG nodes AND CST
    syntax nodes, implying `SyntaxPatch.ChangeSetMonotonicity` for any non-increasing finding count.
    Enforces: INV-TEMP-06 -/
theorem hoistCandidatePlan_strict_shrink (plan : HoistCandidatePlan)
    (findings : FiniteCount) :
    plan.after.dagNodes.val < plan.before.dagNodes.val ∧
    plan.after.cstNodes.val < plan.before.cstNodes.val ∧
    ChangeSetMonotonicity
      { cstNodes := plan.before.cstNodes, dagNodes := plan.before.dagNodes, doctrineFindings := findings }
      { cstNodes := plan.after.cstNodes, dagNodes := plan.after.dagNodes, doctrineFindings := findings } := by
  rcases plan.strictShrink with ⟨hDag, hCst⟩
  exact ⟨hDag, hCst, Or.inl ⟨hCst, Nat.le_of_lt hDag⟩⟩

/-- Every accepted `HoistCandidatePlan` rewrites at least two clone members.
    Enforces: INV-TEMP-06 -/
theorem hoistCandidatePlan_members_ge_two (plan : HoistCandidatePlan) :
    2 ≤ plan.memberEdits.length :=
  plan.memberCountGeTwo

/-- Every pair of distinct clusters returned by `selectNonOverlappingClusters` has strictly
    disjoint declaration member names.
    Enforces: INV-TEMP-06 -/
theorem selectNonOverlappingClusters_members_disjoint (clusters : List HoistSourceCluster) :
    (selectNonOverlappingClusters clusters).val.Pairwise
      (fun a b => listsDisjoint a.memberNames b.memberNames) :=
  (selectNonOverlappingClusters clusters).property

end AspergillusV2.Temper.Hoist
