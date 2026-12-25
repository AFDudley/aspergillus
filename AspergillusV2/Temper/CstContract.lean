import Lean
import AspergillusV2.Types.Values
import AspergillusV2.Types.Values.Count
import AspergillusV2.Dedupe.CstClones
import AspergillusV2.TypeDoctrine
import AspergillusV2.SyntaxPatch
import AspergillusV2.ShellSupport
import AspergillusV2.Temper.Local
import AspergillusV2.Temper.Hoist
import AspergillusV2.Temper.GenericSop

/-!
  Pure intra-module Type-2 CST clone contraction planner (`AspergillusV2.Temper.CstContract`).

  Contracts `Dedupe.CstClones.CstCloneGroup` findings using 100% pure-Lean-compliant
  declarations (zero `macro`/`syntax`/`elab` compiler extensions, compatible with
  `ModuleRoleAllowlist` across all library roles):
  1. `fixtureHelperDef`: extracts a shared `private def <helperName> ... := ...` before the
     earliest clone site and rewrites each cloned builder body to delegate to `<helperName>`.
  2. `sharedTacticLemma`: extracts a shared `private theorem <helperName> ... : <goal> := by ...`
     before the earliest clone site and replaces each cloned `by ...` block with
     `<helperName> <args>`.

  Naming reuses `Hoist.longestSharedStem`, `Hoist.trimTrailingNumSuffix`,
  `Hoist.hasTrailingNumericSuffix`, and `Hoist.collidesWithExisting`, refusing collisions with
  `.collision` (never appending `_1`, `_2`, ...).

  Invariants:
  - Zero `IO`, zero `Lean.Json`, zero `partial`, zero `unsafe`, zero `sorry`, zero fuel,
    zero `!`/`getD`/`headD`/`getLastD`/`getDM`/`panic*`/`outOfBounds`, zero raw primitives in
    any `structure` or `inductive` field, standard axioms only.
-/

namespace AspergillusV2.Temper.CstContract

open Lean
open AspergillusV2.Types.Values
open AspergillusV2.Dedupe.CstClones
open AspergillusV2.SyntaxPatch
open AspergillusV2.ShellSupport
open AspergillusV2.Temper.Local
open AspergillusV2.Temper.Hoist

/-! ### Section 1: Closed Domain Types (Zero Raw Primitives) -/

/-- Closed kind of pure-Lean declaration emitted when contracting a `CstCloneGroup`. -/
inductive CstClonePlanKind where
  | fixtureHelperDef
  | sharedTacticLemma
  deriving Repr, BEq, DecidableEq

namespace CstClonePlanKind

def code : CstClonePlanKind → NonEmptyText
  | .fixtureHelperDef  => NonEmptyText.ofLiteral "fixtureHelperDef"
  | .sharedTacticLemma => NonEmptyText.ofLiteral "sharedTacticLemma"

def defaultStem : CstClonePlanKind → NonEmptyText
  | .fixtureHelperDef  => NonEmptyText.ofLiteral "fixtureHelper"
  | .sharedTacticLemma => NonEmptyText.ofLiteral "tacticHelper"

end CstClonePlanKind

/-- One concrete CST rewrite site delegated to an extracted shared helper. -/
structure CstCloneRewriteSite where
  declName       : NonEmptyText
  span           : ByteSpan
  replacementSrc : NonEmptyText
  deriving Repr, DecidableEq

instance : BEq CstCloneRewriteSite :=
  ⟨fun a b => a.declName == b.declName && a.span == b.span && a.replacementSrc == b.replacementSrc⟩

/-- Closed refusal/skip reason for a CST clone contraction candidate (zero silent swallows). -/
inductive CstContractSkippedReason where
  | collision
  | protectedSite
  | noParameterizableDiff
  | singleModuleRequired
  | elabRejected (detail : NonEmptyText)
  deriving Repr, BEq, DecidableEq

namespace CstContractSkippedReason

/-- Closed skip reason for cloned tactics over non-anti-unifiable / unprovable goals. -/
def heterogeneousGoalScript (detail : NonEmptyText :=
    NonEmptyText.ofLiteral "site goals do not anti-unify into a provable theorem") :
    CstContractSkippedReason :=
  .elabRejected (NonEmptyText.ofOr "heterogeneousGoalScript"
    s!"skipped heterogeneousGoalScript: {detail.raw}")

end CstContractSkippedReason

/-- Proof-carrying intra-module CST clone contraction plan:
    - `sitesGeTwo`: at least 2 clone sites are rewritten.
    - `noNumericSuffix`: helper name never carries a `_1`/`_2` collision suffix.
    - `strictShrink`: strictly fewer CST nodes AND strictly fewer UTF-8 bytes after contraction. -/
structure CstClonePlan where
  helperName      : NonEmptyText
  kind            : CstClonePlanKind
  insertAnchor    : SubtreeAnchor
  helperDeclSrc   : NonEmptyText
  sites           : List CstCloneRewriteSite
  sitesGeTwo      : 2 ≤ sites.length
  noNumericSuffix : hasTrailingNumericSuffix helperName.raw = false
  beforeCstNodes  : FiniteCount
  afterCstNodes   : FiniteCount
  beforeBytes     : ByteOffset
  afterBytes      : ByteOffset
  strictShrink    : afterCstNodes.val < beforeCstNodes.val ∧ afterBytes.val < beforeBytes.val
  deriving Repr

/-- Summary report of one CST clone contraction pass with explicit skipped reasons. -/
structure CstContractReport where
  accepted       : List CstClonePlan
  skipped        : List CstContractSkippedReason
  beforeCstNodes : FiniteCount
  afterCstNodes  : FiniteCount
  beforeBytes    : ByteOffset
  afterBytes     : ByteOffset
  deriving Repr

/-- Placeholder token embedded inside un-named candidate templates so final helper names and exact
    post-contraction byte counts are resolved atomically during `selectIntraModuleCstPlans`. -/
def helperNamePlaceholder : NonEmptyText :=
  NonEmptyText.ofLiteral "__ASP_CST_HELPER__"

/-- Template candidate produced by CST/InfoTree extraction prior to collision-free naming,
    disjointness filtering, and strict-shrink verification. -/
structure CstContractCandidate where
  kind            : CstClonePlanKind
  group           : CstCloneGroup
  insertAnchor    : SubtreeAnchor
  helperTemplate  : NonEmptyText
  siteTemplates   : List CstCloneRewriteSite
  beforeCstNodes  : FiniteCount
  afterCstNodes   : FiniteCount
  deriving Repr

/-! ### Section 2: Byte-Span Disjointness Primitives -/

/-- Two half-open byte spans are disjoint iff one ends at or before the other starts. -/
def sitesDisjoint (a b : ByteSpan) : Prop :=
  a.endByte.val ≤ b.startByte.val ∨ b.endByte.val ≤ a.startByte.val

instance decSitesDisjoint (a b : ByteSpan) : Decidable (sitesDisjoint a b) :=
  inferInstanceAs (Decidable (_ ∨ _))

def sitesDisjointBool (a b : ByteSpan) : Bool :=
  a.endByte.val ≤ b.startByte.val || b.endByte.val ≤ a.startByte.val

theorem sitesDisjointBool_spec (a b : ByteSpan) (h : sitesDisjointBool a b = true) :
    sitesDisjoint a b := by
  unfold sitesDisjointBool at h
  rcases Bool.or_eq_true _ _ |>.mp h with h1 | h2
  · exact Or.inl (decide_eq_true_eq.mp h1)
  · exact Or.inr (decide_eq_true_eq.mp h2)

/-- Check that `s` is pairwise disjoint from every span in `claimed`. -/
def spanDisjointFromList (claimed : List ByteSpan) (s : ByteSpan) : Bool :=
  claimed.all fun c => sitesDisjointBool s c

private theorem spanDisjointFromList_spec (claimed : List ByteSpan) (s : ByteSpan)
    (h : spanDisjointFromList claimed s = true) :
    ∀ c ∈ claimed, sitesDisjoint s c := by
  intro c hc
  exact sitesDisjointBool_spec s c (List.all_eq_true.mp h c hc)

/-- Check that a list of rewrite sites is internally pairwise disjoint. -/
def listSitesPairwiseDisjoint : List CstCloneRewriteSite → Bool
  | [] => true
  | s :: rest =>
    spanDisjointFromList (rest.map (·.span)) s.span && listSitesPairwiseDisjoint rest

theorem listSitesPairwiseDisjoint_spec : ∀ (xs : List CstCloneRewriteSite),
    listSitesPairwiseDisjoint xs = true →
    xs.Pairwise (fun a b => sitesDisjoint a.span b.span)
  | [], _ => List.Pairwise.nil
  | s :: rest, h => by
    unfold listSitesPairwiseDisjoint at h
    rcases Bool.and_eq_true _ _ |>.mp h with ⟨hHead, hTail⟩
    refine List.Pairwise.cons ?_ (listSitesPairwiseDisjoint_spec rest hTail)
    intro b hb
    exact spanDisjointFromList_spec (rest.map (·.span)) s.span hHead b.span
      (List.mem_map.mpr ⟨b, hb, rfl⟩)

/-- Check that every site in `xs` is disjoint from every span in `claimed`. -/
def allSitesDisjointFrom (claimed : List ByteSpan) (xs : List CstCloneRewriteSite) : Bool :=
  xs.all fun s => spanDisjointFromList claimed s.span

private theorem allSitesDisjointFrom_spec (claimed : List ByteSpan)
    (xs : List CstCloneRewriteSite) (h : allSitesDisjointFrom claimed xs = true) :
    ∀ s ∈ xs, ∀ c ∈ claimed, sitesDisjoint s.span c := by
  intro s hs c hc
  exact spanDisjointFromList_spec claimed s.span (List.all_eq_true.mp h s hs) c hc

/-! ### Section 3: Collision-Free Non-Numbered Helper Naming -/

/-- Longest common character suffix of two strings (structural recursion). -/
def longestCommonSuffix (a b : String) : String :=
  String.ofList (longestCommonPrefix (String.ofList a.toList.reverse)
    (String.ofList b.toList.reverse)).toList.reverse

/-- Compute the longest shared suffix across leaf declaration names. -/
def longestSharedSuffix (names : List String) : Option String :=
  let leaves := names.map leafIdentOfString |>.filter (!·.isEmpty)
  match leaves with
  | [] => none
  | first :: rest =>
    let rawSuffix := rest.foldl longestCommonSuffix first
    let cleaned := trimTrailingNumSuffix rawSuffix
    if cleaned.isEmpty then none else some cleaned

/-- Deterministic raw helper stem computed from member declaration names before trimming and
    collision checking. -/
private def rawCstHelperStem (kind : CstClonePlanKind) (declNames : List String) : String :=
  match longestSharedStem declNames, longestSharedSuffix declNames with
  | some p, some s =>
    if p.length ≥ 3 then p
    else if p ++ s == "" then kind.defaultStem.raw
    else if (p ++ s).length ≥ 3 then p ++ s
    else if s.length ≥ 3 then s
    else kind.defaultStem.raw
  | some p, none =>
    if p.length ≥ 3 then p else kind.defaultStem.raw
  | none, some s =>
    if s.length ≥ 3 then s else kind.defaultStem.raw
  | none, none => kind.defaultStem.raw

/-- Deterministically derive a pure-Lean helper name from clone site declaration names, refusing
    collisions with `.skippedCollision` instead of ever appending `_1`/`_2`. -/
def resolveCstHelperName (kind : CstClonePlanKind) (declNames : List String)
    (existingNames : List String) : HoistNamingOutcome :=
  let cleaned := trimTrailingNumSuffix (rawCstHelperStem kind declNames)
  match NonEmptyText.parse cleaned with
  | .error _ => .skippedNoStem
  | .ok cand =>
    if collidesWithExisting existingNames cand.raw then
      .skippedCollision cand
    else
      .named cand

/-- `resolveCstHelperName` never produces a trailing `_<digits>` suffix and never returns a name
    colliding with `existingNames`. -/
theorem resolveCstHelperName_no_numeric_suffix_and_fresh
    (kind : CstClonePlanKind) (declNames existingNames : List String) (ident : NonEmptyText)
    (h : resolveCstHelperName kind declNames existingNames = .named ident) :
    hasTrailingNumericSuffix ident.raw = false ∧
    collidesWithExisting existingNames ident.raw = false := by
  unfold resolveCstHelperName at h
  dsimp only at h
  cases hParse : NonEmptyText.parse (trimTrailingNumSuffix (rawCstHelperStem kind declNames)) with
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
          exact trimTrailingNumSuffix_no_numeric_suffix (rawCstHelperStem kind declNames)
        · cases hParse
      · cases hc : collidesWithExisting existingNames cand.raw with
        | false => rfl
        | true  => exact absurd hc hNotCol

/-- Substitute the resolved helper name for `helperNamePlaceholder` inside `txt`. -/
def substituteHelperName (helperName : NonEmptyText) (txt : NonEmptyText) : NonEmptyText :=
  NonEmptyText.ofOr helperName.raw (txt.raw.replace helperNamePlaceholder.raw helperName.raw)
    helperName.valid

/-! ### Section 4: Pure Intra-Module Plan Selection & Kernel Proofs -/

/-- True iff every clone site in `g` belongs to `targetFile`. -/
def isSingleModuleGroup (targetFile : NonEmptyText) (g : CstCloneGroup) : Bool :=
  g.sites.all fun s => s.filePath == targetFile

/-- True iff any site declaration name matches an entry in `protectedNames`. -/
def anySiteProtected (protectedNames : List String) (sites : List CstCloneRewriteSite) : Bool :=
  sites.any fun s =>
    let leaf := leafIdentOfString s.declName.raw
    protectedNames.any fun p =>
      p == s.declName.raw || p == leaf || leafIdentOfString p == s.declName.raw

/-- Total original UTF-8 byte length across a list of rewrite sites. -/
def totalSiteBytes (sites : List CstCloneRewriteSite) : Nat :=
  sites.foldl (fun acc s => acc + s.span.len) 0

/-- Total replacement UTF-8 byte length across a list of rewrite sites plus the inserted helper. -/
def totalAfterBytes (helperDeclSrc : NonEmptyText) (sites : List CstCloneRewriteSite) : Nat :=
  helperDeclSrc.raw.utf8ByteSize + 2 +
    sites.foldl (fun acc s => acc + s.replacementSrc.raw.utf8ByteSize) 0

/-- Priority order: highest estimated CST savings first, then largest site count, then earliest offset. -/
private def candidateOrder (a b : CstContractCandidate) : Bool :=
  if a.group.estimatedSavings.val > b.group.estimatedSavings.val then true
  else if a.group.estimatedSavings.val < b.group.estimatedSavings.val then false
  else if a.siteTemplates.length > b.siteTemplates.length then true
  else if a.siteTemplates.length < b.siteTemplates.length then false
  else a.insertAnchor.span.startByte.val ≤ b.insertAnchor.span.startByte.val

private def clampByteOffset (n : Nat) : ByteOffset :=
  if h : n ≤ maxFileBytes then ByteOffset.ofProof n h
  else ByteOffset.ofProof maxFileBytes (Nat.le_refl _)

/-- Select a pairwise-disjoint batch of strictly shrinking intra-module `CstClonePlan`s with
    collision-free non-numbered helper names and explicit skip diagnostics.
    Carries a kernel proof that ALL site spans across ALL emitted plans are pairwise disjoint. -/
def selectIntraModuleCstPlans
    (targetFile : NonEmptyText)
    (candidates : List CstContractCandidate)
    (protectedNames : List String)
    (existingNames : List String) :
    { plans : List CstClonePlan //
      (plans.flatMap (fun (p : CstClonePlan) => p.sites)).Pairwise
        (fun (a b : CstCloneRewriteSite) => sitesDisjoint a.span b.span) } ×
    List CstContractSkippedReason :=
  let sorted := candidates.mergeSort candidateOrder
  let rec go (remaining : List CstContractCandidate) (usedNames : List String)
      (claimed : List ByteSpan) :
      { plans : List CstClonePlan //
        (plans.flatMap (fun (p : CstClonePlan) => p.sites)).Pairwise
          (fun (a b : CstCloneRewriteSite) => sitesDisjoint a.span b.span) ∧
        ∀ (s : CstCloneRewriteSite), s ∈ plans.flatMap (fun (p : CstClonePlan) => p.sites) →
          ∀ c ∈ claimed, sitesDisjoint s.span c } ×
      List CstContractSkippedReason :=
    match remaining with
    | [] => ⟨⟨[], ⟨List.Pairwise.nil, by intro _ h; cases h⟩⟩, []⟩
    | cand :: rest =>
      if !isSingleModuleGroup targetFile cand.group then
        let (pTail, skips) := go rest usedNames claimed
        (pTail, .singleModuleRequired :: skips)
      else if anySiteProtected protectedNames cand.siteTemplates then
        let (pTail, skips) := go rest usedNames claimed
        (pTail, .protectedSite :: skips)
      else if hLenT : 2 ≤ cand.siteTemplates.length then
        if hIntDisj : listSitesPairwiseDisjoint cand.siteTemplates = true then
          if hExtDisj : allSitesDisjointFrom claimed cand.siteTemplates = true then
            let declNames := cand.siteTemplates.map (·.declName.raw)
            match hName : resolveCstHelperName cand.kind declNames (existingNames ++ usedNames) with
            | .skippedCollision _ =>
              let (pTail, skips) := go rest usedNames claimed
              (pTail, .collision :: skips)
            | .skippedNoStem =>
              let (pTail, skips) := go rest usedNames claimed
              (pTail, .noParameterizableDiff :: skips)
            | .named helperNm =>
              let rawHelper := substituteHelperName helperNm cand.helperTemplate
              let finalHelper := NonEmptyText.ofOr rawHelper.raw
                (GenericSop.wrapLeanLines 100 rawHelper.raw) rawHelper.valid
              let finalSites := cand.siteTemplates.map fun s =>
                { s with replacementSrc := substituteHelperName helperNm s.replacementSrc }
              let bBytes := clampByteOffset (totalSiteBytes finalSites)
              let aBytes := clampByteOffset (totalAfterBytes finalHelper finalSites)
              if hShrink : cand.afterCstNodes.val < cand.beforeCstNodes.val ∧
                           aBytes.val < bBytes.val then
                have hLenF : 2 ≤ finalSites.length := by
                  simpa [finalSites] using hLenT
                have hNoNum : hasTrailingNumericSuffix helperNm.raw = false :=
                  (resolveCstHelperName_no_numeric_suffix_and_fresh
                    cand.kind declNames (existingNames ++ usedNames) helperNm hName).1
                let plan : CstClonePlan := {
                  helperName      := helperNm
                  kind            := cand.kind
                  insertAnchor    := cand.insertAnchor
                  helperDeclSrc   := finalHelper
                  sites           := finalSites
                  sitesGeTwo      := hLenF
                  noNumericSuffix := hNoNum
                  beforeCstNodes  := cand.beforeCstNodes
                  afterCstNodes   := cand.afterCstNodes
                  beforeBytes     := bBytes
                  afterBytes      := aBytes
                  strictShrink    := hShrink
                }
                let newSpans := finalSites.map (·.span)
                let claimed' := newSpans ++ claimed
                let (⟨tail, hTailPair, hTailClaimed⟩, skips) :=
                  go rest (helperNm.raw :: usedNames) claimed'
                have hPlanPair : plan.sites.Pairwise (fun a b => sitesDisjoint a.span b.span) := by
                  have hOrig := listSitesPairwiseDisjoint_spec cand.siteTemplates hIntDisj
                  show (cand.siteTemplates.map fun s =>
                    ({ s with replacementSrc := substituteHelperName helperNm s.replacementSrc } : CstCloneRewriteSite)).Pairwise
                      (fun a b => sitesDisjoint a.span b.span)
                  rw [List.pairwise_map]
                  exact hOrig.imp fun h => h
                have hCrossTail : ∀ a ∈ plan.sites, ∀ b ∈ tail.flatMap (·.sites),
                    sitesDisjoint a.span b.span := by
                  intro a ha b hb
                  have hDisjA : sitesDisjoint b.span a.span :=
                    hTailClaimed b hb a.span (List.mem_append_left claimed
                      (List.mem_map.mpr ⟨a, ha, rfl⟩))
                  rcases hDisjA with h1 | h2
                  · exact Or.inr h1
                  · exact Or.inl h2
                have hAllPair :
                    ((plan :: tail).flatMap (·.sites)).Pairwise
                      (fun a b => sitesDisjoint a.span b.span) := by
                  rw [List.flatMap_cons, List.pairwise_append]
                  exact ⟨hPlanPair, hTailPair, hCrossTail⟩
                have hAllClaimed :
                    ∀ s ∈ (plan :: tail).flatMap (·.sites), ∀ c ∈ claimed,
                      sitesDisjoint s.span c := by
                  intro s hs c hc
                  rw [List.flatMap_cons] at hs
                  rcases List.mem_append.mp hs with hInPlan | hInTail
                  · rcases List.mem_map.mp hInPlan with ⟨t, ht, hEq⟩
                    have hSpanEq : s.span = t.span := by rw [← hEq]
                    rw [hSpanEq]
                    exact allSitesDisjointFrom_spec claimed cand.siteTemplates hExtDisj t ht c hc
                  · exact hTailClaimed s hInTail c (List.mem_append_right newSpans hc)
                (⟨plan :: tail, ⟨hAllPair, hAllClaimed⟩⟩, skips)
              else
                let (pTail, skips) := go rest usedNames claimed
                (pTail, .noParameterizableDiff :: skips)
          else
            let (pTail, skips) := go rest usedNames claimed
            (pTail, .noParameterizableDiff :: skips)
        else
          let (pTail, skips) := go rest usedNames claimed
          (pTail, .noParameterizableDiff :: skips)
      else
        let (pTail, skips) := go rest usedNames claimed
        (pTail, .noParameterizableDiff :: skips)
  let (⟨plans, hPair, _⟩, skips) := go sorted [] []
  (⟨plans, hPair⟩, skips)

/-! ### Section 5: Patch Assembly & Report Construction -/

/-- Build a single `DisjointPatches` batch combining helper insertions (merging multiple helpers
    inserted at the exact same anchor offset cleanly) and all clone-site delegations. -/
def buildPatchesForPlans (plans : List CstClonePlan) : Except String DisjointPatches :=
  -- Merge helper insertions sharing the exact same `(startByte, endByte)` anchor.
  let insGroups : List (SubtreeAnchor × List NonEmptyText) :=
    plans.foldl (init := []) fun acc p =>
      let key := (p.insertAnchor.span.startByte.val, p.insertAnchor.span.endByte.val)
      if acc.any (fun (anc, _) =>
          anc.span.startByte.val == key.1 && anc.span.endByte.val == key.2) then
        acc.map fun (anc, srcs) =>
          if anc.span.startByte.val == key.1 && anc.span.endByte.val == key.2 then
            (anc, srcs ++ [p.helperDeclSrc])
          else (anc, srcs)
      else
        acc ++ [(p.insertAnchor, [p.helperDeclSrc])]
  let insPatches? : Except String (List RawSpanPatch) :=
    insGroups.mapM fun (anc, srcs) => do
      let txt := String.intercalate "\n\n" (srcs.map (·.raw)) ++ "\n\n"
      let sb ← SourceBytes.parse txt.toUTF8
      pure (RawSpanPatch.insert anc sb)
  let sitePatches? : Except String (List RawSpanPatch) :=
    (plans.flatMap (·.sites)).mapM fun s => do
      let sb ← SourceBytes.parse s.replacementSrc.raw.toUTF8
      pure { anchor := { nodeKind := NonEmptyText.ofLiteral "cstCloneSite", span := s.span },
             replacement := sb }
  do
    let insPatches ← insPatches?
    let sitePatches ← sitePatches?
    DisjointPatches.fromList (insPatches ++ sitePatches)

/-- Aggregate accepted plans and explicit skipped reasons into a `CstContractReport`. -/
def mkCstContractReport (accepted : List CstClonePlan) (skipped : List CstContractSkippedReason)
    (beforeCst afterCst : Nat) (beforeBytes afterBytes : Nat) : CstContractReport :=
  let clampOff (n : Nat) : ByteOffset :=
    if h : n ≤ maxFileBytes then ByteOffset.ofProof n h
    else ByteOffset.ofProof maxFileBytes (Nat.le_refl _)
  { accepted       := accepted
    skipped        := skipped
    beforeCstNodes := FiniteCount.saturate beforeCst
    afterCstNodes  := FiniteCount.saturate afterCst
    beforeBytes    := clampOff beforeBytes
    afterBytes     := clampOff afterBytes }

/-! ### Section 6: Pure `fixtureBuilder` & `tacticBlock` Syntax Extraction Helpers -/

/-- True iff `rhs` is already a trivial identifier or single-function call (`f` or `f a b ...`). -/
abbrev isSimpleDelegationRhs (rhs : Lean.Syntax) : Bool :=
  AspergillusV2.Dedupe.CstClones.isTrivialCallRhs rhs

/-- Infer a clean Lean primitive type name for a literal syntax node (for literal-parameterized
    `fixtureBuilder` clones). -/
def inferLiteralParamType? (stx : Lean.Syntax) : Option String :=
  match stx with
  | .node _ kind _ =>
    if kind == numLitKind then some "Nat"
    else if kind == strLitKind then some "String"
    else if kind == charLitKind then some "Char"
    else none
  | _ => none

/-- Extract the header binder parameter names from a `declSig`/`optDeclSig` syntax tree. -/
def extractHeaderParamNames (sig : Lean.Syntax) : List String :=
  let binders := sigBinderList sig
  binders.flatMap fun b =>
    match b with
    | .node _ kind args =>
      if kind == ``Lean.Parser.Term.explicitBinder || kind == ``Lean.Parser.Term.implicitBinder then
        match (args[1]? : Option Lean.Syntax) with
        | some (.node _ `null ns) =>
          ns.toList.filterMap fun
            | .ident _ _ (.str .anonymous s) _ => if s == "_" then none else some s
            | _ => none
        | _ => []
      else if kind == `Lean.Parser.Term.simpleBinder then
        match (args[0]? : Option Lean.Syntax) with
        | some (.ident _ _ (.str .anonymous s) _) => if s == "_" then [] else [s]
        | _ => []
      else []
    | _ => []

/-- Extract the zero-length insertion anchor immediately preceding `cmd`. -/
def mkPreCommandInsertAnchor? (src : SourceBytes) (cmd : ParsedCommand) : Option SubtreeAnchor :=
  let s := cmd.anchor.span.startByte.val
  mkRangeAnchor? src (NonEmptyText.ofLiteral "cstHelperInsert") s s

/-- Match a `CstCloneSite` byte span to its owning `(cmd, namespace, fullName)` record. -/
def findOwningCommand? (cmdsWithNs : List (ParsedCommand × Name × Name)) (site : CstCloneSite) :
    Option (ParsedCommand × Name × Name) :=
  cmdsWithNs.find? fun (cmd, _, _) =>
    cmd.anchor.span.startByte.val ≤ site.startByte.val &&
    site.endByte.val ≤ cmd.anchor.span.endByte.val

/-- True iff all commands belong to the same active namespace. -/
def allSameNamespace : List Name → Bool
  | []        => false
  | ns :: rest => rest.all (· == ns)

/-- Build a pure `CstContractCandidate` for an intra-module `fixtureBuilder` `CstCloneGroup`.
    Returns `.error reason` explicitly when the group cannot be safely contracted. -/
def buildFixtureCandidate (src : SourceBytes) (cmdsWithNs : List (ParsedCommand × Name × Name))
    (g : CstCloneGroup) : Except CstContractSkippedReason CstContractCandidate :=
  let sites := g.sites
  let owners? := sites.mapM (findOwningCommand? cmdsWithNs)
  match owners? with
  | none => .error .noParameterizableDiff
  | some owners =>
    let nss := owners.map (·.2.1)
    if !allSameNamespace nss then
      .error .noParameterizableDiff
    else
      let parsedParts? := owners.mapM fun (cmd, _, fullNm) => do
        let (sig, val) ← commandSigAndVal? cmd.stx
        let rhs ← declValSimpleRhs? val
        let rhsAnchor ← mkExactAnchor? src rhs
        let paramNames := extractHeaderParamNames sig
        let retTy := (extractTypeSpecText src sig).trimAscii.toString
        let bodyTxt := syntaxText src rhs
        if bodyTxt.isEmpty || isSimpleDelegationRhs rhs then none
        else some (cmd, fullNm, sig, rhs, rhsAnchor, paramNames, retTy, bodyTxt)
      match parsedParts? with
      | none => .error .noParameterizableDiff
      | some [] | some [_] => .error .noParameterizableDiff
      | some (first :: rest) =>
        let (cmd0, _, sig0, rhs0, _, pNames0, retTy0, bodyTxt0) := first
        -- Verify every site has matching parameter count and return type.
        let allCompat := rest.all fun (_, _, _, _, _, pNames, retTy, _) =>
          pNames.length == pNames0.length && retTy == retTy0
        if !allCompat then
          .error .noParameterizableDiff
        else
          match mkPreCommandInsertAnchor? src cmd0 with
          | none => .error .noParameterizableDiff
          | some insAnchor =>
            let (binders0, _) := extractBinderParams src sig0
            let binderStr := String.intercalate " " (binders0.map (·.raw))
            let binderSp := if binderStr.isEmpty then "" else " " ++ binderStr
            let retPart := if retTy0.isEmpty then "" else s!" : {retTy0}"
            let helperTmpl := NonEmptyText.ofOr "private def"
              s!"private def {helperNamePlaceholder.raw}{binderSp}{retPart} :=\n  {bodyTxt0}"
            let siteTmpls := (first :: rest).map fun (_, fullNm, _, _, rhsAnc, pNames, _, _) =>
              let argsStr := String.intercalate " " pNames
              let callTxt :=
                if argsStr.isEmpty then helperNamePlaceholder.raw
                else s!"{helperNamePlaceholder.raw} {argsStr}"
              { declName       := NonEmptyText.ofOr "decl" fullNm.toString
                span           := rhsAnc.span
                replacementSrc := NonEmptyText.ofOr helperNamePlaceholder.raw callTxt }
            let beforeCst :=
              (first :: rest).foldl (fun acc (_, _, _, rhs, _, _, _, _) => acc + countCstNodes rhs) 0
            let helperCst := countCstNodes rhs0 + 4 + binders0.length * 3
            let callCst := (first :: rest).length * (1 + pNames0.length)
            let afterCst := helperCst + callCst
            .ok {
              kind           := .fixtureHelperDef
              group          := g
              insertAnchor   := insAnchor
              helperTemplate := helperTmpl
              siteTemplates  := siteTmpls
              beforeCstNodes := FiniteCount.saturate beforeCst
              afterCstNodes  := FiniteCount.saturate afterCst
            }

/-- Group consecutive binder `(name, type)` pairs that share the exact same rendered type string
    (e.g. `[("a", "Nat"), ("b", "Nat"), ("h", "a ≤ b")]` → `"(a b : Nat) (h : a ≤ b)"`). -/
def formatGroupedBinders (binders : List (String × String)) : String :=
  let rec go : List (String × String) → Option (List String × String) → List String → List String
    | [], none, acc => acc.reverse
    | [], some (nms, ty), acc =>
      (s!"({" ".intercalate nms.reverse} : {ty})" :: acc).reverse
    | (nm, ty) :: rest, none, acc =>
      go rest (some ([nm], ty)) acc
    | (nm, ty) :: rest, some (nms, curTy), acc =>
      if ty == curTy then
        go rest (some (nm :: nms, curTy)) acc
      else
        go rest (some ([nm], ty)) (s!"({" ".intercalate nms.reverse} : {curTy})" :: acc)
  String.intercalate " " (go binders none [])

/-- Build a pure `CstContractCandidate` for an intra-module `tacticBlock` `CstCloneGroup`, given
    the extracted `(binders, goalTypeText, siteArgLists)` from `InfoTree` inspection. -/
def buildTacticCandidate (src : SourceBytes) (cmdsWithNs : List (ParsedCommand × Name × Name))
    (g : CstCloneGroup) (binders : List (String × String)) (goalTypeText : String)
    (siteArgLists : List (List String)) : Except CstContractSkippedReason CstContractCandidate :=
  let sites := g.sites
  if sites.length != siteArgLists.length then
    .error .noParameterizableDiff
  else
    let owners? := sites.mapM (findOwningCommand? cmdsWithNs)
    match owners? with
    | none => .error .noParameterizableDiff
    | some owners =>
      let nss := owners.map (·.2.1)
      if !allSameNamespace nss then
        .error .noParameterizableDiff
      else
        match owners with
        | [] | [_] => .error .noParameterizableDiff
        | (cmd0, _, _) :: _ =>
          match mkPreCommandInsertAnchor? src cmd0 with
          | none => .error .noParameterizableDiff
          | some insAnchor =>
            let paired := (sites.zip owners).zip siteArgLists
            let built? := paired.mapM fun ((site, (_, _, fullNm)), args) =>
              match mkRangeAnchor? src (NonEmptyText.ofLiteral "byTactic")
                  site.startByte.val site.endByte.val with
              | none => none
              | some anc =>
                let bodyTxt := sliceSourceUtf8 src site.startByte.val site.endByte.val
                if bodyTxt.trimAscii.toString.isEmpty then none
                else
                  let callTxt :=
                    if args.isEmpty then helperNamePlaceholder.raw
                    else s!"{helperNamePlaceholder.raw} {" ".intercalate args}"
                  let rwSite : CstCloneRewriteSite :=
                    { declName       := NonEmptyText.ofOr "decl" fullNm.toString
                      span           := anc.span
                      replacementSrc := NonEmptyText.ofOr helperNamePlaceholder.raw callTxt }
                  some (bodyTxt, rwSite)
            match built? with
            | none => .error .noParameterizableDiff
            | some [] | some [_] => .error .noParameterizableDiff
            | some ((bodyTxt0, firstSite) :: rest) =>
              let binderStr := formatGroupedBinders binders
              let thmHead :=
                if binderStr.isEmpty then s!"private theorem {helperNamePlaceholder.raw} :"
                else s!"private theorem {helperNamePlaceholder.raw} {binderStr} :"
              let sigStr := s!"{thmHead}\n    {goalTypeText} := {bodyTxt0}"
              let allSites := firstSite :: rest.map (·.2)
              let beforeCst := sites.length * g.cstNodes.val
              let headerCst := 5 + binders.length * 2
              let callCst := sites.length * (1 + binders.length)
              let afterCst := g.cstNodes.val + headerCst + callCst
              .ok {
                kind           := .sharedTacticLemma
                group          := g
                insertAnchor   := insAnchor
                helperTemplate := NonEmptyText.ofOr "private theorem" sigStr
                siteTemplates  := allSites
                beforeCstNodes := FiniteCount.saturate beforeCst
                afterCstNodes  := FiniteCount.saturate afterCst
              }

/-! ### Section 6b: Pure `InfoTree` Tactic-Goal & Free-Variable Helpers -/

/-- Pure record extracted from a closed single-goal `TacticInfo` node for `sharedTacticLemma`
    parameterization (holds both `mctxBefore` and `mctxAfter` so used hypotheses are exact). -/
structure TacticGoalProofInfo where
  span       : ByteSpan
  syntaxKind : Lean.SyntaxNodeKind
  mctxBefore : Lean.MetavarContext
  mctxAfter  : Lean.MetavarContext
  goalMVarId : Lean.MVarId

mutual
private def collectTacticGoalNode (node : Lean.PersistentArrayNode Lean.Elab.InfoTree)
    (acc : List TacticGoalProofInfo) : List TacticGoalProofInfo :=
  match node with
  | .node cs =>
    cs.attach.foldl (init := acc) fun c ⟨child, _⟩ => collectTacticGoalNode child c
  | .leaf vs =>
    vs.attach.foldl (init := acc) fun c ⟨t, _⟩ => collectTacticGoalTree t c
termination_by sizeOf node
decreasing_by
  all_goals
    have h := Array.sizeOf_lt_of_mem ‹_›
    simp_wf
    omega

private def collectTacticGoalTree (tree : Lean.Elab.InfoTree)
    (acc : List TacticGoalProofInfo) : List TacticGoalProofInfo :=
  match tree with
  | .context _ inner => collectTacticGoalTree inner acc
  | .hole _ => acc
  | .node info children =>
    let acc1 :=
      match info with
      | .ofTacticInfo ti =>
        match ti.stx.getPos?, ti.stx.getTailPos?, ti.goalsBefore, ti.goalsAfter with
        | some p, some q, [g], [] =>
          let k := ti.stx.getKind
          if k == ``Lean.Parser.Term.byTactic ||
             k == ``Lean.Parser.Tactic.tacticSeq ||
             k == ``Lean.Parser.Tactic.tacticSeq1Indented then
            if h : p.byteIdx ≤ q.byteIdx ∧ q.byteIdx ≤ maxFileBytes then
              have hStart : p.byteIdx ≤ maxFileBytes := Nat.le_trans h.1 h.2
              { span       := ByteSpan.ofProof (ByteOffset.ofProof p.byteIdx hStart)
                                (ByteOffset.ofProof q.byteIdx h.2) h.1
                syntaxKind := k
                mctxBefore := ti.mctxBefore
                mctxAfter  := ti.mctxAfter
                goalMVarId := g } :: acc
            else acc
          else acc
        | _, _, _, _ => acc
      | _ => acc
    let acc2 := collectTacticGoalNode children.root acc1
    children.tail.attach.foldl (init := acc2) fun c ⟨t, _⟩ => collectTacticGoalTree t c
termination_by sizeOf tree
decreasing_by
  · simp_wf; omega
  · cases children; simp_wf; omega
  · cases children
    have h := Array.sizeOf_lt_of_mem ‹_›
    dsimp only at h
    simp_wf
    omega
end

/-- Extract all closed single-goal `byTactic`/`tacticSeq` `TacticGoalProofInfo` records from an
    elaborated command's `InfoTree` list. -/
def collectTacticGoalProofInfos (trees : List Lean.Elab.InfoTree) :
    List TacticGoalProofInfo :=
  trees.foldl (init := []) fun acc t => collectTacticGoalTree t acc

/-- Extract `TacticGoalProofInfo` records from a command-local `InfoTree` list and shift each
    byte span by `delta` (`lineStart`) into full-file byte coordinates. -/
def collectShiftedTacticGoalProofInfos (delta : Nat) (trees : List Lean.Elab.InfoTree) :
    List TacticGoalProofInfo :=
  (collectTacticGoalProofInfos trees).filterMap fun i =>
    let s := i.span.startByte.val + delta
    let e := i.span.endByte.val + delta
    if h : s ≤ e ∧ e ≤ maxFileBytes then
      have hs : s ≤ maxFileBytes := Nat.le_trans h.1 h.2
      some { i with span := ByteSpan.ofProof (ByteOffset.ofProof s hs) (ByteOffset.ofProof e h.2) h.1 }
    else none

/-- Find the outermost closed single-goal `TacticGoalProofInfo` matching `[startByte, endByte)`. -/
def findTacticGoalInfo? (infos : List TacticGoalProofInfo) (startByte endByte : Nat) :
    Option TacticGoalProofInfo :=
  match infos.find? (fun i =>
      i.span.startByte.val == startByte && i.span.endByte.val == endByte &&
      i.syntaxKind == ``Lean.Parser.Term.byTactic) with
  | some exact => some exact
  | none =>
    match infos.find? (fun i =>
        i.span.startByte.val == startByte && i.span.endByte.val == endByte) with
    | some exactSeq => some exactSeq
    | none =>
      let inside := infos.filter fun i =>
        startByte ≤ i.span.startByte.val && i.span.endByte.val ≤ endByte
      let sorted := inside.mergeSort fun a b =>
        let sa := a.span.len
        let sb := b.span.len
        if sa > sb then true
        else if sa < sb then false
        else a.span.startByte.val ≤ b.span.startByte.val
      sorted.head?

/-- Structural collector of all `Lean.FVarId`s occurring inside an `Expr`. -/
private def collectExprFVarIds (e : Lean.Expr) (acc : Std.HashSet Lean.FVarId) :
    Std.HashSet Lean.FVarId :=
  match e with
  | .fvar fid => acc.insert fid
  | .app f a => collectExprFVarIds a (collectExprFVarIds f acc)
  | .lam _ d b _ => collectExprFVarIds b (collectExprFVarIds d acc)
  | .forallE _ d b _ => collectExprFVarIds b (collectExprFVarIds d acc)
  | .letE _ t v b _ => collectExprFVarIds b (collectExprFVarIds v (collectExprFVarIds t acc))
  | .mdata _ inner => collectExprFVarIds inner acc
  | .proj _ _ inner => collectExprFVarIds inner acc
  | _ => acc

/-- Collect all `FVarId`s transitively referenced by `seeds` (goal type + assigned proof) in
    `lctx`, preserving `lctx` declaration order. Returns `none` if any dependency is a local
    `let` binding (cannot be passed directly as a theorem argument). -/
def collectUsedCDeclsInOrder (lctx : Lean.LocalContext) (mctx : Lean.MetavarContext)
    (seedExprs : List Lean.Expr) : Option (List Lean.LocalDecl) :=
  let directFVars := seedExprs.foldl (init := ({} : Std.HashSet Lean.FVarId)) fun s e =>
    let (inst, _) := Lean.instantiateMVarsCore mctx e
    collectExprFVarIds inst s
  -- Scan `lctx` in reverse (latest-to-earliest) to compute transitive dependency closure in 1 pass.
  let declsRev := lctx.decls.toList.reverse.filterMap id
  let (_, needed, hasBadLet) :=
    declsRev.foldl (init := (directFVars, ([] : List Lean.LocalDecl), false))
      fun (active, kept, bad) ld =>
        if bad || !active.contains ld.fvarId then
          (active, kept, bad)
        else if ld.isImplementationDetail then
          (active, kept, true)
        else if ld.isLet then
          (active, kept, true)
        else
          let (instTy, _) := Lean.instantiateMVarsCore mctx ld.type
          let active' := collectExprFVarIds instTy active
          (active', ld :: kept, false)
  if hasBadLet then none
  else
    -- Reject anonymous or macro-scoped binder names that cannot be named at call sites.
    if needed.any (fun ld => ld.userName.isAnonymous || ld.userName.hasMacroScopes) then none
    else some needed

/-- Verify that every public constant (and every constant named in `protectedNames`) from
    `beforeConsts` is still present in `afterConsts` with alpha-equivalent kernel type. -/
def verifyProtectedAndPublicTypesPreserved
    (beforeConsts afterConsts : Std.HashMap Lean.Name Lean.ConstantInfo)
    (protectedNames : Std.HashSet String) : Option String :=
  beforeConsts.toList.findSome? fun (nm, beforeCi) =>
    let uStr := (AspergillusV2.KernelEnv.userName nm).toString
    let mustPreserve := !Lean.isPrivateName nm ||
      protectedNames.contains nm.toString ||
      protectedNames.contains uStr
    if !mustPreserve then none
    else
      match afterConsts[nm]? with
      | none => some s!"missing preserved declaration '{uStr}'"
      | some afterCi =>
        if beforeCi.type.eqv afterCi.type then none
        else some s!"type changed for preserved declaration '{uStr}'"

/-- Zero-elaboration necessary condition for an intra-module `tacticBlock` `CstCloneGroup` to
    possibly produce a strictly byte-shrinking `sharedTacticLemma` (`private theorem <name> :
    <goal> := by ...` adds > 30 bytes of header + call-site overhead). -/
def isEligibleTacticCloneGroup (targetFile : NonEmptyText)
    (protectedNames : Std.HashSet String) (g : CstCloneGroup) : Bool :=
  isSingleModuleGroup targetFile g &&
  2 ≤ g.sites.length &&
  !(g.sites.any fun s =>
    let leaf := leafIdentOfString s.declName.raw
    protectedNames.contains s.declName.raw || protectedNames.contains leaf) &&
  (let minLen := g.sites.foldl (init := 1000000) fun acc s =>
    Nat.min acc (s.endByte.val - s.startByte.val)
   (g.sites.length - 1) * minLen > 30)

/-- Strip leading `forallE` binders to inspect a declaration's goal conclusion. -/
def stripLeadingForalls : Expr → Expr
  | .forallE _ _ body _ => stripLeadingForalls body
  | .mdata _ e          => stripLeadingForalls e
  | e                   => e

/-! ### Section 6c: Pure Multi-Site Goal Anti-Unification (Pfenning 1991 / Ghanbari 2025) -/

/-- Dedicated synthetic `FVarId` representing anti-unification hole `idx`. -/
def auHoleFVarId (idx : Nat) : Lean.FVarId :=
  ⟨.num (.str .anonymous "__asp_au_hole") idx⟩

private def allocOrReuseAuHole (tup : List Expr) (holes : List (List Expr)) :
    Expr × List (List Expr) :=
  match holes.findIdx? fun h => (h.zip tup).all fun (a, b) => a.eqv b with
  | some idx => (.fvar (auHoleFVarId idx), holes)
  | none     => (.fvar (auHoleFVarId holes.length), holes ++ [tup])

/-- Pure multi-site first-order `Expr` anti-unification (structural recursion on `e0`), threading
    maximally-shared hole tuples `holes`. Treats `OfNat.ofNat` as atomic so numerals generalize
    as value-typed holes rather than `OfNat` instances. -/
def antiUnifyExprsCore (e0 : Expr) (rest : List Expr) (holes : List (List Expr)) :
    Expr × List (List Expr) :=
  let rest' := rest.map Expr.consumeMData
  match e0 with
  | .mdata _ inner => antiUnifyExprsCore inner rest' holes
  | e0'@(.app f0 a0) =>
    if rest'.all (·.eqv e0') then (e0', holes)
    else match rest'.mapM fun
        | e@(.app f a) =>
          if !e0'.isAppOf ``OfNat.ofNat && e.getAppNumArgs == e0'.getAppNumArgs &&
              e.getAppFn.consumeMData.eqv e0'.getAppFn.consumeMData then
            some (f, a)
          else none
        | _ => none with
      | some ps =>
        let (gf, h1) := antiUnifyExprsCore f0 (ps.map (·.1)) holes
        let (ga, h2) := antiUnifyExprsCore a0 (ps.map (·.2)) h1
        (.app gf ga, h2)
      | none => allocOrReuseAuHole (e0' :: rest') holes
  | e0'@(.forallE n d0 b0 bi) =>
    if rest'.all (·.eqv e0') then (e0', holes)
    else
      match rest'.mapM fun | .forallE _ d b _ => some (d, b) | _ => none with
      | some bs =>
        let (gd, h1) := antiUnifyExprsCore d0 (bs.map (·.1)) holes
        let (gb, h2) := antiUnifyExprsCore b0 (bs.map (·.2)) h1
        (.forallE n gd gb bi, h2)
      | none => allocOrReuseAuHole (e0' :: rest') holes
  | e0 =>
    if rest'.all (·.eqv e0) then (e0, holes)
    else allocOrReuseAuHole (e0 :: rest') holes

/-- Insert generalized hole `forallE` binders after `depth` leading `forallE` binders of `e`,
    abstracting their synthetic `auHoleFVarId`s in the inner body. -/
def insertForallsAfter (depth : Nat) (holeBinders : List (Name × Expr)) (e : Expr) : Expr :=
  match depth, e.consumeMData with
  | 0, inner =>
    let fvs := (List.range holeBinders.length).map (Expr.fvar ∘ auHoleFVarId) |>.toArray
    holeBinders.foldr (init := inner.abstract fvs) fun (nm, ty) acc =>
      .forallE nm ty acc .default
  | n + 1, .forallE nm d b bi => .forallE nm d (insertForallsAfter n holeBinders b) bi
  | _, inner => inner

/-- Zero-elaboration necessary condition on `tacticBlock` clone sites: all sites must belong to
    commands in the same enclosing namespace (goal anti-unification runs on elaborated `InfoTree`
    goals so parameterizable diffs are contracted and heterogeneous goals emit explicit skips). -/
def tacticGroupGoalsMayMatchInConsts
    (cmdsWithNs : List (ParsedCommand × Name × Name))
    (_preConsts : Std.HashMap Lean.Name Lean.ConstantInfo)
    (g : CstCloneGroup) : Bool :=
  match g.sites.mapM (findOwningCommand? cmdsWithNs) with
  | some owners => allSameNamespace (owners.map (·.2.1))
  | none => false

/-! ### Section 7: Kernel Theorems (Non-Trivial, Standard Axioms Only) -/

private theorem consumeMData_idemp (e : Expr) :
    e.consumeMData.consumeMData = e.consumeMData := by
  induction e with
  | mdata _ inner ih => simpa [Expr.consumeMData] using ih
  | _ => rfl

/-- Equivalent expressions allocate zero new anti-unification holes. -/
theorem antiUnifyExprsCore_eqv_no_holes (e0 : Expr) (rest : List Expr)
    (holes : List (List Expr))
    (h : rest.all (fun e => e.consumeMData.eqv e0.consumeMData) = true) :
    (antiUnifyExprsCore e0 rest holes).2 = holes := by
  induction e0 generalizing rest with
  | mdata _ inner ih =>
    unfold antiUnifyExprsCore
    apply ih
    rw [List.all_map]
    simpa [Expr.consumeMData, Function.comp, consumeMData_idemp] using h
  | _ =>
    simp only [Expr.consumeMData, List.all_eq_true] at h
    unfold antiUnifyExprsCore
    simp only [List.all_map, Function.comp, List.all_eq_true]
    split
    · rfl
    · contradiction

/-- Every pair of rewrite sites across ALL plans emitted by `selectIntraModuleCstPlans`
    has strictly disjoint byte spans. -/
theorem selectIntraModuleCstPlans_disjoint
    (targetFile : NonEmptyText)
    (candidates : List CstContractCandidate)
    (protectedNames : List String)
    (existingNames : List String) :
    ((selectIntraModuleCstPlans targetFile candidates protectedNames existingNames).1.val.flatMap
      (·.sites)).Pairwise (fun a b => sitesDisjoint a.span b.span) :=
  (selectIntraModuleCstPlans targetFile candidates protectedNames existingNames).1.property

end AspergillusV2.Temper.CstContract
