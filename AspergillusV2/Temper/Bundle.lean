import AspergillusV2.Types.Values
import AspergillusV2.Types.Values.Count
import AspergillusV2.SyntaxPatch
import AspergillusV2.Temper.Naming

/-!
  Pure FCA structure bundling planner (`AspergillusV2.Temper.Bundle`).

  Given `Fca` concept covers paired with deterministic `Temper.Naming` resolutions:
  - Emits a bundled `structure` declaration together with `@[simp]` field projection lemmas
    and an `@[ext]` extensionality lemma (or reuses an existing Di-Cosmo-isomorphic structure).
  - Plans topological rewrites of concept-member signatures and internal call sites as verified
    `SyntaxPatch.RawSpanPatch` batches.
  - Records rewritten member declarations so `Temper.ShrinkProof` immediately runs afterward
    to collapse temporary destructuring preambles wherever `@[simp]` projections close the proof.

  Invariants:
  - Zero `IO`, zero `Lean.Json`, zero `partial`, zero `unsafe`, zero `sorry`, zero fuel.
  - Zero raw primitives in any domain `structure` or `inductive` field.
  - Standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace AspergillusV2.Temper.Bundle

open AspergillusV2.Types.Values
open AspergillusV2.SyntaxPatch
open AspergillusV2.Temper.Naming

/-! ### Section 1: Closed Domain Types (Zero Raw Primitives) -/

/-- One field belonging to a bundled `Fca` concept structure. -/
structure BundledFieldSpec where
  fieldName        : NonEmptyText
  fieldTypeSrc     : NonEmptyText
  canonicalTypeKey : NonEmptyText
  deriving Repr, BEq, DecidableEq

/-- One concept member declaration (theorem or definition) whose signature/call sites are
    rewritten to take the bundled structure. -/
structure ConceptMemberSpec where
  declName     : Lean.Name
  sourceSpan   : ByteSpan
  nodeKind     : NonEmptyText
  rewrittenSrc : NonEmptyText
  topoDepth    : FiniteCount
  deriving Repr, BEq, DecidableEq

/-- Complete specification of one concept bundle to emit and wire. -/
structure ConceptBundleSpec where
  conceptIndex : FiniteCount
  nameSpec     : ConceptNameSpec
  insertAnchor : SubtreeAnchor
  fields       : List BundledFieldSpec
  members      : List ConceptMemberSpec
  deriving Repr, BEq, DecidableEq

/-- Whether bundling emits a brand-new `structure` + lemmas or reuses an existing structure. -/
inductive BundleAction where
  | defineNew     (structDeclSrc : NonEmptyText) (simpLemmasSrc : List NonEmptyText)
  | reuseExisting (structName : Lean.Name)
  deriving Repr, BEq, DecidableEq

/-- One topologically ordered member rewrite patch. -/
structure BundledMemberRecord where
  declName  : Lean.Name
  topoDepth : FiniteCount
  patch     : RawSpanPatch
  deriving Repr, BEq

/-- Planned bundle emission for one resolved `Fca` concept. -/
structure BundlePlan where
  conceptIndex      : FiniteCount
  structName        : Lean.Name
  origin            : NameOrigin
  action            : BundleAction
  intentCardinality : FiniteCount
  insertPatch       : List RawSpanPatch
  memberPatches     : List BundledMemberRecord
  rewrittenDecls    : List Lean.Name
  deriving Repr, BEq

/-- Closed outcome of planning one concept bundle. -/
inductive BundleResult where
  | planned (plan : BundlePlan)
  | skipped (conceptIndex : FiniteCount) (attemptedName : Lean.Name) (detail : NonEmptyText)
  deriving Repr, BEq

/-- Summary report returned by `AspergillusV2Shell.TemperBundleShrinkOps.runBundlePass`
    (zero raw primitives). -/
structure BundlePassReport where
  results        : List BundleResult
  appliedPatches : List RawSpanPatch
  rewrittenDecls : List Lean.Name
  beforeBytes    : ByteOffset
  afterBytes     : ByteOffset
  afterCstNodes  : FiniteCount
  afterDagNodes  : FiniteCount
  afterSource    : SourceBytes
  deriving Repr, BEq

/-! ### Section 2: Declaration & `@[simp]` Projection Lemma Rendering -/

private def shortStructName (nm : Lean.Name) : String :=
  match nm with
  | .str _ s => s
  | other => other.toString

/-- Render the bundled `structure` declaration for `structName` and `fields`. -/
def renderStructureDecl (structName : Lean.Name) (fields : List BundledFieldSpec) : NonEmptyText :=
  let sn := shortStructName structName
  let fieldLines := fields.map fun f => s!"  {f.fieldName.raw} : {f.fieldTypeSrc.raw}"
  let body := String.intercalate "\n" fieldLines
  NonEmptyText.ofOr "structure Bundle where" s!"structure {sn} where\n{body}\n"

/-- Render `@[simp]` constructor-projection lemmas and an `@[ext]` extensionality lemma for
    the bundled `structure`. -/
def renderSimpLemmas (structName : Lean.Name) (fields : List BundledFieldSpec) : List NonEmptyText :=
  let sn := shortStructName structName
  let binders := String.intercalate " " (fields.map fun f => s!"({f.fieldName.raw} : {f.fieldTypeSrc.raw})")
  let args := String.intercalate " " (fields.map fun f => f.fieldName.raw)
  let projLemmas := fields.map fun f =>
    NonEmptyText.ofOr "@[simp]"
      s!"@[simp] theorem {sn}.{f.fieldName.raw}_mk {binders} : ({sn}.mk {args}).{f.fieldName.raw} = {f.fieldName.raw} := rfl\n"
  let extHyps := String.intercalate " " <| fields.zipIdx.map fun (f, i) =>
    s!"(h{i} : a.{f.fieldName.raw} = b.{f.fieldName.raw})"
  let extLemma :=
    if fields.isEmpty then []
    else
      [NonEmptyText.ofOr "@[ext]"
        s!"@[ext] theorem {sn}.ext \{a b : {sn}} {extHyps} : a = b := by cases a; cases b; simp_all\n"]
  projLemmas ++ extLemma

private def renderFullBundleBlock (action : BundleAction) : SourceBytes :=
  match action with
  | .reuseExisting _ => SourceBytes.empty
  | .defineNew declSrc lemmaSrcs =>
    let txt := declSrc.raw ++ "\n" ++ String.intercalate "\n" (lemmaSrcs.map (·.raw)) ++ "\n"
    match SourceBytes.parse txt.toUTF8 with
    | .ok sb => sb
    | .error _ => SourceBytes.empty

/-! ### Section 3: Topological Member Ordering & Planning -/

/-- Total deterministic ordering on concept members: `topoDepth` ascending, then source offset
    ascending, then declaration name lexicographically. -/
def memberLe (a b : ConceptMemberSpec) : Bool :=
  a.topoDepth.val < b.topoDepth.val ||
    (a.topoDepth.val == b.topoDepth.val &&
      (a.sourceSpan.startByte.val < b.sourceSpan.startByte.val ||
        (a.sourceSpan.startByte.val == b.sourceSpan.startByte.val &&
          a.declName.toString ≤ b.declName.toString)))

/-- Topologically sort concept members (leaves before callers). -/
def sortMembersTopological (members : List ConceptMemberSpec) : List ConceptMemberSpec :=
  members.mergeSort memberLe

private theorem memberLe_trans :
    ∀ a b c : ConceptMemberSpec, memberLe a b = true → memberLe b c = true → memberLe a c = true := by
  intro a b c hab hbc
  unfold memberLe at hab hbc ⊢
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hab hbc ⊢
  rcases hab with h1 | ⟨he1, h2 | ⟨he2, h3⟩⟩ <;>
    rcases hbc with g1 | ⟨ge1, g2 | ⟨ge2, g3⟩⟩
  · exact Or.inl (by omega)
  · exact Or.inl (by omega)
  · exact Or.inl (by omega)
  · exact Or.inl (by omega)
  · exact Or.inr ⟨by omega, Or.inl (by omega)⟩
  · exact Or.inr ⟨by omega, Or.inl (by omega)⟩
  · exact Or.inl (by omega)
  · exact Or.inr ⟨by omega, Or.inl (by omega)⟩
  · exact Or.inr ⟨by omega, Or.inr ⟨by omega, String.le_trans h3 g3⟩⟩

private theorem memberLe_total :
    ∀ a b : ConceptMemberSpec, (memberLe a b || memberLe b a) = true := by
  intro a b
  unfold memberLe
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  by_cases h1 : a.topoDepth.val < b.topoDepth.val
  · exact Or.inl (Or.inl h1)
  · by_cases h2 : b.topoDepth.val < a.topoDepth.val
    · exact Or.inr (Or.inl h2)
    · have he1 : a.topoDepth.val = b.topoDepth.val := by omega
      by_cases h3 : a.sourceSpan.startByte.val < b.sourceSpan.startByte.val
      · exact Or.inl (Or.inr ⟨he1, Or.inl h3⟩)
      · by_cases h4 : b.sourceSpan.startByte.val < a.sourceSpan.startByte.val
        · exact Or.inr (Or.inr ⟨he1.symm, Or.inl h4⟩)
        · have he2 : a.sourceSpan.startByte.val = b.sourceSpan.startByte.val := by omega
          by_cases h5 : a.declName.toString ≤ b.declName.toString
          · exact Or.inl (Or.inr ⟨he1, Or.inr ⟨he2, h5⟩⟩)
          · have h6 : b.declName.toString ≤ a.declName.toString :=
              Std.Total.total (r := fun x y : String => x ≤ y) a.declName.toString b.declName.toString
                |>.resolve_left h5
            exact Or.inr (Or.inr ⟨he1.symm, Or.inr ⟨he2.symm, h6⟩⟩)

/-- Topologically sorted members are pairwise ordered by `topoDepth` ascending. -/
theorem sortMembersTopological_depth_sorted (members : List ConceptMemberSpec) :
    (sortMembersTopological members).Pairwise (fun a b => a.topoDepth.val ≤ b.topoDepth.val) := by
  have hp : (sortMembersTopological members).Pairwise (fun a b => memberLe a b = true) :=
    List.pairwise_mergeSort memberLe_trans memberLe_total members
  refine List.Pairwise.imp ?_ hp
  intro a b h
  unfold memberLe at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  rcases h with hlt | ⟨heq, _⟩ <;> omega

private def mkMemberPatch (m : ConceptMemberSpec) : BundledMemberRecord :=
  let bytes :=
    match SourceBytes.parse m.rewrittenSrc.raw.toUTF8 with
    | .ok sb => sb
    | .error _ => SourceBytes.empty
  { declName  := m.declName
    topoDepth := m.topoDepth
    patch     := { anchor := { nodeKind := m.nodeKind, span := m.sourceSpan }, replacement := bytes } }

/-- Plan emission and topological rewrites for one `Fca` concept given its deterministic
    `Temper.Naming` resolution. -/
def planConceptBundle (resolution : ResolvedConceptName) (spec : ConceptBundleSpec) :
    BundleResult :=
  match resolution.outcome with
  | .skippedCollision attempted detail =>
    .skipped spec.conceptIndex attempted detail
  | .resolved nm origin _ =>
    let action : BundleAction :=
      match origin with
      | .reusedExisting => .reuseExisting nm
      | .fromGlossary | .synthesizedPascal =>
        .defineNew (renderStructureDecl nm spec.fields) (renderSimpLemmas nm spec.fields)
    let insertPatch : List RawSpanPatch :=
      match action with
      | .reuseExisting _ => []
      | .defineNew _ _ =>
        [{ anchor := spec.insertAnchor, replacement := renderFullBundleBlock action }]
    let sortedMembers := sortMembersTopological spec.members
    let memberPatches := sortedMembers.map mkMemberPatch
    .planned {
      conceptIndex      := spec.conceptIndex
      structName        := nm
      origin            := origin
      action            := action
      intentCardinality := FiniteCount.saturate spec.fields.length
      insertPatch       := insertPatch
      memberPatches     := memberPatches
      rewrittenDecls    := sortedMembers.map (·.declName)
    }

/-- Extract every `RawSpanPatch` emitted by a `BundleResult`. -/
def BundleResult.allPatches : BundleResult → List RawSpanPatch
  | .skipped _ _ _ => []
  | .planned plan => plan.insertPatch ++ plan.memberPatches.map (·.patch)

/-- Skipped name collisions emit zero patches (never corrupt the file or invent `_1` names). -/
theorem planConceptBundle_skipped_zero_patches (resolution : ResolvedConceptName)
    (spec : ConceptBundleSpec) (attempted : Lean.Name) (detail : NonEmptyText)
    (hSkip : resolution.outcome = .skippedCollision attempted detail) :
    (planConceptBundle resolution spec).allPatches = [] := by
  unfold planConceptBundle
  rw [hSkip]
  rfl

/-- Every planned bundle preserves the exact concept intent cardinality (`fields.length`). -/
theorem planConceptBundle_intent_cardinality (resolution : ResolvedConceptName)
    (spec : ConceptBundleSpec) (plan : BundlePlan)
    (hPlan : planConceptBundle resolution spec = .planned plan)
    (hBound : spec.fields.length < UInt64.size) :
    plan.intentCardinality.val = spec.fields.length := by
  unfold planConceptBundle at hPlan
  cases hOut : resolution.outcome with
  | skippedCollision _ _ =>
    rw [hOut] at hPlan
    cases hPlan
  | resolved nm origin detail =>
    rw [hOut] at hPlan
    cases hPlan
    simp only [FiniteCount.saturate_val_eq_min]
    omega

/-- Rewriting a concept bundle preserves exact topological depth order in `memberPatches`. -/
theorem planConceptBundle_memberPatches_topo_sorted (resolution : ResolvedConceptName)
    (spec : ConceptBundleSpec) (plan : BundlePlan)
    (hPlan : planConceptBundle resolution spec = .planned plan) :
    plan.memberPatches.Pairwise (fun a b => a.topoDepth.val ≤ b.topoDepth.val) := by
  unfold planConceptBundle at hPlan
  cases hOut : resolution.outcome with
  | skippedCollision _ _ =>
    rw [hOut] at hPlan
    cases hPlan
  | resolved nm origin detail =>
    rw [hOut] at hPlan
    cases hPlan
    have hsorted := sortMembersTopological_depth_sorted spec.members
    exact List.pairwise_map.mpr (List.Pairwise.imp (fun {a b} h => h) hsorted)

/-- Build a monotonic `SyntaxPatch.ChangeSet` from a list of `BundleResult`s when `before`/`after`
    metrics satisfy `ChangeSetMonotonicity`. -/
def bundleResultsToChangeSet (filePath : NonEmptyText) (results : List BundleResult)
    (before after : ChangeSetMetrics) : Except String ChangeSet := do
  let patches := results.flatMap BundleResult.allPatches
  let disjoint ← DisjointPatches.fromList patches
  ChangeSet.parse [{ filePath := filePath, patches := disjoint }] before after

end AspergillusV2.Temper.Bundle
