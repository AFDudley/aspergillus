import Lean
import AspergillusV2.Types.Values
import AspergillusV2.Types.Values.Count
import AspergillusV2.KernelEnv
import AspergillusV2.TypeDoctrine
import AspergillusV2.Dedupe
import AspergillusV2.Fca

/-!
  Thin elaborated-`Lean.Expr` complexity facade (`AspergillusV2.ExprCompression`).
  Delegates all structural deduplication, near-miss anti-unification, Stitch MDL extraction,
  and structure field-bundle analysis strictly to the single authoritative cores:
  - `AspergillusV2.Dedupe` (Engines 1, 2, 3)
  - `AspergillusV2.Fca` (64-bit packed-bitset Ganter `NextClosure` + antichain `cover`)

  All legacy depth-8 string-schema and pairwise bundle scanners (`alphaNormalizeSchema`,
  `collectCandidatesAux`, `collectChainCandidates`, `normalizeChainSchema`,
  `analyzeStructFieldBundles`) are deleted atomically.

  Invariants:
  - Zero `IO`, zero `Lean.Json`, zero `partial`, zero `unsafe`, zero `sorry`,
    zero `native_decide`, standard axioms only.
  - Zero raw primitives (`String`, `Nat`, `Bool`, `Option`, ...) in any domain
    `structure` or `inductive` field.
  - All traversals over `Lean.Expr` terminate structurally (zero `partial`).
-/

namespace AspergillusV2.ExprCompression

open Lean
open AspergillusV2.Types.Values
open AspergillusV2.KernelEnv
open AspergillusV2.TypeDoctrine
open AspergillusV2.Dedupe
open AspergillusV2.Fca

/-! ### Closed domain types (zero raw primitives) -/

/-- Elaborated AST node-count complexity of a single user declaration. -/
structure DeclComplexity where
  declName   : NonEmptyText
  moduleName : NonEmptyText
  valueNodes : FiniteCount
  typeNodes  : FiniteCount
  deriving Repr, BEq, DecidableEq

/-- Ranked structural duplication / abstraction cluster projected from `AspergillusV2.Dedupe`. -/
structure AbstractionOpportunity where
  schemaKey        : NonEmptyText
  headSymbol       : NonEmptyText
  subtreeNodes     : PosNat
  occurrences      : PosNat
  estimatedSavings : FiniteCount
  sampleDecls      : List NonEmptyText
  deriving Repr, BEq, DecidableEq

/-- Canonical normalized field signature `(fieldName, typeSchema)` projected from `AspergillusV2.Fca`. -/
structure StructFieldSpec where
  fieldName  : NonEmptyText
  typeSchema : NonEmptyText
  deriving Repr, BEq, DecidableEq

/-- Ranked repeated multi-field bundle projected from `AspergillusV2.Fca.cover`. -/
structure StructFieldBundleOpportunity where
  bundleKey        : NonEmptyText
  fields           : List StructFieldSpec
  bundleFields     : PosNat
  occurrences      : PosNat
  estimatedSavings : FiniteCount
  sampleStructures : List NonEmptyText
  deriving Repr, BEq, DecidableEq

/-- Aggregated elaborated-`Expr` complexity and top ranked abstraction/bundle opportunities. -/
structure ElaborationComplexityReport where
  totalDecls                : FiniteCount
  totalValueNodes           : FiniteCount
  totalTypeNodes            : FiniteCount
  opportunities             : List AbstractionOpportunity
  structBundleOpportunities : List StructFieldBundleOpportunity := []
  deriving Repr, BEq, DecidableEq

/-! ### Pure structural `Expr` metrics -/

/-- Peel outer `.mdata` annotations structurally (delegates to `KernelEnv.peelMData`). -/
abbrev stripMData := peelMData

/-- Exact elaborated AST node count of `e` (pure structural recursion, zero fuel). -/
def exprNodeCount : Expr → Nat
  | .bvar _          => 1
  | .fvar _          => 1
  | .mvar _          => 1
  | .sort _          => 1
  | .const _ _       => 1
  | .lit _           => 1
  | .app f a         => 1 + exprNodeCount f + exprNodeCount a
  | .lam _ d b _     => 1 + exprNodeCount d + exprNodeCount b
  | .forallE _ d b _ => 1 + exprNodeCount d + exprNodeCount b
  | .letE _ t v b _  => 1 + exprNodeCount t + exprNodeCount v + exprNodeCount b
  | .mdata _ b       => 1 + exprNodeCount b
  | .proj _ _ b      => 1 + exprNodeCount b

/-- Every `Lean.Expr` contains at least one AST node. -/
theorem exprNodeCount_pos (e : Expr) : 0 < exprNodeCount e := by
  cases e <;> simp only [exprNodeCount] <;> omega

/-- Estimated node savings from factoring out a subtree of size `subtreeNodes`
    appearing `occurrences` times into one shared combinator. -/
def estimatedSavingsCalc (occurrences subtreeNodes : Nat) : Nat :=
  (occurrences - 1) * subtreeNodes

/-- Estimated field-declaration savings from factoring out a shared `bundleFields`-field
    bundle appearing across `occurrences` sibling `structure` declarations. -/
abbrev structBundleSavingsCalc := estimatedSavingsCalc

/-- True iff `nm` is a compiler-, equation-compiler-, or recursor-generated auxiliary declaration. -/
def isAuxDeclName (nm : Name) : Bool :=
  let u := userName nm
  u.hasMacroScopes || hasAuxComponent u

/-! ### Projection from authoritative `Dedupe` and `Fca` reports -/

private def dedupSortedTexts (xs : List NonEmptyText) : List NonEmptyText :=
  let sorted := xs.mergeSort fun a b => a.raw ≤ b.raw
  (sorted.foldl (init := (({} : Std.HashSet String), ([] : List NonEmptyText))) fun (seen, acc) x =>
    if seen.contains x.raw then (seen, acc)
    else (seen.insert x.raw, x :: acc)).2.reverse

private def ordLe (o : Ordering) (tie : Bool) : Bool :=
  match o with
  | .lt => true
  | .gt => false
  | .eq => tie

private def opportunityOrder (a b : AbstractionOpportunity) : Bool :=
  ordLe ((compare b.estimatedSavings.val a.estimatedSavings.val).then <|
         (compare b.subtreeNodes.val a.subtreeNodes.val).then <|
          (compare b.occurrences.val a.occurrences.val).then <|
           compare a.headSymbol.raw b.headSymbol.raw)
    (a.schemaKey.raw ≤ b.schemaKey.raw)

private def structBundleOrder (a b : StructFieldBundleOpportunity) : Bool :=
  ordLe ((compare b.estimatedSavings.val a.estimatedSavings.val).then <|
         (compare b.bundleFields.val a.bundleFields.val).then <|
          compare b.occurrences.val a.occurrences.val)
    (a.bundleKey.raw ≤ b.bundleKey.raw)

private def declTupleOrder (a b : Name × Name × Expr × Expr) : Bool :=
  let am := a.2.1.toString
  let bm := b.2.1.toString
  if am != bm then am < bm else a.1.toString ≤ b.1.toString

/-- Collect deterministic user `defnInfo` / `thmInfo` declarations in `targetModules`. -/
private def collectTargetDecls (env : Environment) (targetModules : List Name) :
    List (Name × Name × Expr × Expr) :=
  let modSet : Std.HashSet Name := targetModules.foldl (fun s m => s.insert m) {}
  let raw := foldConstants env ([] : List (Name × Name × Expr × Expr)) fun acc nm ci =>
    match moduleNameOf env nm with
    | some mn =>
      if modSet.contains mn && !isAuxDeclName nm then
        match ci with
        | .defnInfo dv => (nm, mn, dv.value, dv.type) :: acc
        | .thmInfo tv  => (nm, mn, tv.value, tv.type) :: acc
        | _            => acc
      else acc
    | none => acc
  raw.mergeSort declTupleOrder

/-- Per-declaration elaborated complexity breakdown for all user declarations in `targetModules`. -/
def analyzeDeclComplexities (env : Environment) (targetModules : List Name) :
    List DeclComplexity :=
  (collectTargetDecls env targetModules).map fun (nm, mn, val, ty) =>
    { declName   := NonEmptyText.ofOr "<decl>" (userName nm).toString
      moduleName := NonEmptyText.ofOr "<module>" mn.toString
      valueNodes := FiniteCount.saturate (exprNodeCount val)
      typeNodes  := FiniteCount.saturate (exprNodeCount ty) }

/-- Project `AspergillusV2.Fca` antichain concepts over `structure` fields into
    `StructFieldBundleOpportunity` records (zero parallel bundle scanner). -/
private def projectFcaStructBundles (env : Environment) (modTexts : List NonEmptyText)
    (minBundleFields maxOpportunities : Nat) : List StructFieldBundleOpportunity :=
  let sctx := buildStructFieldContext env modTexts
  let concepts := cover (concepts2Plus sctx.ctx)
  let raw :=
    concepts.filterMap fun c =>
      let allAttrs : List StructFieldAttr :=
        (List.range sctx.attrs.size).filterMap fun i =>
          if c.intent.get i then sctx.attrs[i]? else none
      -- Prefer exact field stems when present so camelCase prefix views do not double-count.
      let exactAttrs := allAttrs.filter fun a => a.kind == .exactStem
      let chosenAttrs := if exactAttrs.length ≥ minBundleFields then exactAttrs else allAttrs
      let sortedAttrs := chosenAttrs.mergeSort fun a b =>
        if a.stem.raw != b.stem.raw then a.stem.raw < b.stem.raw
        else a.typeHash.val ≤ b.typeHash.val
      let supporters : List NonEmptyText :=
        (List.range sctx.objects.size).filterMap fun g =>
          if c.extent.get g then sctx.objects[g]? else none
      if hLen : minBundleFields ≤ sortedAttrs.length ∧ 0 < sortedAttrs.length then
        if hOcc : 2 ≤ supporters.length then
          let fieldSpecs : List StructFieldSpec :=
            sortedAttrs.map fun a => {
              fieldName  := a.stem
              typeSchema := NonEmptyText.ofOr "0" s!"#{a.typeHash.val}"
            }
          let bKey := "; ".intercalate (sortedAttrs.map fun a => s!"{a.stem.raw}:#{a.typeHash.val}")
          some {
            bundleKey        := NonEmptyText.ofOr "<bundle>" bKey
            fields           := fieldSpecs
            bundleFields     := PosNat.ofProof sortedAttrs.length hLen.2
            occurrences      := PosNat.ofProof supporters.length (by omega)
            estimatedSavings := FiniteCount.saturate (structBundleSavingsCalc supporters.length sortedAttrs.length)
            sampleStructures := (dedupSortedTexts supporters).take 10
          }
        else none
      else none
  (raw.mergeSort structBundleOrder).take maxOpportunities

/-- Project `AspergillusV2.Dedupe` results (Engines 1, 2, 3) into `AbstractionOpportunity` records. -/
private def projectDedupeOpportunities (rep : DedupeReport) (minSubtreeNodes : Nat) :
    List AbstractionOpportunity :=
  let fromExactDefs : List AbstractionOpportunity :=
    rep.exactDefClones.filterMap fun g =>
      if hOcc : 2 ≤ g.members.length then
        if g.irNodes.val < minSubtreeNodes then none
        else
          let key := s!"exact:{g.merkleHash.val}"
          some {
            schemaKey        := NonEmptyText.ofOr "_" key
            headSymbol       := NonEmptyText.ofLiteral "exactDef"
            subtreeNodes     := g.irNodes
            occurrences      := PosNat.ofProof g.members.length (by omega)
            estimatedSavings := FiniteCount.saturate (estimatedSavingsCalc g.members.length g.irNodes.val)
            sampleDecls      := (dedupSortedTexts (g.members.map (·.declName))).take 10
          }
      else none
  let fromNearMiss : List AbstractionOpportunity :=
    rep.nearMissClusters.filterMap fun cl =>
      if cl.sharedNodes.val < minSubtreeNodes then none
      else
        let insts : List AntiUnify.CallSiteInstance := cl.instances
        let hPos : 0 < insts.length := by simp [insts]
        let key := renderSkeletonKey cl.skeleton
        some {
          schemaKey        := NonEmptyText.ofOr "_" key
          headSymbol       := NonEmptyText.ofLiteral "nearMiss"
          subtreeNodes     := cl.sharedNodes
          occurrences      := PosNat.ofProof insts.length hPos
          estimatedSavings := FiniteCount.saturate cl.netSavings.val
          sampleDecls      := (dedupSortedTexts (insts.map (·.member.declName))).take 10
        }
  let fromStitch : List AbstractionOpportunity :=
    rep.stitchAbstractions.filterMap fun sa =>
      if sa.sharedNodes.val < minSubtreeNodes then none
      else
        let sites : List Stitch.StitchSite := sa.sites
        let hPos : 0 < sites.length := by simp [sites]
        let key := renderSkeletonKey sa.skeleton
        some {
          schemaKey        := NonEmptyText.ofOr "_" key
          headSymbol       := NonEmptyText.ofLiteral "stitch"
          subtreeNodes     := sa.sharedNodes
          occurrences      := PosNat.ofProof sites.length hPos
          estimatedSavings := FiniteCount.saturate sa.netSavings.val
          sampleDecls      := (dedupSortedTexts (sites.map (·.member.declName))).take 10
        }
  fromExactDefs ++ fromNearMiss ++ fromStitch

/-- Analyze elaborated `Lean.Expr` complexity and delegate deduplication + bundle discovery
    to `AspergillusV2.Dedupe` (Engines 1, 2, 3) and `AspergillusV2.Fca` (`concepts2Plus`/`cover`). -/
def analyzeEnvironmentComplexity (env : Environment) (targetModules : List Name)
    (minSubtreeNodes : Nat := 4) (maxOpportunities : Nat := 25) :
    ElaborationComplexityReport :=
  let decls := collectTargetDecls env targetModules
  let (totalVal, totalTy) :=
    decls.foldl (init := (0, 0)) fun (accVal, accTy) (_, _, val, ty) =>
      (accVal + exprNodeCount val, accTy + exprNodeCount ty)
  let modTexts := targetModules.map fun m => NonEmptyText.ofOr "<module>" m.toString
  let dedupeRep := analyzeDedupe env modTexts
  let opps := projectDedupeOpportunities dedupeRep minSubtreeNodes
  let sortedOpps := (opps.mergeSort opportunityOrder).take maxOpportunities
  let structBundles := projectFcaStructBundles env modTexts 2 maxOpportunities
  { totalDecls                := FiniteCount.saturate decls.length
    totalValueNodes           := FiniteCount.saturate totalVal
    totalTypeNodes            := FiniteCount.saturate totalTy
    opportunities             := sortedOpps
    structBundleOpportunities := structBundles }

/-! ### Kernel theorems (standard axioms only, zero `sorry`) -/

@[simp] theorem exprNodeCount_bvar (i : Nat) : exprNodeCount (.bvar i) = 1 := rfl
@[simp] theorem exprNodeCount_const (nm : Name) (lvls : List Level) :
    exprNodeCount (.const nm lvls) = 1 := rfl
@[simp] theorem exprNodeCount_app (f a : Expr) :
    exprNodeCount (.app f a) = 1 + exprNodeCount f + exprNodeCount a := rfl
@[simp] theorem exprNodeCount_mdata (m : MData) (b : Expr) :
    exprNodeCount (.mdata m b) = 1 + exprNodeCount b := rfl

/-- Stripping outer `.mdata` wrappers never increases `exprNodeCount`. -/
theorem exprNodeCount_stripMData_le (e : Expr) :
    exprNodeCount (stripMData e) ≤ exprNodeCount e := by
  induction e with
  | mdata _ inner ih =>
    simp only [stripMData, peelMData, exprNodeCount] at ih ⊢
    omega
  | _ => exact Nat.le_refl _

@[simp] theorem estimatedSavingsCalc_def (occ nodes : Nat) :
    estimatedSavingsCalc occ nodes = (occ - 1) * nodes := rfl

/-- Estimated deduplication savings never exceed the total node footprint across all occurrences. -/
theorem estimatedSavings_le_total (occ nodes : Nat) :
    estimatedSavingsCalc occ nodes ≤ occ * nodes := by
  unfold estimatedSavingsCalc
  exact Nat.mul_le_mul_right nodes (Nat.sub_le occ 1)

/-- Estimated deduplication savings are monotone in both occurrence count and subtree size. -/
theorem estimatedSavings_monotone {occ1 occ2 nodes1 nodes2 : Nat}
    (hOcc : occ1 ≤ occ2) (hNodes : nodes1 ≤ nodes2) :
    estimatedSavingsCalc occ1 nodes1 ≤ estimatedSavingsCalc occ2 nodes2 := by
  unfold estimatedSavingsCalc
  exact Nat.mul_le_mul (Nat.sub_le_sub_right hOcc 1) hNodes

/-- Any repeated non-empty subtree (`occ ≥ 2`, `nodes > 0`) yields strictly positive savings. -/
theorem estimatedSavings_pos {occ nodes : Nat} (hOcc : 2 ≤ occ) (hNodes : 0 < nodes) :
    0 < estimatedSavingsCalc occ nodes := by
  unfold estimatedSavingsCalc
  exact Nat.mul_pos (by omega) hNodes

/-- Returned abstraction opportunities are bounded by `maxOpportunities`. -/
theorem analyzeEnvironmentComplexity_opportunities_le
    (env : Environment) (targetModules : List Name) (minSubtreeNodes maxOpportunities : Nat) :
    (analyzeEnvironmentComplexity env targetModules minSubtreeNodes maxOpportunities).opportunities.length ≤
      maxOpportunities := by
  unfold analyzeEnvironmentComplexity
  exact List.length_take_le _ _

end AspergillusV2.ExprCompression
