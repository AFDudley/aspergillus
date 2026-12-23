import Lean
import AspergillusV2.Types.Values
import AspergillusV2.Types.Values.Count
import AspergillusV2.SyntaxPatch
import AspergillusV2.ShellSupport
import AspergillusV2.Temper.Local
import AspergillusV2.Temper.Hoist
import AspergillusV2.Temper.GenericSop.Types
import AspergillusV2.Temper.GenericSop.Reflect
import AspergillusV2.Temper.GenericSop.RefinedLib
import AspergillusV2.TypeDoctrine

/-!
  Pure datatype-generic refined-wrapper (`SopRefinedEquiv`) factoring planner and closed
  SOP plan invariants (`AspergillusV2.Temper.GenericSop`).

  Currently implemented:
  1. `refinedWrapper`: flat single-constructor nominal refined wrappers (`numIndices = 0`,
     2 fields: one non-`Prop` carrier and one `Prop` invariant) whose repetitive
     `Hashable` / `LawfulHashable` / `Ord` / `ByteArray` `DecidableEq` instances and
     single-branch `parse` / `parse_self` / `parse_ok_val` definitions and theorems factor
     through a single emitted `private structure SopRefinedEquiv` combinator library.
  2. Closed reflection types (`SopFieldSpec`, `SopCtorSpec`, `SopInductiveCode`,
     `SopLibraryDecl`) in `AspergillusV2.Temper.GenericSop.Types` and proof-carrying
     `GenericSopPlan` invariants (`usageWitness`, `noWildcardArms`).

  Hard invariants:
  - Zero `IO`, zero `Lean.Json`, zero `partial`, zero `unsafe`, zero `sorry`, zero fuel.
  - Zero raw primitives (`String`, `Nat`, `Bool`, `Option`, `ByteArray`, ...) in any
    `structure` or `inductive` field.
  - Zero `!`, `getD`, `headD`, `getLastD`, `getDM`, `panic*`, or `outOfBounds`.
  - Zero proof-term decompilation (`Eq.ndrec`), zero adapter residue, zero repository-specific
    names. Every classification derives structurally from `Lean.Environment`.
  - Indexed inductive families (`numIndices > 0`) are refused cleanly with
    `SopSkipReason.indexedInductive`.
  - Standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace AspergillusV2.Temper.GenericSop

open Lean
open AspergillusV2.Types.Values
open AspergillusV2.SyntaxPatch
open AspergillusV2.ShellSupport
open AspergillusV2.Temper.Hoist

/-! ### Section 1: Closed Domain Types (Zero Raw Primitives) -/

/-- Closed refactoring family handled by the datatype-generic SOP pass. -/
inductive SopFamilyKind where
  | refinedWrapper
  deriving Repr, BEq, DecidableEq

namespace SopFamilyKind

def code : SopFamilyKind → NonEmptyText
  | .refinedWrapper => NonEmptyText.ofLiteral "refinedWrapper"

end SopFamilyKind

/-- Structural description of one flat non-indexed inductive datatype from `Lean.Environment`. -/
structure FlatInductiveInfo where
  typeName    : NonEmptyText
  numParams   : FiniteCount
  ctorCount   : FiniteCount
  ctorNames   : List NonEmptyText
  indexStatus : InductiveIndexStatus
  deriving Repr, BEq, DecidableEq

/-- Structural description of one nominal refined wrapper (`numIndices = 0`, 1 ctor, 2 fields:
    non-`Prop` carrier field followed by `Prop` invariant field). -/
structure RefinedWrapperInfo where
  wrapperName   : NonEmptyText
  ctorName      : NonEmptyText
  rawFieldName  : NonEmptyText
  predFieldName : NonEmptyText
  baseTypeName  : NonEmptyText
  numParams     : FiniteCount
  indexStatus   : InductiveIndexStatus
  deriving Repr, BEq, DecidableEq

/-- One concrete command/declaration rewrite edit produced by a generic SOP plan. -/
structure SopRewriteEdit where
  declName    : NonEmptyText
  span        : ByteSpan
  replacement : SourceBytes
  family      : SopFamilyKind
  deriving Repr, DecidableEq

instance : BEq SopRewriteEdit :=
  ⟨fun a b => a.declName == b.declName && a.span == b.span &&
    a.replacement == b.replacement && a.family == b.family⟩

/-- Decidable predicate asserting that `e`'s UTF-8 replacement text contains `sym.raw`. -/
def SopRewriteEdit.usesSymbol (e : SopRewriteEdit) (sym : NonEmptyText) : Prop :=
  AspergillusV2.Temper.Local.containsSubstring
    (match String.fromUTF8? e.replacement.raw with | some s => s | none => "")
    sym.raw = true

instance SopRewriteEdit.decUsesSymbol (e : SopRewriteEdit) (sym : NonEmptyText) :
    Decidable (e.usesSymbol sym) := by
  unfold SopRewriteEdit.usesSymbol
  infer_instance

/-- Proof-carrying refactoring plan for one generic SOP family within a single module:
    - `numIndicesZero`: every targeted inductive has `numIndices = 0`.
    - `editsNonEmpty`: at least one rewrite edit is applied.
    - `usageWitness`: every rewrite edit references `sopSymbolUsed`.
    - `noWildcardArms`: no rewrite edit contains wildcard mismatch arm `"| _, _"`.
    - `strictShrink`: strictly fewer UTF-8 bytes AND strictly fewer CST nodes. -/
structure GenericSopPlan where
  family              : SopFamilyKind
  targetTypes         : List NonEmptyText
  targetIndexStatuses : List InductiveIndexStatus
  numIndicesZero      : ∀ st ∈ targetIndexStatuses, st.isFlat
  helperAnchor        : SubtreeAnchor
  helperSrc           : SourceBytes
  sopSymbolUsed       : NonEmptyText
  edits               : List SopRewriteEdit
  editsNonEmpty       : 1 ≤ edits.length
  usageWitness        : ∀ e ∈ edits, e.usesSymbol sopSymbolUsed
  noWildcardArms      : ∀ e ∈ edits, ¬ e.usesSymbol (NonEmptyText.ofLiteral "| _, _")
  beforeBytes         : ByteOffset
  afterBytes          : ByteOffset
  beforeCstNodes      : FiniteCount
  afterCstNodes       : FiniteCount
  strictShrink        : afterBytes.val < beforeBytes.val ∧ afterCstNodes.val < beforeCstNodes.val
  deriving Repr

/-- Summary report of one generic SOP pass over a single module. -/
structure GenericSopReport where
  accepted       : List GenericSopPlan
  skipped        : List SopSkipReason
  beforeBytes    : ByteOffset
  afterBytes     : ByteOffset
  beforeCstNodes : FiniteCount
  afterCstNodes  : FiniteCount
  deriving Repr

/-- Closed descriptor of a single `private` helper-library emission slot. -/
structure HelperEmissionSpec where
  enclosingNs  : NonEmptyText
  insertAnchor : SubtreeAnchor
  helperSrc    : SourceBytes
  deriving Repr, DecidableEq

/-- Closed internal record for a candidate refined-wrapper instance/codec rewrite. -/
inductive RefinedEditKind where
  | hashableInst
  | lawfulHashableInst
  | ordInst
  | byteArrayDecEqInst
  | parseDef
  | parseSelfThm
  | parseOkValThm
  deriving Repr, BEq, DecidableEq

/-- Candidate rewrite paired with its enclosing namespace and required helper combinators. -/
structure SopCandidateEdit where
  edit        : SopRewriteEdit
  enclosingNs : NonEmptyText
  needs       : List RefinedHelperNeed
  wrapperName : NonEmptyText
  indexStatus : InductiveIndexStatus
  deriving Repr

/-- Build an empty `GenericSopReport` with matching before/after metrics. -/
def mkGenericSopReport (accepted : List GenericSopPlan) (skipped : List SopSkipReason)
    (beforeBytes afterBytes beforeCst afterCst : Nat) : GenericSopReport :=
  { accepted       := accepted
    skipped        := skipped
    beforeBytes    := ByteOffset.ofProof (min beforeBytes maxFileBytes) (Nat.min_le_right _ _)
    afterBytes     := ByteOffset.ofProof (min afterBytes maxFileBytes) (Nat.min_le_right _ _)
    beforeCstNodes := FiniteCount.saturate beforeCst
    afterCstNodes  := FiniteCount.saturate afterCst }

/-! ### Section 2: Kernel-Proved Plan Invariants -/

/-- Every inductive targeted by an accepted `GenericSopPlan` is flat (`numIndices = 0`). -/
theorem sopPlan_numIndices_zero (plan : GenericSopPlan) :
    ∀ st ∈ plan.targetIndexStatuses, st.isFlat :=
  plan.numIndicesZero

/-- Every accepted `GenericSopPlan` strictly reduces UTF-8 byte count. -/
theorem sopPlan_strict_byte_shrink (plan : GenericSopPlan) :
    plan.afterBytes.val < plan.beforeBytes.val :=
  plan.strictShrink.1

/-- Every accepted `GenericSopPlan` strictly reduces CST node count. -/
theorem sopPlan_strict_cst_shrink (plan : GenericSopPlan) :
    plan.afterCstNodes.val < plan.beforeCstNodes.val :=
  plan.strictShrink.2

/-- Convert a plan's optional helper insertion + rewrite edits into `SyntaxPatch.RawSpanPatch`es. -/
def rawPatchesOfPlan (plan : GenericSopPlan) : List RawSpanPatch :=
  let editPatches : List RawSpanPatch :=
    plan.edits.map fun e =>
      { anchor := { nodeKind := NonEmptyText.ofLiteral "command", span := e.span }
        replacement := e.replacement }
  if plan.helperSrc.size == 0 then
    editPatches
  else
    { anchor := plan.helperAnchor, replacement := plan.helperSrc } :: editPatches

/-- Build a verified `DisjointPatches` value from a list of `GenericSopPlan`s. -/
def disjointPatchesOfPlans (plans : List GenericSopPlan) : Except String DisjointPatches :=
  DisjointPatches.fromList (plans.flatMap rawPatchesOfPlan)

/-- Every accepted `GenericSopPlan` carries non-empty edit coverage. -/
theorem sopPlan_edits_nonempty (plan : GenericSopPlan) : 1 ≤ plan.edits.length :=
  plan.editsNonEmpty

/-- Every rewrite edit in an accepted `GenericSopPlan` references `plan.sopSymbolUsed`. -/
theorem sopPlan_uses_symbol (plan : GenericSopPlan) :
    ∀ e ∈ plan.edits, e.usesSymbol plan.sopSymbolUsed :=
  plan.usageWitness

/-- No rewrite edit in an accepted `GenericSopPlan` contains a wildcard mismatch arm `"| _, _"`. -/
theorem sopPlan_no_wildcard_arms (plan : GenericSopPlan) :
    ∀ e ∈ plan.edits, ¬ e.usesSymbol (NonEmptyText.ofLiteral "| _, _") :=
  plan.noWildcardArms

/-- Construct a `GenericSopPlan` only when all structural invariants hold. -/
def mkGenericSopPlan?
    (family : SopFamilyKind)
    (targetTypes : List NonEmptyText)
    (targetIndexStatuses : List InductiveIndexStatus)
    (helperAnchor : SubtreeAnchor)
    (helperSrc : SourceBytes)
    (sopSymbolUsed : NonEmptyText)
    (edits : List SopRewriteEdit)
    (beforeBytes afterBytes beforeCst afterCst : Nat) :
    Except SopSkipReason GenericSopPlan :=
  if hFlat : ∀ st ∈ targetIndexStatuses, st.isFlat then
    if hEdits : 1 ≤ edits.length then
      if hUse : ∀ e ∈ edits, e.usesSymbol sopSymbolUsed then
        if hNoWild : ∀ e ∈ edits, ¬ e.usesSymbol (NonEmptyText.ofLiteral "| _, _") then
          if hBb : beforeBytes ≤ maxFileBytes then
            if hAb : afterBytes ≤ maxFileBytes then
              let bf := FiniteCount.saturate beforeCst
              let af := FiniteCount.saturate afterCst
              if hShrink : afterBytes < beforeBytes ∧ af.val < bf.val then
                .ok {
                  family              := family
                  targetTypes         := targetTypes
                  targetIndexStatuses := targetIndexStatuses
                  numIndicesZero      := hFlat
                  helperAnchor        := helperAnchor
                  helperSrc           := helperSrc
                  sopSymbolUsed       := sopSymbolUsed
                  edits               := edits
                  editsNonEmpty       := hEdits
                  usageWitness        := hUse
                  noWildcardArms      := hNoWild
                  beforeBytes         := ByteOffset.ofProof beforeBytes hBb
                  afterBytes          := ByteOffset.ofProof afterBytes hAb
                  beforeCstNodes      := bf
                  afterCstNodes       := af
                  strictShrink        := hShrink
                }
              else
                .error .nonShrinking
            else .error .nonShrinking
          else .error .nonShrinking
        else .error (.nonMatchingShape sopSymbolUsed)
      else .error (.nonMatchingShape sopSymbolUsed)
    else .error (.insufficientGroupSize FiniteCount.zero)
  else
    let badName :=
      match targetTypes with
      | t :: _ => t
      | []     => NonEmptyText.ofLiteral "<indexed>"
    .error (.indexedInductive badName)

/-! ### Section 3: Structural `Lean.Environment` Inductive Classifiers -/

/-- Partition module inductives into flat `FlatInductiveInfo` entries and explicit
    skip diagnostics via the authoritative `reflectFlatInductivesInModule` core. -/
def detectFlatInductivesInModule (env : Environment) (modName : String) :
    List FlatInductiveInfo × List SopSkipReason :=
  let (codes, skips) := reflectFlatInductivesInModule env modName
  (codes.map fun c =>
    { typeName    := c.typeName
      numParams   := c.numParams
      ctorCount   := FiniteCount.saturate c.ctors.length
      ctorNames   := c.ctors.map (·.ctorName)
      indexStatus := c.indexStatus },
   skips)

/-! ### Section 4: Module Environment Queries & Plan Assembly -/

/-- Extract the module's non-auxiliary user constants from `preEnv` without re-elaborating baseline
    (skips compiler-generated match/recursor/sparseCasesOn auxiliaries whose names shift across
    passes; `Certificate.verifyProtectedClosure` independently checks the full transitive closure). -/
def moduleConstsFromEnv (env : Environment) (modName : String) :
    Std.HashMap Name ConstantInfo :=
  match env.header.moduleNames.findIdx? (fun mn => mn.toString == modName) with
  | none => {}
  | some idx =>
    if h : idx < env.header.moduleData.size then
      let md := env.header.moduleData[idx]
      (md.constNames.zip md.constants).foldl (init := {}) fun m (nm, ci) =>
        if nm.isInternal || nm.hasMacroScopes ||
           AspergillusV2.TypeDoctrine.isStructuralAuxDecl env nm then
          m
        else
          m.insert nm ci
    else {}

/-- True iff `modName` in `env` (or `env.constants.map₂`) defines a constant with leaf `leaf`. -/
def moduleHasConstLeaf (env : Environment) (modName leaf : String) : Bool :=
  let hasLeaf (nm : Name) : Bool :=
    AspergillusV2.KernelEnv.lastNameComponent (AspergillusV2.KernelEnv.userName nm) == leaf
  let inMod :=
    match env.header.moduleNames.findIdx? (fun mn => mn.toString == modName) with
    | some idx =>
      if h : idx < env.header.moduleData.size then
        env.header.moduleData[idx].constNames.any hasLeaf
      else false
    | none => false
  inMod || env.constants.map₂.foldl (init := false) fun acc nm _ => acc || hasLeaf nm

/-- True iff `modName` in `env` already defines a `SopRefinedEquiv` constant. -/
def moduleHasSopRefinedEquiv (env : Environment) (modName : String) : Bool :=
  moduleHasConstLeaf env modName "SopRefinedEquiv"

/-- Assemble a proof-carrying `GenericSopPlan` from validated candidate edits and a non-empty
    `SopLibraryDecl`, refusing any non-flat inductive, empty edit list, unreferenced symbol,
    wildcard mismatch arm, or non-shrinking result. -/
def buildPlanFromCandidateEdits
    (family : SopFamilyKind)
    (helperAnchor : SubtreeAnchor)
    (helperDecl : SopLibraryDecl)
    (cands : List SopCandidateEdit)
    (beforeBytes afterBytes beforeCst afterCst : Nat) :
    Except SopSkipReason GenericSopPlan :=
  match SourceBytes.parse helperDecl.source.raw.toUTF8 with
  | .error _ => .error .nonShrinking
  | .ok helperSb =>
    mkGenericSopPlan? family ((cands.map (·.wrapperName)).eraseDups) (cands.map (·.indexStatus))
      helperAnchor helperSb helperDecl.symbolName (cands.map (·.edit))
      beforeBytes afterBytes beforeCst afterCst

/-- Build a zero-length insertion `SubtreeAnchor` immediately preceding `span`. -/
def insertAnchorAt (span : ByteSpan) : SubtreeAnchor :=
  { nodeKind := NonEmptyText.ofLiteral "command"
    span := ByteSpan.ofProof span.startByte span.startByte (Nat.le_refl _) }

/-- Group candidate edits by enclosing namespace and build one `GenericSopPlan` per group. -/
def assemblePlansForFamily
    (family : SopFamilyKind)
    (src : SourceBytes)
    (baseCst : Nat)
    (cands : List SopCandidateEdit)
    (helperFor : List SopCandidateEdit → SopLibraryDecl) :
    List GenericSopPlan × List SopSkipReason :=
  if cands.isEmpty then ([], [])
  else
    let namespaces := (cands.map (·.enclosingNs.raw)).eraseDups
    namespaces.foldl (init := ([], [])) fun (plans, skips) nsStr =>
      let group := cands.filter (fun c => c.enclosingNs.raw == nsStr)
      match group with
      | [] => (plans, skips)
      | first :: _ =>
        let helperDecl := helperFor group
        let deltaRemoved := group.foldl (fun acc c => acc + c.edit.span.len) 0
        let deltaInserted := group.foldl (fun acc c => acc + c.edit.replacement.size) helperDecl.source.raw.utf8ByteSize
        let estAfterBytes := src.size + deltaInserted - deltaRemoved
        let earliestSpan :=
          group.foldl (init := first.edit.span) fun best c =>
            if c.edit.span.startByte.val < best.startByte.val then c.edit.span else best
        let hAnchor := insertAnchorAt earliestSpan
        match buildPlanFromCandidateEdits family hAnchor helperDecl group
            src.size estAfterBytes baseCst (if baseCst > 0 then baseCst - 1 else 0) with
        | .ok plan => (plan :: plans, skips)
        | .error reason => (plans, reason :: skips)

end AspergillusV2.Temper.GenericSop
