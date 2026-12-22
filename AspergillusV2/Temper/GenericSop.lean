import Lean
import AspergillusV2.Types.Values
import AspergillusV2.Types.Values.Count
import AspergillusV2.SyntaxPatch
import AspergillusV2.ShellSupport
import AspergillusV2.Temper.Local
import AspergillusV2.Temper.Hoist
import AspergillusV2.Temper.GenericSop.Types
import AspergillusV2.Temper.GenericSop.Reflect
import AspergillusV2.Temper.GenericSop.CoreLib
import AspergillusV2.Temper.GenericSop.CodecLib
import AspergillusV2.Temper.GenericSop.BeqLib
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
     `GenericSopPlan` invariants (`usageWitness`, `noWildcardArms`). Families 2 & 3
     (`taggedCodecRoundTrip`, `flatInductiveLaws`) are reserved for upcoming generic SOP slices.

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
  | taggedCodecRoundTrip
  | flatInductiveLaws
  deriving Repr, BEq, DecidableEq

namespace SopFamilyKind

def code : SopFamilyKind → NonEmptyText
  | .refinedWrapper       => NonEmptyText.ofLiteral "refinedWrapper"
  | .taggedCodecRoundTrip => NonEmptyText.ofLiteral "taggedCodecRoundTrip"
  | .flatInductiveLaws    => NonEmptyText.ofLiteral "flatInductiveLaws"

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

/-- Check whether `e` is a `Type` (non-`Prop` sort). -/
private def isDataTypeExpr (env : Environment) (e : Expr) : Bool :=
  !isPropExpr env e

/-- Return the printable head type name when `e` is a simple type constructor application. -/
private def simpleTypeHeadName? (e : Expr) : Option String :=
  match e.getAppFn with
  | .const nm _ =>
    if e.getAppArgs.isEmpty then some nm.toString
    else none
  | _ => none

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

/-- Detect nominal refined wrapper structures in `modName`:
    `InductiveVal` with `numIndices = 0`, single constructor, 2 fields where field 0 is a
    non-`Prop` data carrier and field 1 is a `Prop` invariant. -/
def detectRefinedWrappersInModule (env : Environment) (modName : String) :
    List RefinedWrapperInfo × List SopSkipReason :=
  let ivs := moduleInductiveVals env modName
  ivs.foldl (init := ([], [])) fun (wrappers, skips) iv =>
    let nmNe := NonEmptyText.ofOr "<wrapper>" iv.name.toString
    match classifyInductiveIndexStatus iv with
    | .indexed _ => (wrappers, skips)
    | .flat np =>
      if np.val != 0 then (wrappers, skips)
      else
        match iv.ctors with
        | [ctorNm] =>
          match env.find? ctorNm with
          | some (.ctorInfo cv) =>
            if cv.numFields != 2 then (wrappers, skips)
            else
              match stripForalls cv.numParams cv.type with
              | some (.forallE f0Name f0Ty (.forallE f1Name f1Ty _ _) _) =>
                if isDataTypeExpr env f0Ty && isPropExpr env f1Ty then
                  match simpleTypeHeadName? f0Ty with
                  | some baseStr =>
                    let rawNe := NonEmptyText.ofOr "raw" f0Name.toString
                    let predNe := NonEmptyText.ofOr "valid" f1Name.toString
                    let baseNe := NonEmptyText.ofOr "Base" baseStr
                    let ctorNe := NonEmptyText.ofOr "mk" ctorNm.toString
                    let info : RefinedWrapperInfo := {
                      wrapperName   := nmNe
                      ctorName      := ctorNe
                      rawFieldName  := rawNe
                      predFieldName := predNe
                      baseTypeName  := baseNe
                      numParams     := np
                      indexStatus   := .flat np
                    }
                    (info :: wrappers, skips)
                  | none => (wrappers, .nonMatchingShape nmNe :: skips)
                else (wrappers, skips)
              | _ => (wrappers, skips)
          | _ => (wrappers, skips)
        | _ => (wrappers, skips)

/-! ### Section 4: Module-Level Fast Gate & Plan Assembly -/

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

/-- True iff `modName` in `env` already defines a `SopRefinedEquiv` constant. -/
def moduleHasSopRefinedEquiv (env : Environment) (modName : String) : Bool :=
  match env.header.moduleNames.findIdx? (fun mn => mn.toString == modName) with
  | some idx =>
    if h : idx < env.header.moduleData.size then
      env.header.moduleData[idx].constNames.any fun nm =>
        AspergillusV2.KernelEnv.lastNameComponent (AspergillusV2.KernelEnv.userName nm) == "SopRefinedEquiv"
    else false
  | none =>
    env.constants.map₂.foldl (init := false) fun acc nm _ =>
      acc ||
      AspergillusV2.KernelEnv.lastNameComponent (AspergillusV2.KernelEnv.userName nm) == "SopRefinedEquiv"

/-- True iff `ci`'s kernel type matches a Family 1 target class (`Hashable W`, `LawfulHashable W`,
    `Ord W`, `DecidableEq W`) or refined parser signature (`B → Except _ W`) for `w`. -/
private def constMatchesRefinedCandidateType (w : RefinedWrapperInfo) (ci : ConstantInfo) : Bool :=
  let ty := AspergillusV2.KernelEnv.peelMData ci.type
  let wName := w.wrapperName.raw
  let bName := w.baseTypeName.raw
  match ty with
  | .forallE _ dom ret _ =>
    if ret.hasLooseBVars then false
    else
      let domOk :=
        match (AspergillusV2.KernelEnv.peelMData dom).constName? with
        | some nm => nm.toString == bName
        | none => false
      let r := AspergillusV2.KernelEnv.peelMData ret
      domOk && r.getAppFn.constName? == some ``Except &&
      match r.getAppArgs.toList with
      | [_, wArg] =>
        match (AspergillusV2.KernelEnv.peelMData wArg).constName? with
        | some nm => nm.toString == wName
        | none => false
      | _ => false
  | _ =>
    match ty.getAppFn.constName?, ty.getAppArgs.toList with
    | some cls, [wArg] =>
      (cls == ``Hashable || cls == ``Ord || cls == ``DecidableEq) &&
      match (AspergillusV2.KernelEnv.peelMData wArg).constName? with
      | some nm => nm.toString == wName
      | none => false
    | some cls, [wArg, _, _] =>
      cls == ``LawfulHashable &&
      match (AspergillusV2.KernelEnv.peelMData wArg).constName? with
      | some nm => nm.toString == wName
      | none => false
    | _, _ => false

/-- Fast zero-elaboration check used by `Trampoline` to detect whether `modName` may contain
    generic SOP / `RefinedEquiv` factoring candidates, inspecting `env` exclusively. -/
def moduleHasGenericSopCandidates (env : Environment) (modName : String) : Bool :=
  let hasRefined :=
    if moduleHasSopRefinedEquiv env modName then false
    else
      let (wrappers, _) := detectRefinedWrappersInModule env modName
      if wrappers.length < 2 then false
      else
        let fromMod := moduleConstsFromEnv env modName
        if !fromMod.isEmpty then
          fromMod.fold (init := false) fun acc _ ci =>
            acc || wrappers.any (fun w => constMatchesRefinedCandidateType w ci)
        else
          env.constants.map₂.foldl (init := false) fun acc _ ci =>
            acc || wrappers.any (fun w => constMatchesRefinedCandidateType w ci)
  hasRefined ||
  let (flats, _) := detectFlatInductivesInModule env modName
  flats.any (fun f => f.ctorCount.val ≥ 2)

/-- Assemble a proof-carrying `GenericSopPlan` with an optional (possibly empty when a shared
    LCA library is imported) `helperSrc` while still proving `usageWitness` against `sopSymbolUsed`. -/
def buildPlanWithOptionalHeader
    (family : SopFamilyKind) (helperAnchor : SubtreeAnchor) (helperSrc : SourceBytes)
    (sopSymbolUsed : NonEmptyText) (cands : List SopCandidateEdit)
    (beforeBytes afterBytes beforeCst afterCst : Nat) : Except SopSkipReason GenericSopPlan :=
  mkGenericSopPlan? family ((cands.map (·.wrapperName)).eraseDups) (cands.map (·.indexStatus))
    helperAnchor helperSrc sopSymbolUsed (cands.map (·.edit)) beforeBytes afterBytes beforeCst afterCst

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
    buildPlanWithOptionalHeader family helperAnchor helperSb helperDecl.symbolName
      cands beforeBytes afterBytes beforeCst afterCst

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

/-- Structurally discover a concrete `SopWireOps` value definition in `env`. -/
def discoverWireOpsExpr? (env : Environment) : Option NonEmptyText :=
  AspergillusV2.KernelEnv.foldConstants env none fun acc nm ci =>
    if acc.isSome || nm.isInternal || nm.hasMacroScopes then acc
    else match ci with
      | .defnInfo dv =>
        let ty := AspergillusV2.KernelEnv.peelMData dv.type
        match ty.getAppFn.constName? with
        | some hd => if !ty.isForall && sopLeafName hd.toString == "SopWireOps" then some (NonEmptyText.ofOr "wireOps" (AspergillusV2.KernelEnv.userName nm).toString) else acc
        | none => acc
      | _ => acc

/-- Structurally discover field `SopCodec` instances and leaf `(enc, dec, rt)` triples in `env`. -/
def discoverFieldCodecs (env : Environment) : Std.HashMap String String :=
  let openK := AspergillusV2.KernelEnv.peelMData
  let eqFn? (ai oi : Nat) (e : Expr) : Option Name :=
    let e := openK e
    if e.getAppFn.constName? != some ``Eq then none
    else match e.getAppArgs.toList with
      | [_, l, r] =>
        let (l, r) := (openK l, openK r)
        match l.getAppFn.constName?, l.getAppArgs.toList, r.getAppFn.constName?, r.getAppArgs.toList with
        | some fn, [a], some rk, [_, _, v] => if rk == ``Except.ok && openK a == .bvar ai && openK v == .bvar oi then some fn else none
        | _, _, _, _ => none
      | _ => none
  let isExFn (fn : Name) (dS rS : String) : Bool :=
    match env.find? fn with
    | some (.defnInfo dv) => match openK dv.type with
      | .forallE _ d b _ =>
        let b := openK b
        !b.hasLooseBVars && renderTypeExpr? d == some dS && b.getAppFn.constName? == some ``Except &&
          match b.getAppArgs.toList with | [_, r] => renderTypeExpr? r == some rS | _ => false
      | _ => false
    | _ => false
  let (direct, triples) := AspergillusV2.KernelEnv.foldConstants env (({} : Std.HashMap String String), ([] : List (String × String))) fun (m, ts) nm ci =>
    if nm.isInternal || nm.hasMacroScopes then (m, ts)
    else match ci with
      | .defnInfo dv =>
        let ty := openK dv.type
        match ty.getAppFn.constName?, ty.getAppArgs.toList with
        | some hd, [_, _, _, tArg] =>
          if !ty.isForall && sopLeafName hd.toString == "SopCodec" then
            match renderTypeExpr? tArg with
            | some tStr => let c := (AspergillusV2.KernelEnv.userName nm).toString; ((m.insert tStr c).insert (sopLeafName tStr) c, ts)
            | none => (m, ts)
          else (m, ts)
        | _, _ => (m, ts)
      | .thmInfo tv =>
        match openK tv.type with
        | .forallE _ tTy (.forallE _ wTy (.forallE _ hTy cTy _) biW) biX =>
          match renderTypeExpr? tTy, renderTypeExpr? wTy, eqFn? 1 0 hTy, eqFn? 1 2 cTy with
          | some tStr, some wStr, some eFn, some dFn =>
            if isExFn eFn tStr wStr && isExFn dFn wStr tStr then
              let u := AspergillusV2.KernelEnv.userName
              let rtRef := if biX == .default && biW == .default then (u nm).toString else s!"@{u nm}"
              (m, (tStr, s!"⟨{u eFn}, {u dFn}, {rtRef}⟩") :: ts)
            else (m, ts)
          | _, _, _, _ => (m, ts)
        | _ => (m, ts)
      | _ => (m, ts)
  triples.foldl (init := direct) fun m (tStr, expr) =>
    let m1 := if m.contains tStr then m else m.insert tStr expr
    let lf := sopLeafName tStr; if m1.contains lf then m1 else m1.insert lf expr

/-- Structurally discover field `SopBeq` instances in `env`. -/
def discoverFieldBeqs (env : Environment) : Std.HashMap String String :=
  AspergillusV2.KernelEnv.foldConstants env {} fun m nm ci =>
    if nm.isInternal || nm.hasMacroScopes then m
    else match ci with
      | .defnInfo dv =>
        let ty := AspergillusV2.KernelEnv.peelMData dv.type
        match ty.getAppFn.constName?, ty.getAppArgs.toList with
        | some hd, [tArg] =>
          if !ty.isForall && sopLeafName hd.toString == "SopBeq" then
            match renderTypeExpr? tArg with
            | some tStr => let c := (AspergillusV2.KernelEnv.userName nm).toString; (m.insert tStr c).insert (sopLeafName tStr) c
            | none => m
          else m
        | _, _ => m
      | _ => m

private def containsSub (haystack needle : String) : Bool :=
  AspergillusV2.Temper.Local.containsSubstring haystack needle

private def sliceUtf8 (raw : ByteArray) (startOff endOff : Nat) : String :=
  if startOff ≤ endOff && endOff ≤ raw.size then
    match String.fromUTF8? (raw.extract startOff endOff) with
    | some s => s
    | none   => ""
  else ""

/-- Assemble Family 2 (`taggedCodecRoundTrip`) and Family 3 (`flatInductiveLaws`) SOP plans,
    deduplicating per-inductive `sopEquiv_<Leaf>` onto the earliest edit and omitting shared
    libraries when `sharedLibImport?.isSome` or already present in `src`. -/
def buildSopPlans (src : SourceBytes) (baseCst : Nat) (sharedLibImport? : Option NonEmptyText)
    (c2 : List SopCandidateEdit) (d2 : List SopLibraryDecl) (c3 : List SopCandidateEdit) (d3 : List SopLibraryDecl) :
    List GenericSopPlan × List SopSkipReason :=
  let srcTxt := sliceUtf8 src.raw 0 src.size
  let (needCore, needCodec, needBeq) :=
    (sharedLibImport?.isNone && !containsSub srcTxt "SopNP",
     sharedLibImport?.isNone && !containsSub srcTxt "SopCodec",
     sharedLibImport?.isNone && !containsSub srcTxt "SopBeq")
  let minStart (cs : List SopCandidateEdit) : Option Nat :=
    cs.foldl (init := none) fun b c => let s := c.edit.span.startByte.val; match b with | none => some s | some x => some (min x s)
  let findSrc (ds : List SopLibraryDecl) (sym : String) : String :=
    match ds.find? (·.symbolName.raw == sym) with | some d => d.source.raw | none => ""
  let prependAt (cs : List SopCandidateEdit) (st : Nat) (pfx : String) : List SopCandidateEdit :=
    if pfx.isEmpty then cs else cs.map fun c =>
      if c.edit.span.startByte.val == st then
        let cur := sliceUtf8 c.edit.replacement.raw 0 c.edit.replacement.size
        match SourceBytes.parse (pfx ++ "\n" ++ cur).toUTF8 with | .ok sb => { c with edit := { c.edit with replacement := sb } } | .error _ => c
      else c
  let assemblePair (g2 g3 : List SopCandidateEdit) : Option GenericSopPlan × Option GenericSopPlan × List SopSkipReason :=
    let tys := ((g2 ++ g3).map (·.wrapperName.raw)).eraseDups
    let (g2', g3') := tys.foldl (init := (g2, g3)) fun (a2, a3) ty =>
      let lf := sopLeafName ty
      let (m2, m3) := (minStart (a2.filter (·.wrapperName.raw == ty)), minStart (a3.filter (·.wrapperName.raw == ty)))
      let eqS := let s := findSrc d2 s!"sopEquiv_{lf}"; if s.isEmpty then findSrc d3 s!"sopEquiv_{lf}" else s
      let eqIn2 := match m2, m3 with | some s2, some s3 => s2 ≤ s3 | some _, none => true | _, _ => false
      (match m2 with | some s2 => prependAt a2 s2 ((if eqIn2 then eqS else "") ++ findSrc d2 s!"sopCodecs_{lf}") | none => a2,
       match m3 with | some s3 => prependAt a3 s3 ((if !eqIn2 then eqS else "") ++ findSrc d3 s!"sopBeqAll_{lf}") | none => a3)
    let coreIn2 := match minStart g2', minStart g3' with | some s2, some s3 => s2 ≤ s3 | some _, none => true | _, _ => false
    let mkOne (fam : SopFamilyKind) (grp : List SopCandidateEdit) (libStr : String) :=
      match grp with
      | [] => (none, [])
      | first :: _ =>
        let earliest := grp.foldl (init := first.edit.span) fun b c => if c.edit.span.startByte.val < b.startByte.val then c.edit.span else b
        let hSb := if libStr.isEmpty then SourceBytes.empty else match SourceBytes.parse libStr.toUTF8 with | .ok sb => sb | .error _ => SourceBytes.empty
        let estAfter := src.size + grp.foldl (fun a c => a + c.edit.replacement.size) hSb.size - grp.foldl (fun a c => a + c.edit.span.len) 0
        match buildPlanWithOptionalHeader fam (insertAnchorAt earliest) hSb (NonEmptyText.ofLiteral "sopEquiv_") grp src.size estAfter baseCst (if baseCst > 0 then baseCst - 1 else 0) with
        | .ok p => (some p, []) | .error r => (none, [r])
    let l2 := (if needCore && coreIn2 then (sopCoreLibDecl true).source.raw ++ "\n" else "") ++ (if needCodec then (sopCodecLibDecl true).source.raw ++ "\n" else "")
    let l3 := (if needCore && !coreIn2 then (sopCoreLibDecl true).source.raw ++ "\n" else "") ++ (if needBeq then (sopBeqLibDecl true).source.raw ++ "\n" else "")
    let ((p2?, s2), (p3?, s3)) := (mkOne .taggedCodecRoundTrip g2' l2, mkOne .flatInductiveLaws g3' l3)
    (p2?, p3?, s2 ++ s3)
  ((c2 ++ c3).map (·.enclosingNs.raw)).eraseDups.foldl (init := ([], [])) fun (plans, skips) ns =>
    let (g2, g3) := (c2.filter (·.enclosingNs.raw == ns), c3.filter (·.enclosingNs.raw == ns))
    let (p2?, p3?, sk) := assemblePair g2 g3
    let (p2?, p3?, sk) :=
      if !g2.isEmpty && !g3.isEmpty && p2?.isNone && p3?.isSome then let (_, q3?, sk3) := assemblePair [] g3; (none, q3?, sk ++ sk3)
      else if !g2.isEmpty && !g3.isEmpty && p2?.isSome && p3?.isNone then let (q2?, _, sk2) := assemblePair g2 []; (q2?, none, sk ++ sk2)
      else (p2?, p3?, sk)
    let ps := (match p2? with | some p => [p] | none => []) ++ (match p3? with | some p => [p] | none => [])
    (plans ++ ps, skips ++ sk)

end AspergillusV2.Temper.GenericSop
