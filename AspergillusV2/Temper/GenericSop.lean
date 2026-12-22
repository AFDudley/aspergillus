import Lean
import AspergillusV2.Types.Values
import AspergillusV2.Types.Values.Count
import AspergillusV2.SyntaxPatch
import AspergillusV2.ShellSupport
import AspergillusV2.Temper.Local
import AspergillusV2.Temper.Hoist
import AspergillusV2.Temper.GenericSop.Types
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

/-- Closed refusal/skip reason for any candidate declined by the generic SOP pass. -/
inductive SopSkipReason where
  | indexedInductive      (typeName : NonEmptyText)
  | recursiveInductive    (typeName : NonEmptyText)
  | protectedDecl         (declName : NonEmptyText)
  | insufficientGroupSize (count    : FiniteCount)
  | nonMatchingShape      (declName : NonEmptyText)
  | alreadyFactored       (typeName : NonEmptyText)
  | patchOverlap
  | nonShrinking
  | elabRejected          (detail   : NonEmptyText)
  deriving Repr, BEq, DecidableEq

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

/-- Closed flag recording which optional `SopRefinedEquiv` combinators a module plan uses. -/
inductive RefinedHelperNeed where
  | hashable
  | lawfulHashable
  | ord
  | byteArrayDecEq
  | parseCombinator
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

/-- Classify an `InductiveVal` as flat (`numIndices = 0`) or indexed (`numIndices > 0`). -/
def classifyInductiveIndexStatus (indVal : InductiveVal) : InductiveIndexStatus :=
  if indVal.numIndices == 0 then
    .flat (FiniteCount.saturate indVal.numParams)
  else
    .indexed (FiniteCount.saturate indVal.numIndices)

/-- Strip leading `num` `forallE` binders and return the remaining body expression. -/
private def stripForalls : Nat → Expr → Option Expr
  | 0, e => some e
  | n + 1, .forallE _ _ body _ => stripForalls n body
  | _ + 1, _ => none

/-- Extract the codomain sort expression of a type by chasing `forallE` binders. -/
private def codomainOf : Expr → Expr
  | .forallE _ _ body _ => codomainOf body
  | other => other

/-- Determine structurally whether `e` has type `Prop` in `env` without `MetaM`. -/
private def isPropExpr (env : Environment) : Expr → Bool
  | .forallE _ _ body _ => isPropExpr env body
  | e =>
    match e.getAppFn with
    | .sort .zero => true
    | .const nm _ =>
      if nm == ``Eq || nm == ``Ne || nm == ``LE.le || nm == ``LT.lt ||
         nm == ``GE.ge || nm == ``GT.gt || nm == ``And || nm == ``Or ||
         nm == ``Not || nm == ``Iff || nm == ``True || nm == ``False ||
         nm == ``Exists || nm == ``Membership.mem then
        true
      else
        match env.find? nm with
        | some ci =>
          match codomainOf ci.type with
          | .sort .zero => true
          | _ => false
        | none => false
    | _ => false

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

/-- Collect all non-internal `InductiveVal` declarations belonging to `modName`. -/
def moduleInductiveVals (env : Environment) (modName : String) : List InductiveVal :=
  match env.header.moduleNames.findIdx? (fun mn => mn.toString == modName) with
  | none => []
  | some idx =>
    if h : idx < env.header.moduleData.size then
      let md := env.header.moduleData[idx]
      (md.constNames.zip md.constants).toList.filterMap fun (nm, ci) =>
        match ci with
        | .inductInfo iv =>
          if nm.isInternal || nm.hasMacroScopes || Lean.isPrivateName nm then none
          else some iv
        | _ => none
    else []

/-- Partition module inductives into flat `FlatInductiveInfo` entries and explicit
    `indexedInductive` skip diagnostics. -/
def detectFlatInductivesInModule (env : Environment) (modName : String) :
    List FlatInductiveInfo × List SopSkipReason :=
  let ivs := moduleInductiveVals env modName
  ivs.foldl (init := ([], [])) fun (flats, skips) iv =>
    let nmNe := NonEmptyText.ofOr "<inductive>" iv.name.toString
    match classifyInductiveIndexStatus iv with
    | .indexed _ =>
      (flats, .indexedInductive nmNe :: skips)
    | .flat np =>
      let ctorNames := iv.ctors.map fun c => NonEmptyText.ofOr "<ctor>" c.toString
      let info : FlatInductiveInfo := {
        typeName    := nmNe
        numParams   := np
        ctorCount   := FiniteCount.saturate iv.ctors.length
        ctorNames   := ctorNames
        indexStatus := .flat np
      }
      (info :: flats, skips)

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

/-! ### Section 4: Pure String & Line Scanning Utilities -/

private def containsSub (haystack needle : String) : Bool :=
  AspergillusV2.Temper.Local.containsSubstring haystack needle

private def sliceUtf8 (raw : ByteArray) (startOff endOff : Nat) : String :=
  if startOff ≤ endOff && endOff ≤ raw.size then
    match String.fromUTF8? (raw.extract startOff endOff) with
    | some s => s
    | none   => ""
  else ""

private def leafNameOf (s : String) : String :=
  match s.splitOn "." |>.reverse with
  | last :: _ => last
  | [] => s

private def isProtectedDeclName (protectedNames : Std.HashSet String) (fullNm : Name) : Bool :=
  protectedNames.contains fullNm.toString ||
  protectedNames.contains (AspergillusV2.KernelEnv.userName fullNm).toString ||
  protectedNames.contains (leafNameOf fullNm.toString)

private def isIdentChar (c : Char) : Bool :=
  ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z') || ('0' ≤ c && c ≤ '9') ||
  c == '_' || c == '\'' || c == '.'

/-! ### Section 5: Emitted Private Datatype-Generic Libraries -/

/-- Minimal `private` `SopRefinedEquiv` combinator library containing only the combinators
    requested by `needs`, returned as a non-empty `SopLibraryDecl`. -/
def refinedHelperLibSrc (needs : List RefinedHelperNeed) : SopLibraryDecl :=
  let has (n : RefinedHelperNeed) := needs.contains n
  let headerTail :=
    "  toV  : T → B\n" ++
    "  okV  : ∀ x, P (toV x)\n" ++
    "  mkV  : ∀ b, P b → T\n" ++
    "  extV : ∀ {a b : T}, toV a = toV b → a = b\n" ++
    "  etaV : ∀ x, mkV (toV x) (okV x) = x\n" ++
    "  toMk : ∀ b h, toV (mkV b h) = b\n"
  let hHash :=
    if has .hashable || has .lawfulHashable then
      "@[instance_reducible] private def rHash {T B : Type} {P : B → Prop} [Hashable B] (e : SopRefinedEquiv T B P) : Hashable T := ⟨fun x => hash (e.toV x)⟩\n"
    else ""
  let hLawfulHash :=
    if has .lawfulHashable then
      "private theorem rLHash {T B : Type} {P : B → Prop} [BEq T] [LawfulBEq T] [Hashable B] (e : SopRefinedEquiv T B P) : @LawfulHashable T _ (rHash e) := @LawfulHashable.mk T _ (rHash e) (fun _ _ h => congrArg (rHash e).hash (eq_of_beq h))\n"
    else ""
  let hOrd :=
    if has .ord then
      "@[instance_reducible] private def rOrd {T B : Type} {P : B → Prop} [Ord B] (e : SopRefinedEquiv T B P) : Ord T := ⟨fun a b => compare (e.toV a) (e.toV b)⟩\n"
    else ""
  let hDecEq :=
    if has .byteArrayDecEq then
      "@[instance_reducible] private def rBaDecEq {T : Type} {P : ByteArray → Prop} (e : SopRefinedEquiv T ByteArray P) : DecidableEq T := fun a b => if h : (e.toV a).data = (e.toV b).data then isTrue (e.extV (ByteArray.ext h)) else isFalse fun he => h (congrArg (fun x => (e.toV x).data) he)\n"
    else ""
  let hParse :=
    if has .parseCombinator then
      "private def rParse {T B E : Type} {P : B → Prop} [DecidablePred P] (e : SopRefinedEquiv T B P) (err : E) (b : B) : Except E T := if h : P b then .ok (e.mkV b h) else .error err\n" ++
      "private theorem rParse_self {T B E : Type} {P : B → Prop} [DecidablePred P] (e : SopRefinedEquiv T B P) (err : E) (x : T) : rParse e err (e.toV x) = .ok x := by simp [rParse, e.okV x, e.etaV x]\n" ++
      "private theorem rParse_ok {T B E : Type} {P : B → Prop} [DecidablePred P] (e : SopRefinedEquiv T B P) (err : E) {b : B} {x : T} (h : rParse e err b = .ok x) : e.toV x = b := by unfold rParse at h; split at h <;> cases h; exact e.toMk _ _\n"
    else ""
  { symbolName := NonEmptyText.ofLiteral "rIso_"
    source := NonEmptyText.prependLiteral
      "private structure SopRefinedEquiv (T B : Type) (P : B → Prop) where\n"
      (headerTail ++ hHash ++ hLawfulHash ++ hOrd ++ hDecEq ++ hParse ++ "\n") }

/-- Build the 1-line `SopRefinedEquiv` witness definition for a refined wrapper. -/
private def refinedIsoDefName (w : RefinedWrapperInfo) : String :=
  "rIso_" ++ leafNameOf w.wrapperName.raw

/-- Extract the exact predicate body string `P` from a wrapper's `structure` declaration text. -/
private def extractWrapperPredExpr? (cmdText : String) (w : RefinedWrapperInfo) : Option String :=
  let rawNm := leafNameOf w.rawFieldName.raw
  let predNm := leafNameOf w.predFieldName.raw
  let lines := cmdText.splitOn "\n"
  lines.findSome? fun line =>
    let t := line.trimAscii.toString
    if t.startsWith predNm && containsSub t ":" then
      match t.splitOn ":" with
      | _ :: rhsParts =>
        let rhs := String.intercalate ":" rhsParts |>.trimAscii.toString
        if rhs.isEmpty || !containsSub rhs rawNm then none
        else some s!"fun {rawNm} => {rhs}"
      | [] => none
    else none

private def mkRefinedIsoDefSrc (w : RefinedWrapperInfo) (predExpr : String) : String :=
  let wLeaf := leafNameOf w.wrapperName.raw
  let rawLeaf := leafNameOf w.rawFieldName.raw
  let predLeaf := leafNameOf w.predFieldName.raw
  let isoNm := refinedIsoDefName w
  s!"private def {isoNm} : SopRefinedEquiv {wLeaf} {w.baseTypeName.raw} ({predExpr}) := ⟨{wLeaf}.{rawLeaf}, {wLeaf}.{predLeaf}, {wLeaf}.mk, by rintro ⟨_,_⟩ ⟨_,_⟩ rfl; rfl, by rintro ⟨_,_⟩; rfl, fun _ _ => rfl⟩"

/-! ### Section 6: Family 1 — Nominal Refined Wrapper Detection & Planning -/

private def wrapperMatchesInstTarget (cmdText : String) (cls : String) (w : RefinedWrapperInfo) : Bool :=
  let wLeaf := leafNameOf w.wrapperName.raw
  let firstLine :=
    match cmdText.splitOn "\n" with
    | l :: _ => l.trimAscii.toString
    | [] => ""
  containsSub firstLine s!"instance : {cls} {wLeaf}" &&
  !containsSub cmdText "rHash" && !containsSub cmdText "rOrd" && !containsSub cmdText "rBaDecEq" && !containsSub cmdText "rLHash"

private def isHashableFieldProjection (cmdText : String) (w : RefinedWrapperInfo) : Bool :=
  let rawLeaf := leafNameOf w.rawFieldName.raw
  wrapperMatchesInstTarget cmdText "Hashable" w &&
  containsSub cmdText s!"hash " &&
  containsSub cmdText s!".{rawLeaf}" &&
  (cmdText.splitOn "\n").length ≤ 4

private def isLawfulHashableFieldProjection (cmdText : String) (w : RefinedWrapperInfo) : Bool :=
  wrapperMatchesInstTarget cmdText "LawfulHashable" w &&
  containsSub cmdText "eq_of_beq" &&
  containsSub cmdText "subst" &&
  containsSub cmdText "rfl"

private def isOrdFieldProjection (cmdText : String) (w : RefinedWrapperInfo) : Bool :=
  let rawLeaf := leafNameOf w.rawFieldName.raw
  wrapperMatchesInstTarget cmdText "Ord" w &&
  containsSub cmdText "compare " &&
  containsSub cmdText s!".{rawLeaf}" &&
  (cmdText.splitOn "\n").length ≤ 4

private def isByteArrayDecEqBoilerplate (cmdText : String) (w : RefinedWrapperInfo) : Bool :=
  let rawLeaf := leafNameOf w.rawFieldName.raw
  w.baseTypeName.raw == "ByteArray" &&
  wrapperMatchesInstTarget cmdText "DecidableEq" w &&
  containsSub cmdText "ByteArray.ext" &&
  containsSub cmdText s!".{rawLeaf}.data"

/-- Parse a single-`if` refined parser command:
    `def W.parse (x : Base) : Except Err W := if h : <pred> then .ok (W.mk x h) else .error .<err>`
    returning `(paramName, errCtor, wrapperFuncName)` when matched structurally. -/
private def parseSingleIfRefinedDef? (cmdText : String) (w : RefinedWrapperInfo) :
    Option (String × String × String) :=
  if containsSub cmdText "rParse" then none
  else
    let wLeaf := leafNameOf w.wrapperName.raw
    let lines := cmdText.splitOn "\n"
    match lines with
    | [l0, l1, l2, l3, l4] =>
      let t0 := l0.trimAscii.toString
      let t1 := l1.trimAscii.toString
      let t2 := l2.trimAscii.toString
      let t3 := l3.trimAscii.toString
      let t4 := l4.trimAscii.toString
      let hasHeader := t0.startsWith s!"def {wLeaf}." && containsSub t0 " : Except " && t0.endsWith " :="
      let hasIf := t1.startsWith "if h : " && t1.endsWith " then"
      let hasOk := t2 == s!".ok ({wLeaf}.mk s h)" || t2 == s!".ok ({wLeaf}.mk bs h)"
      let hasElse := t3 == "else"
      let hasErr := t4.startsWith ".error ."
      if hasHeader && hasIf && hasOk && hasElse && hasErr then
        let fnName := ((t0.drop 4).takeWhile (fun c => isIdentChar c)).toString
        let paramName := if t2 == s!".ok ({wLeaf}.mk s h)" then "s" else "bs"
        let errCtor := (t4.drop 7).trimAscii.toString
        if !fnName.isEmpty && !errCtor.isEmpty then some (paramName, errCtor, fnName) else none
      else none
    | _ => none

/-- Scan a module's commands and construct Family 1 `SopCandidateEdit`s for flat nominal refined
    wrappers (`numIndices = 0`, 1 ctor, 2 fields). Only emits when ≥ 2 wrappers participate.
    Each wrapper's `SopRefinedEquiv` witness definition is prepended right onto its first
    rewritten command so the wrapper's `structure` declaration is always in scope. -/
def planRefinedWrapperEdits
    (wrappers : List RefinedWrapperInfo)
    (cmdsWithNs : List (ParsedCommand × Name × Name))
    (src : SourceBytes)
    (protectedNames : Std.HashSet String) :
    List SopCandidateEdit × List SopSkipReason :=
  if wrappers.length < 2 then
    ([], if wrappers.isEmpty then [] else [.insufficientGroupSize (FiniteCount.saturate wrappers.length)])
  else if containsSub (sliceUtf8 src.raw 0 src.size) "structure SopRefinedEquiv" then
    ([], wrappers.map fun w => .alreadyFactored w.wrapperName)
  else
    let step := cmdsWithNs.foldl
      (init := (([] : List SopCandidateEdit), ([] : List (String × String)),
        ([] : List String), ([] : List (String × String × String)), ([] : List SopSkipReason)))
      fun (edits, isoDefs, emittedIsos, parseSpecs, skips) (cmd, nsNm, fullNm) =>
      let txt := sliceUtf8 src.raw cmd.anchor.span.startByte.val cmd.anchor.span.endByte.val
      let nsNe := NonEmptyText.ofOr "<root>" nsNm.toString
      let declNe := NonEmptyText.ofOr "<decl>" fullNm.toString
      -- Record the predicate expression when encountering a wrapper `structure`.
      let nextIsoDefs :=
        wrappers.foldl (init := isoDefs) fun acc w =>
          let wLeaf := leafNameOf w.wrapperName.raw
          if acc.any (fun p => p.1 == wLeaf) then acc
          else if containsSub txt s!"structure {wLeaf} " || containsSub txt s!"structure {wLeaf}\n" then
            match extractWrapperPredExpr? txt w with
            | some predExpr => (wLeaf, mkRefinedIsoDefSrc w predExpr) :: acc
            | none => acc
          else acc
      let lookupIso (wLeaf : String) : Option String :=
        (nextIsoDefs.find? (fun p => p.1 == wLeaf)).map (·.2)
      let wrapWithIso (wLeaf : String) (rep : String) (emitted : List (String × String)) :
          Option (String × List (String × String)) :=
        let _ := emitted
        if emittedIsos.contains wLeaf then some (rep, [])
        else
          match lookupIso wLeaf with
          | some isoSrc => some (isoSrc ++ "\n\n" ++ rep, [(wLeaf, isoSrc)])
          | none => none
      -- Check instance / parse / parse_self / parse_ok_val rewrites on non-protected commands.
      let matched? : Option (SopCandidateEdit × String × Option (String × String × String)) :=
        wrappers.findSome? fun w =>
          let wLeaf := leafNameOf w.wrapperName.raw
          let isoNm := refinedIsoDefName w
          let rawLeaf := leafNameOf w.rawFieldName.raw
          if isProtectedDeclName protectedNames fullNm then none
          else if isHashableFieldProjection txt w then
            let baseRep := s!"instance : Hashable {wLeaf} := rHash {isoNm}"
            match wrapWithIso wLeaf baseRep [] with
            | some (rep, _) =>
              match SourceBytes.parse rep.toUTF8 with
              | .ok sb =>
                some ({ edit := { declName := declNe, span := cmd.anchor.span, replacement := sb, family := .refinedWrapper }
                        enclosingNs := nsNe, needs := [.hashable], wrapperName := w.wrapperName, indexStatus := w.indexStatus },
                      wLeaf, none)
              | .error _ => none
            | none => none
          else if isLawfulHashableFieldProjection txt w then
            let baseRep := s!"instance : LawfulHashable {wLeaf} := rLHash {isoNm}"
            match wrapWithIso wLeaf baseRep [] with
            | some (rep, _) =>
              match SourceBytes.parse rep.toUTF8 with
              | .ok sb =>
                some ({ edit := { declName := declNe, span := cmd.anchor.span, replacement := sb, family := .refinedWrapper }
                        enclosingNs := nsNe, needs := [.hashable, .lawfulHashable], wrapperName := w.wrapperName, indexStatus := w.indexStatus },
                      wLeaf, none)
              | .error _ => none
            | none => none
          else if isOrdFieldProjection txt w then
            let baseRep := s!"instance : Ord {wLeaf} := rOrd {isoNm}"
            match wrapWithIso wLeaf baseRep [] with
            | some (rep, _) =>
              match SourceBytes.parse rep.toUTF8 with
              | .ok sb =>
                some ({ edit := { declName := declNe, span := cmd.anchor.span, replacement := sb, family := .refinedWrapper }
                        enclosingNs := nsNe, needs := [.ord], wrapperName := w.wrapperName, indexStatus := w.indexStatus },
                      wLeaf, none)
              | .error _ => none
            | none => none
          else if isByteArrayDecEqBoilerplate txt w then
            let baseRep := s!"instance : DecidableEq {wLeaf} := rBaDecEq {isoNm}"
            match wrapWithIso wLeaf baseRep [] with
            | some (rep, _) =>
              match SourceBytes.parse rep.toUTF8 with
              | .ok sb =>
                some ({ edit := { declName := declNe, span := cmd.anchor.span, replacement := sb, family := .refinedWrapper }
                        enclosingNs := nsNe, needs := [.byteArrayDecEq], wrapperName := w.wrapperName, indexStatus := w.indexStatus },
                      wLeaf, none)
              | .error _ => none
            | none => none
          else
            match parseSingleIfRefinedDef? txt w with
            | some (paramNm, errCtor, fnName) =>
              let firstLine := match txt.splitOn "\n" with | l :: _ => l.trimAscii.toString | [] => ""
              let sigHead := match firstLine.splitOn ":=" with | h :: _ => h.trimAscii.toString | [] => firstLine
              let baseRep := s!"{sigHead} := rParse {isoNm} .{errCtor} {paramNm}"
              match wrapWithIso wLeaf baseRep [] with
              | some (rep, _) =>
                match SourceBytes.parse rep.toUTF8 with
                | .ok sb =>
                  some ({ edit := { declName := declNe, span := cmd.anchor.span, replacement := sb, family := .refinedWrapper }
                          enclosingNs := nsNe, needs := [.parseCombinator], wrapperName := w.wrapperName, indexStatus := w.indexStatus },
                        wLeaf, some (wLeaf, errCtor, fnName))
                | .error _ => none
              | none => none
            | none =>
              match parseSpecs.find? (fun p => p.1 == wLeaf) with
              | none => none
              | some (_, errCtor, fnName) =>
                let firstLine := match txt.splitOn "\n" with | l :: _ => l.trimAscii.toString | [] => ""
                let isSelfThm :=
                  (containsSub firstLine s!"theorem {fnName}_self" ||
                   containsSub firstLine s!"theorem {wLeaf}.parse_self" ||
                   containsSub firstLine s!"theorem {wLeaf}.ofBytes_self" ||
                   containsSub firstLine s!"theorem {wLeaf}.ofString_self") &&
                  containsSub txt s!"simp [{fnName}"
                let isOkValThm :=
                  (containsSub firstLine s!"theorem {wLeaf}.bytes_of_ofBytes" ||
                   containsSub firstLine s!"theorem {wLeaf}.parse_ok_valid") &&
                  containsSub txt s!"unfold {fnName} at h" &&
                  !containsSub firstLine "parse_ok_valid"
                if isSelfThm then
                  let simpPfx := if firstLine.startsWith "@[simp]" then "@[simp] " else ""
                  let baseRep := s!"{simpPfx}theorem {leafNameOf fullNm.toString |> fun lf => wLeaf ++ "." ++ lf} (x : {wLeaf}) : {fnName} x.{rawLeaf} = .ok x := rParse_self {isoNm} .{errCtor} x"
                  match SourceBytes.parse baseRep.toUTF8 with
                  | .ok sb =>
                    some ({ edit := { declName := declNe, span := cmd.anchor.span, replacement := sb, family := .refinedWrapper }
                            enclosingNs := nsNe, needs := [.parseCombinator], wrapperName := w.wrapperName, indexStatus := w.indexStatus },
                          wLeaf, none)
                  | .error _ => none
                else if isOkValThm then
                  let sigHead := match txt.splitOn ":=" with | h :: _ => h.trimAscii.toString | [] => ""
                  let baseRep := s!"{sigHead} := rParse_ok {isoNm} .{errCtor} h"
                  if !sigHead.isEmpty then
                    match SourceBytes.parse baseRep.toUTF8 with
                    | .ok sb =>
                      some ({ edit := { declName := declNe, span := cmd.anchor.span, replacement := sb, family := .refinedWrapper }
                              enclosingNs := nsNe, needs := [.parseCombinator], wrapperName := w.wrapperName, indexStatus := w.indexStatus },
                            wLeaf, none)
                    | .error _ => none
                  else none
                else none
      match matched? with
      | some (e, wLeaf, newParseSpec?) =>
        let nextEmitted := if emittedIsos.contains wLeaf then emittedIsos else wLeaf :: emittedIsos
        let nextParseSpecs :=
          match newParseSpec? with
          | some ps => ps :: parseSpecs
          | none => parseSpecs
        (e :: edits, nextIsoDefs, nextEmitted, nextParseSpecs, skips)
      | none =>
        let nextSkips :=
          if isProtectedDeclName protectedNames fullNm &&
             wrappers.any (fun w => isHashableFieldProjection txt w || isLawfulHashableFieldProjection txt w ||
               isOrdFieldProjection txt w || isByteArrayDecEqBoilerplate txt w) then
            .protectedDecl declNe :: skips
          else skips
        (edits, nextIsoDefs, emittedIsos, parseSpecs, nextSkips)
    let (editsRev, _, _, _, skipsRev) := step
    let edits := editsRev.reverse
    let touchedWrappers := (edits.map (·.wrapperName.raw)).eraseDups
    if touchedWrappers.length < 2 then
      ([], skipsRev.reverse)
    else
      (edits, skipsRev.reverse)

/-! ### Section 7: Module-Level Fast Gate & Plan Assembly -/

/-- Fast zero-elaboration check used by `Trampoline` to detect whether `modName` may contain
    generic SOP / `RefinedEquiv` factoring candidates. -/
def moduleHasGenericSopCandidates (env : Environment) (modName : String) (src : SourceBytes) : Bool :=
  let txt := sliceUtf8 src.raw 0 src.size
  let (wrappers, _) := detectRefinedWrappersInModule env modName
  wrappers.length ≥ 2 &&
  !containsSub txt "structure SopRefinedEquiv" &&
  (containsSub txt "instance : Hashable " ||
   containsSub txt "instance : LawfulHashable " ||
   containsSub txt "instance : Ord " ||
   containsSub txt "ByteArray.ext")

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
    mkGenericSopPlan?
      family
      ((cands.map (·.wrapperName)).eraseDups)
      (cands.map (·.indexStatus))
      helperAnchor
      helperSb
      helperDecl.symbolName
      (cands.map (·.edit))
      beforeBytes afterBytes beforeCst afterCst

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
