import Lean
import AspergillusV2.Temper.GenericSop.Types
/-! Pure structural `InductiveVal`/`ConstructorVal` reflection into `SopInductiveCode`. -/
namespace AspergillusV2.Temper.GenericSop
open Lean AspergillusV2.Types.Values

/-- Closed refusal/skip reason for any candidate declined by the generic SOP pass. -/
inductive SopSkipReason where
  | indexedInductive (typeName : NonEmptyText) | recursiveInductive (typeName : NonEmptyText)
  | protectedDecl (declName : NonEmptyText) | insufficientGroupSize (count : FiniteCount)
  | nonMatchingShape (declName : NonEmptyText) | alreadyFactored (typeName : NonEmptyText)
  | patchOverlap | nonShrinking | elabRejected (detail : NonEmptyText)
  deriving Repr, BEq, DecidableEq

def classifyInductiveIndexStatus (iv : InductiveVal) : InductiveIndexStatus :=
  if iv.numIndices == 0 then .flat (FiniteCount.saturate iv.numParams) else .indexed (FiniteCount.saturate iv.numIndices)
def stripForalls : Nat → Expr → Option Expr
  | 0, e => some e | n + 1, .forallE _ _ b _ => stripForalls n b | _ + 1, _ => none
private def codomainOf : Expr → Expr | .forallE _ _ b _ => codomainOf b | e => e
def isPropExpr (env : Environment) : Expr → Bool
  | .forallE _ _ b _ => isPropExpr env b | .mdata _ e => isPropExpr env e
  | e => match e.getAppFn with
    | .sort .zero => true | .const nm _ => (env.find? nm).any fun ci => codomainOf ci.type == .sort .zero | _ => false
def moduleInductiveVals (env : Environment) (modName : String) : List InductiveVal :=
  match env.header.moduleNames.findIdx? (·.toString == modName) with
  | some idx => if h : idx < env.header.moduleData.size then
      (env.header.moduleData[idx].constNames.zip env.header.moduleData[idx].constants).toList.filterMap fun
        | (nm, .inductInfo iv) => if nm.isInternal || nm.hasMacroScopes || isPrivateName nm then none else some iv
        | _ => none
    else []
  | none => []
private def peelFields : Nat → Expr → Option (List (Name × Expr × Bool))
  | 0, _ => some [] | n + 1, .forallE nm ty b _ => (peelFields n b).map ((nm, ty, b.hasLooseBVar 0 || ty.hasLooseBVars) :: ·) | _ + 1, _ => none
def renderTypeExpr? : Expr → Option String
  | .const nm _ => some nm.toString | .mdata _ e => renderTypeExpr? e
  | .app f a => do
    let fs ← renderTypeExpr? f
    let as ← renderTypeExpr? a
    some (if as.contains ' ' then s!"{fs} ({as})" else s!"{fs} {as}")
  | _ => none

def reflectFlatInductivesInModule (env : Environment) (modName : String) : List SopInductiveCode × List SopSkipReason :=
  (moduleInductiveVals env modName).foldl (init := ([], [])) fun (codes, skips) iv =>
    let nmNe := NonEmptyText.ofOr "<inductive>" iv.name.toString
    match classifyInductiveIndexStatus iv with
    | .indexed _ => (codes, .indexedInductive nmNe :: skips)
    | .flat np =>
      let raw? := iv.ctors.mapM fun cNm => match env.find? cNm with
        | some (.ctorInfo cv) => (stripForalls cv.numParams cv.type).bind (peelFields cv.numFields) |>.map (cNm, ·)
        | _ => none
      let isRecField := raw?.any fun cs => cs.any fun (_, fs) => fs.any fun (_, ty, _) =>
        let u := ty.getUsedConstantsAsSet; u.contains iv.name || iv.all.any u.contains
      if iv.isRec || isRecField then (codes, .recursiveInductive nmNe :: skips)
      else if np.val != 0 || isPropExpr env iv.type then (codes, .nonMatchingShape nmNe :: skips)
      else match raw?.bind fun cs => cs.zipIdx.mapM fun ((cNm, fs), idx) => do
        let fSpecs ← fs.zipIdx.mapM fun ((fNm, fTy, dep), fi) => do
          if dep || isPropExpr env fTy then none
          let fnStr := if fNm.isAnonymous || fNm.hasMacroScopes then s!"f{fi}" else fNm.toString
          (renderTypeExpr? fTy).map fun tyStr => ⟨NonEmptyText.ofOr "<field>" fnStr, NonEmptyText.ofOr "<type>" tyStr⟩
        some ⟨NonEmptyText.ofOr "<ctor>" cNm.toString, FiniteCount.saturate idx, fSpecs⟩ with
      | some ctors => (⟨nmNe, np, ctors, .flat np⟩ :: codes, skips)
      | none => (codes, .nonMatchingShape nmNe :: skips)
end AspergillusV2.Temper.GenericSop
