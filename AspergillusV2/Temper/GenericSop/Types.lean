import AspergillusV2.Types.Values
import AspergillusV2.Types.Values.Count

/-! Closed datatype-generic SOP reflection types (`AspergillusV2.Temper.GenericSop.Types`). -/

namespace AspergillusV2.Temper.GenericSop
open AspergillusV2.Types.Values

/-- Structural index classification derived from `Lean.InductiveVal.numIndices`. -/
inductive InductiveIndexStatus where
  | flat    (numParams  : FiniteCount)
  | indexed (numIndices : FiniteCount)
  deriving Repr, BEq, DecidableEq

def InductiveIndexStatus.isFlat : InductiveIndexStatus → Prop
  | .flat _    => True
  | .indexed _ => False

instance InductiveIndexStatus.decIsFlat (st : InductiveIndexStatus) : Decidable st.isFlat := by
  cases st <;> dsimp [InductiveIndexStatus.isFlat] <;> infer_instance

/-- Reflected constructor field specification. -/
structure SopFieldSpec where
  fieldName     : NonEmptyText
  fieldTypeName : NonEmptyText
  deriving Repr, BEq, DecidableEq

/-- Reflected constructor specification with ordinal tag and fields. -/
structure SopCtorSpec where
  ctorName : NonEmptyText
  ctorTag  : FiniteCount
  fields   : List SopFieldSpec
  deriving Repr, BEq, DecidableEq

/-- Reflected inductive datatype code for generic SOP planning. -/
structure SopInductiveCode where
  typeName    : NonEmptyText
  numParams   : FiniteCount
  ctors       : List SopCtorSpec
  indexStatus : InductiveIndexStatus
  deriving Repr, BEq, DecidableEq

/-- Non-empty emitted generic SOP library declaration (empty templates unrepresentable). -/
structure SopLibraryDecl where
  symbolName : NonEmptyText
  source     : NonEmptyText
  deriving Repr, BEq, DecidableEq

/-- Extract the trailing dotted component of a qualified Lean name string. -/
def sopLeafName (s : String) : String :=
  match (s.splitOn ".").reverse with | last :: _ => last | [] => s

/-- Parenthesize a rendered Lean expression or type string iff it contains spaces. -/
def sopParenTy (s : String) : String :=
  if s.contains ' ' then s!"({s})" else s

end AspergillusV2.Temper.GenericSop
