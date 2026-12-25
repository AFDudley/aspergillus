import AspergillusV2Shell.TemperOps
namespace AspergillusV2Shell.TemperTranslateValidate
open Lean AspergillusV2.Types.Values AspergillusV2.KernelEnv AspergillusV2.Certificate
open AspergillusV2.ShellSupport AspergillusV2Shell.TemperOps
inductive TranslateValVerdict where | proved | refused (detail : NonEmptyText) deriving Repr, BEq
instance : ToJson TranslateValVerdict where
  toJson | .proved => Json.str "proved" | .refused d => Json.str d.raw

def verifyExtensionalEquiv (origEnv candEnv : Environment) (origConst candConst : Name) :
    IO TranslateValVerdict := do
  let refuse (m : String) := TranslateValVerdict.refused (NonEmptyText.ofOr "tv refused" m)
  let (some oCi, some cCi) := (origEnv.find? origConst, candEnv.find? candConst)
    | return refuse s!"missing '{origConst}' or '{candConst}'"
  if oCi.levelParams != cCi.levelParams || !alphaEqExpr oCi.type cCi.type then
    return refuse s!"signature mismatch '{candConst}'"
  let modPairs := match origEnv.getModuleIdxFor? origConst >>= (origEnv.header.moduleData[·]?) with
    | some md => (md.constNames.zip md.constants).toList
    | none => (collectMap2All origEnv.constants.map₂).toList
  let altered := modPairs.foldl (init := ({} : Std.HashSet Name).insert origConst) fun s (n, ci) =>
    if (candEnv.find? n).any (constantInfoAlphaEq ci) then s else s.insert n
  let mut seen : Std.HashSet Name := {}
  let mut rev : List Declaration := []
  let mut stk := [(origConst, false)]
  for _ in [:2 * altered.size * altered.size + 2] do
    let (n, emit) :: rest := stk | break
    stk := rest
    let some ci := origEnv.find? n | continue
    if !emit && !seen.contains n then
      seen := seen.insert n
      let ds := (ci.getUsedConstantsAsSet.toList.filter altered.contains).map (·, false)
      stk := ds ++ (n, true) :: stk
    else if emit then
      match renameConstantInfo altered ci with
      | .defnInfo v => rev := .defnDecl v :: rev | .thmInfo v => rev := .thmDecl v :: rev
      | .opaqueInfo v => rev := .opaqueDecl v :: rev | _ => pure ()
  let lps := cCi.levelParams
  let mkA (nm tgt : Name) (ty : Expr) : Declaration := .defnDecl
    ⟨⟨nm, lps, ty⟩, mkConst tgt (lps.map Level.param), .abbrev, .safe, [nm]⟩
  let .ok tvEnv := (rev.reverse ++ [mkA `_Tv.cand candConst cCi.type,
      mkA `_Tv.orig (baseSnapPrefix ++ origConst) (renameExprConsts altered oCi.type)]).foldlM
      (fun e d => e.addDeclCore 0 0 d none) candEnv | return refuse s!"snap add '{candConst}'"
  let lvls := if lps.isEmpty then "" else ".{" ++ ", ".intercalate (lps.map toString) ++ "}"
  let sp := " ".intercalate ((List.range (peelMData cCi.type).getNumHeadForalls).map (s!"a{·}"))
  let (b, a, i) := if sp == "" then ("", "", "") else (s!"∀ {sp}, ", s!" {sp}", s!"intro {sp}; ")
  let src := s!"theorem _Tv.equiv{lvls} : {b}@_Tv.cand{lvls}{a} = @_Tv.orig{lvls}{a} := by {i}" ++
    "repeat (first | rfl | exact Subsingleton.elim _ _ | funext _)\n"
  let opts := (({} : Options).setBool `autoImplicit false).set `maxHeartbeats 200000
  let .ok st ← (Elab.IO.processCommands (Parser.mkInputContext src "<tv>")
      {} (Elab.Command.mkState tvEnv {} opts)).toBaseIO | return refuse s!"elab '{candConst}'"
  if st.commandState.messages.hasErrors then return refuse s!"equiv failed '{candConst}'"
  let newConsts := collectMap2Delta candEnv.constants.map₂ st.commandState.env.constants.map₂
  let .ok kEnv ← (Kernel.Environment.replay newConsts candEnv.toKernelEnv).toBaseIO
    | return refuse s!"replay '{candConst}'"
  return if (← collectBadAxiomsInEnv (Environment.ofKernelEnv kEnv) newConsts).isEmpty &&
    (kEnv.find? `_Tv.equiv).any (· matches .thmInfo _) then .proved else refuse candConst.toString
end AspergillusV2Shell.TemperTranslateValidate
