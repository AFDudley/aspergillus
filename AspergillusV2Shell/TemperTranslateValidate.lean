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
  let alteredMap := modPairs.foldl (init := Std.HashMap.ofList [(origConst, oCi)]) fun m (n, ci) =>
    if (candEnv.find? n).any (constantInfoAlphaEq ci) then m else m.insert n ci
  let altered := alteredMap.fold (init := ({} : Std.HashSet Name)) fun s n _ => s.insert n
  let snapDecls : List Declaration :=
    (collectAlteredTopoOrder alteredMap altered origConst).filterMap fun ci =>
    match renameConstantInfo altered ci with
    | .defnInfo v => some (.defnDecl v)
    | .thmInfo v => some (.thmDecl v)
    | .opaqueInfo v => some (.opaqueDecl v)
    | _ => none
  let lps := cCi.levelParams
  let mkA (nm tgt : Name) (ty : Expr) : Declaration := .defnDecl
    ⟨⟨nm, lps, ty⟩, mkConst tgt (lps.map Level.param), .abbrev, .safe, [nm]⟩
  let .ok tvEnv := (snapDecls ++ [mkA `_Tv.cand candConst cCi.type,
      mkA `_Tv.orig (baseSnapPrefix ++ origConst) (renameExprConsts altered oCi.type)]).foldlM
      (fun e d => e.addDeclCore 0 0 d none) candEnv | return refuse s!"snap add '{candConst}'"
  let lvls := if lps.isEmpty then "" else ".{" ++ ", ".intercalate (lps.map toString) ++ "}"
  let args := (List.range (peelMData cCi.type).getNumHeadForalls).map (s!"a{·}")
  let sp := " ".intercalate args
  let close := "repeat (first | rfl | exact Subsingleton.elim _ _ | funext _)"
  let split := " <;> ".intercalate (args.map (s!"(try cases {·})") ++ [close])
  let tac := if args.isEmpty then close else s!"first | ({close}); done | {split}"
  let src := s!"theorem _Tv.equiv{lvls} : " ++
    if sp == "" then s!"@_Tv.cand{lvls} = @_Tv.orig{lvls} := by {tac}\n"
    else s!"∀ {sp}, @_Tv.cand{lvls} {sp} = @_Tv.orig{lvls} {sp} := by intro {sp}; {tac}\n"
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
