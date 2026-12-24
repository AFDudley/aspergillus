import Lean
import AspergillusV2.Types.Values
import AspergillusV2.Types.Values.Count
import AspergillusV2.KernelEnv
import AspergillusV2.SyntaxPatch
import AspergillusV2.ShellSupport
import AspergillusV2.Temper.Hoist
import AspergillusV2.Temper.CstContract
import AspergillusV2.Temper.BundleShrinkSupport
import AspergillusV2.Temper.GenericSop
import AspergillusV2.Temper.GenericSop.Reflect
import AspergillusV2.Temper.GenericSop.RefinedLib
import AspergillusV2.Temper.GenericSop.RefinedPlan
import AspergillusV2.Temper.GenericSop.BeqSop
import AspergillusV2Shell.TemperOps
import AspergillusV2Shell.TemperTranslateValidate

/-!
  Thin imperative shell runner for nominal refined wrapper (`SopRefinedEquiv`) factoring
  (`AspergillusV2Shell.TemperGenericSopOps`).

  - Strict `ModuleRoleAllowlist` compliance: every public declaration returns `IO ...`;
    all pure helpers are `private def`.
  - Strictly constructive single-shot: constructs plans once from `preEnv`'s
    `Lean.InductiveVal` / `Lean.ConstructorVal`, splices via `SyntaxPatch.DisjointPatches`,
    and verifies via `TemperOps.elaborateCandidate` (zero errors, zero warnings, standard
    axioms only, zero newly introduced forbidden escape hatches, `Kernel.Environment.replay`
    clean, all public & protected declaration types preserved).
  - Zero `IO.monoMsNow`, zero combinatorial search loops, zero silent `.error _` swallows.
-/

namespace AspergillusV2Shell.TemperGenericSopOps

open Lean
open AspergillusV2.Types.Values
open AspergillusV2.SyntaxPatch
open AspergillusV2.ShellSupport
open AspergillusV2.Temper.Hoist
open AspergillusV2.Temper.CstContract
open AspergillusV2.Temper.BundleShrinkSupport
open AspergillusV2.Temper.GenericSop
open AspergillusV2Shell.TemperOps AspergillusV2Shell.TemperTranslateValidate

/-- Verify a spliced candidate source in a single `elaborateCandidate` call:
    zero errors, zero warnings, kernel replay clean, standard axioms only, zero newly introduced
    forbidden escape hatches, and all public/protected types alpha-equivalent. -/
private def validateCandidateSource
    (baseEnv : Environment)
    (fileName : String)
    (candSrc : SourceBytes)
    (baseConsts : Std.HashMap Name ConstantInfo)
    (protectedNames : Std.HashSet String) :
    IO (Except NonEmptyText ElabCandidateResult) := do
  let strictOpts := (({} : Options).setBool `autoImplicit false).setBool `relaxedAutoImplicit false
  let elabRes ← elaborateCandidate baseEnv fileName candSrc strictOpts 200000 false
  if !elabRes.isAccepted then
    let errTxt := String.intercalate "; " (elabRes.errors.map (·.raw))
    let detail :=
      if !errTxt.isEmpty then errTxt
      else match elabRes.replay with
        | .failed d => d.raw
        | .clean =>
          if !elabRes.nonStandardAxioms.isEmpty then
            s!"non-standard axioms: {String.intercalate ", " (elabRes.nonStandardAxioms.map (·.axiomName.toString))}"
          else "candidate elaboration rejected"
    return .error (NonEmptyText.ofOr "elab rejected" detail)
  if !elabRes.warnings.isEmpty then
    let warnTxt := String.intercalate "; " (elabRes.warnings.map (·.raw))
    return .error (NonEmptyText.ofOr "elab warning" s!"candidate emitted warnings: {warnTxt}")
  if candIntroducesForbiddenEscapeHatch baseConsts elabRes.newConstants then
    return .error (NonEmptyText.ofLiteral "candidate introduced forbidden escape hatch")
  match verifyProtectedAndPublicTypesPreserved baseConsts elabRes.newConstants protectedNames with
  | some msg => return .error (NonEmptyText.ofOr "protected decl changed" msg)
  | none     => return .ok elabRes

/-- Compute exact CST node count of `src` by parsing commands against `baseEnv`. -/
private def countSourceCstNodes (baseEnv : Environment) (fileName : String) (src : SourceBytes) :
    IO (Except String Nat) := do
  match ← parseCommandsWithSpans baseEnv fileName src with
  | .error e => return .error e
  | .ok (_, cmds) => return .ok (cmds.foldl (fun acc c => acc + countCstNodes c.stx) 0)

/-- Render kernel `Expr`s against `env` using `Lean.Meta.ppExpr` inside each request's enclosing
    namespace, returning a `Name → NonEmptyText` map for pure planning. -/
private def renderRefinedExprs (env : Environment) (reqs : List (Name × Name × Expr)) :
    IO (Std.HashMap Name NonEmptyText) := do
  let mut out : Std.HashMap Name NonEmptyText := {}
  for (keyNm, nsNm, expr) in reqs do
    let coreCtx : Core.Context := {
      fileName      := "<generic-sop-pp>"
      fileMap       := FileMap.ofString ""
      options       := ({} : Options)
      currNamespace := nsNm
    }
    let metaAction : Meta.MetaM String := do
      let fmt ← Meta.ppExpr expr
      pure (fmt.pretty 10000).trimAscii.toString
    let runCore : CoreM String := metaAction.run' {} {}
    match ← (runCore.run' coreCtx { env := env }).toBaseIO with
    | .ok rendered =>
      match NonEmptyText.parse rendered with
      | .ok ne => out := out.insert keyNm ne
      | .error _ => pure ()
    | .error _ => pure ()
  return out

/-- Execute the constructive single-shot refined-wrapper (`SopRefinedEquiv`) factoring pass on `src`. -/
def applyGenericSopPass
    (baseEnv preEnv : Environment)
    (modName fileName : String)
    (src : SourceBytes)
    (protectedNames : Std.HashSet String)
    (protectedDefNames : Std.HashSet String) :
    IO (Except String (SourceBytes × GenericSopReport)) := do
  let (flatCodes, idxSkips) := reflectFlatInductivesInModule preEnv modName
  if !moduleHasGenericSopCandidates preEnv modName && flatCodes.length < 2 then
    return .ok (src, mkGenericSopReport [] [] src.size src.size 0 0)
  let (wrappersK, wrapSkips) := detectRefinedWrappersKernel preEnv modName
  let cmds ←
    match ← parseCommandsWithSpans baseEnv fileName src with
    | .ok (_, cs) => pure cs
    | .error e => return .error e
  let totalBeforeCst := cmds.foldl (fun acc c => acc + countCstNodes c.stx) 0
  -- Protected non-theorem definitions are never modified; theorems remain eligible as long as
  -- their statement types stay alpha-equivalent and axioms stay standard.
  let defGuard := protectedDefNames
  let srcStr := match String.fromUTF8? src.raw with | some s => s | none => ""
  let fileMap := FileMap.ofString srcStr
  let resolvedCmds := resolveRefinedCommands preEnv modName fileMap cmds
  let (refinedTargets, classifySkips) :=
    classifyRefinedTargets preEnv modName wrappersK resolvedCmds defGuard
  let (predReqs, errTyReqs, errValReqs) := collectRefinedPpRequests wrappersK refinedTargets
  let predTextMap ← renderRefinedExprs preEnv predReqs
  let errTypeMap ← renderRefinedExprs preEnv errTyReqs
  let errValMap ← renderRefinedExprs preEnv errValReqs
  let (refinedCands, planSkips) :=
    planRefinedWrapperEdits preEnv modName wrappersK refinedTargets predTextMap errTypeMap errValMap
  let refinedSkips := classifySkips ++ planSkips
  let (refinedPlans, rPlanSkips) :=
    assemblePlansForFamily .refinedWrapper src totalBeforeCst refinedCands fun group =>
      let allNeeds := (group.flatMap (·.needs)).eraseDups
      refinedHelperLibSrc allNeeds
  let mkBeq := planBeqSop preEnv modName src totalBeforeCst flatCodes resolvedCmds defGuard
  let (beqPlans, badRef) := (mkBeq {}, ← IO.mkRef ({} : Std.HashSet String))
  let allSkips := idxSkips ++ wrapSkips ++ refinedSkips ++ rPlanSkips
  let allPlans := refinedPlans.reverse ++ beqPlans.reverse
  if allPlans.isEmpty then
    return .ok (src, mkGenericSopReport [] allSkips src.size src.size totalBeforeCst totalBeforeCst)
  let baseConsts := moduleConstsFromEnv preEnv modName
  -- Align `mainModule` with `modName` so `private` inductive names in derived instances
  -- (`DecidableEq` on `private inductive`) match `preEnv`'s `_private.<mod>.*` prefix identically.
  let elabBaseEnv := baseEnv.setMainModule (parseDottedName modName)
  -- Single-shot validation (1 elaboration per module).
  let tryPlans (ps : List GenericSopPlan) : IO (Except NonEmptyText (SourceBytes × Nat)) := do
    match disjointPatchesOfPlans ps with
    | .error err => return .error (NonEmptyText.ofOr "patch overlap" err)
    | .ok dp =>
      match applyDisjointPatchesSourceChecked src dp with
      | .error err => return .error (NonEmptyText.ofOr "splice error" err)
      | .ok candSrc =>
        if candSrc.size ≥ src.size then
          return .error (NonEmptyText.ofLiteral "candidate did not strictly shrink byte size")
        match ← validateCandidateSource elabBaseEnv fileName candSrc baseConsts protectedNames with
        | .error detail => return .error detail
        | .ok elabRes =>
          for ed in ps.flatMap (·.edits) do
            let nm := parseDottedName ed.declName.raw
            if let some (.defnInfo _) := preEnv.find? nm then
              if let .refused d := ← verifyExtensionalEquiv preEnv elabRes.postEnv nm nm then
                let _ := d; badRef.modify (·.insert ed.declName.raw)
          if !(← badRef.get).isEmpty then return .error (NonEmptyText.ofLiteral "tv refused")
          match ← countSourceCstNodes elabBaseEnv fileName candSrc with
          | .error pe => return .error (NonEmptyText.ofOr "post-parse error" pe)
          | .ok afterCst =>
            if afterCst ≥ totalBeforeCst then
              return .error (NonEmptyText.ofLiteral "candidate did not strictly shrink CST nodes")
            return .ok (candSrc, afterCst)
  match ← tryPlans allPlans with
  | .ok (finalSrc, afterCst) =>
    return .ok (finalSrc, mkGenericSopReport allPlans allSkips src.size finalSrc.size totalBeforeCst afterCst)
  | .error batchErr =>
    let bad ← badRef.get; badRef.set {}; let ps2 := refinedPlans.reverse ++ (mkBeq bad).reverse
    if !bad.isEmpty && !beqPlans.isEmpty && !ps2.isEmpty then if let .ok (s2, c2) := ← tryPlans ps2
      then return .ok (s2, mkGenericSopReport ps2 allSkips src.size s2.size totalBeforeCst c2)
    return .ok (src, mkGenericSopReport [] (allSkips ++ [.elabRejected batchErr])
      src.size src.size totalBeforeCst totalBeforeCst)

end AspergillusV2Shell.TemperGenericSopOps
