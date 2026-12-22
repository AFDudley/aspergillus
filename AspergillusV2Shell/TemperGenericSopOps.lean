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
import AspergillusV2Shell.TemperOps

/-!
  Thin imperative shell runner for datatype-generic flat n-ary SOP (`SopNP`/`SopNS`/`SopEquiv`)
  and nominal refined wrapper (`SopRefinedEquiv`) factoring (`AspergillusV2Shell.TemperGenericSopOps`).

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
open AspergillusV2Shell.TemperOps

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

/-- Execute the constructive single-shot datatype-generic SOP + `RefinedEquiv` pass on `src`:
    1. Classifies inductives from `preEnv` (`numIndices = 0` accepted; `numIndices > 0` refused).
    2. Plans Family 1 (`refinedWrapper`), Family 2 (`taggedCodecRoundTrip`), and Family 3
       (`flatInductiveLaws`) rewrites directly from syntax + `preEnv` metadata.
    3. Splices via `SyntaxPatch.DisjointPatches` and verifies ONCE via
       `TemperOps.elaborateCandidate` (falling back at most once per family if the combined
       batch is rejected). -/
def applyGenericSopPass
    (baseEnv preEnv : Environment)
    (modName fileName : String)
    (src : SourceBytes)
    (protectedNames : Std.HashSet String)
    (protectedDefNames : Std.HashSet String) :
    IO (Except String (SourceBytes × GenericSopReport)) := do
  if !moduleHasGenericSopCandidates preEnv modName src then
    return .ok (src, mkGenericSopReport [] [] src.size src.size 0 0)
  let (flats, idxSkips) := detectFlatInductivesInModule preEnv modName
  let (wrappers, wrapSkips) := detectRefinedWrappersInModule preEnv modName
  let cmds ←
    match ← parseCommandsWithSpans baseEnv fileName src with
    | .ok (_, cs) => pure cs
    | .error e => return .error e
  let totalBeforeCst := cmds.foldl (fun acc c => acc + countCstNodes c.stx) 0
  let cmdsWithNs := collectCommandsWithNamespace cmds
  -- Protected non-theorem definitions are never modified; theorems remain eligible as long as
  -- their statement types stay alpha-equivalent and axioms stay standard.
  let defGuard := protectedDefNames
  let (refinedCands, refinedSkips) := planRefinedWrapperEdits wrappers cmdsWithNs src defGuard
  let (codecCands, codecSkips) := planCodecRoundTripEdits flats cmdsWithNs src defGuard
  let (lawCands, lawSkips) := planFlatInductiveLawEdits flats cmdsWithNs src defGuard
  let (refinedPlans, rPlanSkips) :=
    assemblePlansForFamily .refinedWrapper src totalBeforeCst refinedCands fun group =>
      let allNeeds := (group.flatMap (·.needs)).eraseDups
      refinedHelperLibSrc allNeeds
  let (codecPlans, cPlanSkips) :=
    assemblePlansForFamily .taggedCodecRoundTrip src totalBeforeCst codecCands fun _ =>
      sopCodecHelperLibSrc
  let (lawPlans, lPlanSkips) :=
    assemblePlansForFamily .flatInductiveLaws src totalBeforeCst lawCands fun _ => ""
  let allSkips :=
    idxSkips ++ wrapSkips ++ refinedSkips ++ codecSkips ++ lawSkips ++
    rPlanSkips ++ cPlanSkips ++ lPlanSkips
  let allPlans := refinedPlans.reverse ++ codecPlans.reverse ++ lawPlans.reverse
  if allPlans.isEmpty then
    return .ok (src, mkGenericSopReport [] allSkips src.size src.size totalBeforeCst totalBeforeCst)
  let baseConsts := moduleConstsFromEnv preEnv modName
  -- Align `mainModule` with `modName` so `private` inductive names in derived instances
  -- (`DecidableEq` on `private inductive`) match `preEnv`'s `_private.<mod>.*` prefix identically.
  let elabBaseEnv := baseEnv.setMainModule (parseDottedName modName)
  -- Single-shot combined validation first (fast path: 1 elaboration per module).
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
        | .ok _ =>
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
    -- Single constructive retry per family (no combinatorial search).
    let familyBatches := [refinedPlans.reverse, codecPlans.reverse, lawPlans.reverse].filter (!·.isEmpty)
    if familyBatches.length ≤ 1 then
      return .ok (src, mkGenericSopReport [] (allSkips ++ [.elabRejected batchErr])
        src.size src.size totalBeforeCst totalBeforeCst)
    let mut acceptedPlans : List GenericSopPlan := []
    let mut bestResult? : Option (SourceBytes × Nat) := none
    let mut curSkips : List SopSkipReason := allSkips ++ [.elabRejected batchErr]
    for fb in familyBatches do
      let trial := acceptedPlans ++ fb
      match ← tryPlans trial with
      | .ok res =>
        acceptedPlans := trial
        bestResult? := some res
      | .error err => curSkips := curSkips ++ [.elabRejected err]
    match bestResult? with
    | none =>
      return .ok (src, mkGenericSopReport [] curSkips src.size src.size totalBeforeCst totalBeforeCst)
    | some (finalSrc, afterCst) =>
      return .ok (finalSrc, mkGenericSopReport acceptedPlans curSkips src.size finalSrc.size totalBeforeCst afterCst)

end AspergillusV2Shell.TemperGenericSopOps
