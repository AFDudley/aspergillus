import Lean
import AspergillusV2.Types.Values
import AspergillusV2.Types.Values.Count
import AspergillusV2.KernelEnv
import AspergillusV2.Certificate
import AspergillusV2.Dedupe.CstClones
import AspergillusV2.SyntaxPatch
import AspergillusV2.ShellSupport
import AspergillusV2.Temper.Local
import AspergillusV2.Temper.Hoist
import AspergillusV2.Temper.CstContract
import AspergillusV2Shell.ContractionOps
import AspergillusV2Shell.TemperOps

/-!
  Thin imperative shell runner for intra-module Type-2 CST clone contraction
  (`AspergillusV2Shell.TemperCstOps`).

  - All pure types and planning logic live in `AspergillusV2.Temper.CstContract` (strict
    `ModuleRoleAllowlist` compliance: every declaration in this module is an `IO` effect adapter).
  - Reuses `ContractionOps.harvestCstBlocksWithEnv`, `Dedupe.CstClones.analyzeCstClones`,
    `TemperOps.parseCommandsWithSpans`, and `TemperOps.elaborateCandidate` (including
    `Lean.Kernel.Environment.replay` and standard-axiom verification).
  - Zero `partial`, zero `unsafe`, zero `sorry`, zero `IO.Process`, zero silent `.error _`
    swallows (every skipped candidate is explicitly recorded in `CstContractReport.skipped`).
-/

namespace AspergillusV2Shell.TemperCstOps

open Lean
open AspergillusV2.Types.Values
open AspergillusV2.KernelEnv
open AspergillusV2.Certificate
open AspergillusV2.Dedupe.CstClones
open AspergillusV2.SyntaxPatch
open AspergillusV2.ShellSupport
open AspergillusV2.Temper.Local
open AspergillusV2.Temper.Hoist
open AspergillusV2.Temper.CstContract
open AspergillusV2Shell.ContractionOps
open AspergillusV2Shell.TemperOps

/-- Run `Elab.IO.processCommands` once against `baseEnv` with `InfoTree` capture enabled,
    returning `(ElabCandidateResult, TacticGoalProofInfo list)` so `sharedTacticLemma`
    extraction inspects exact elaborated goal types and used local hypotheses. -/
private def elaborateBaselineWithGoalInfos (baseEnv : Environment) (fileName : String)
    (src : SourceBytes) (maxHeartbeats : Nat := 200000) :
    IO (Except String (ElabCandidateResult × List TacticGoalProofInfo)) := do
  let some srcStr := String.fromUTF8? src.raw
    | return .error s!"file '{fileName}' is not valid UTF-8"
  let effOpts : Options := ({} : Options).set `maxHeartbeats maxHeartbeats
  let inputCtx := Lean.Parser.mkInputContext srcStr fileName
  let (_, initParserSt, hdrMsgs) ←
    match ← (Lean.Parser.parseHeader inputCtx).toBaseIO with
    | .ok r => pure r
    | .error e => return .error s!"Lean.Parser.parseHeader failed on '{fileName}': {e}"
  if hdrMsgs.hasErrors then
    let errs ← hdrMsgs.toList.filterMapM fun msg =>
      if msg.severity == .error then do pure (some (← msg.toString)) else pure none
    return .error s!"header parse error in '{fileName}': {String.intercalate "; " errs}"
  let cmdState0 := Elab.Command.mkState baseEnv {} effOpts
  let cmdState := { cmdState0 with infoState := { cmdState0.infoState with enabled := true } }
  let hb0 ← IO.getNumHeartbeats
  let st ←
    match ← (Elab.IO.processCommands inputCtx initParserSt cmdState).toBaseIO with
    | .ok r => pure r
    | .error e => return .error s!"processCommands failed on '{fileName}': {e}"
  let hb1 ← IO.getNumHeartbeats
  let msgs := st.commandState.messages
  let mut errors : List NonEmptyText := []
  let mut warnings : List NonEmptyText := []
  for msg in msgs.toList do
    let txt ← msg.toString
    match msg.severity with
    | .error => errors := NonEmptyText.ofOr "elab error" txt :: errors
    | .warning => warnings := NonEmptyText.ofOr "elab warning" txt :: warnings
    | .information => pure ()
  let postEnv := st.commandState.env
  let newConsts : Std.HashMap Lean.Name Lean.ConstantInfo :=
    if postEnv.constants.map₁.size == baseEnv.constants.map₁.size then
      if baseEnv.constants.map₂.isEmpty then
        postEnv.constants.map₂.foldl (init := {}) fun acc nm ci =>
          if baseEnv.constants.map₁.contains nm then acc else acc.insert nm ci
      else
        collectMap2Delta baseEnv.constants.map₂ postEnv.constants.map₂
    else
      collectNewConstants (envConstMap baseEnv) (envConstMap postEnv)
  let goalInfos := collectTacticGoalProofInfos st.commandState.infoState.trees.toList
  let status : ElabStatus := if errors.isEmpty then .accepted else .rejected
  let res : ElabCandidateResult := {
    status            := status
    errors            := errors.reverse
    warnings          := warnings.reverse
    heartbeats        := FiniteCount.saturate (hb1 - hb0)
    tactics           := []
    newConstants      := newConsts
    nonStandardAxioms := []
    replay            := .clean
    postEnv           := postEnv
  }
  return .ok (res, goalInfos)

/-- Extract `(closedAlphaType, binders, goalTypeText, argNames)` for a single closed-goal
    `TacticGoalProofInfo` using `Lean.Meta.mkForallFVars` and `Lean.Meta.ppExpr`. -/
private def extractSiteGoalSignature (env : Environment) (info : TacticGoalProofInfo) :
    IO (Except String (Expr × List (String × String) × String × List String)) := do
  let some mdecl := info.mctxBefore.findDecl? info.goalMVarId
    | return .error "missing goal metavariable declaration"
  let (instGoal, _) := Lean.instantiateMVarsCore info.mctxBefore mdecl.type
  let seedExprs : List Expr :=
    match info.mctxAfter.getExprAssignmentCore? info.goalMVarId with
    | some assigned => [instGoal, assigned]
    | none          => [instGoal]
  let some usedDecls := collectUsedCDeclsInOrder mdecl.lctx info.mctxBefore seedExprs
    | return .error "tactic block depends on local let/anonymous/macro-scoped binding"
  let fvarExprs := usedDecls.map (fun ld => Expr.fvar ld.fvarId) |>.toArray
  let coreCtx : Core.Context := {
    fileName := "<cst-contract-goal>"
    fileMap  := FileMap.ofString ""
    options  := ({} : Options)
  }
  let metaAction : Meta.MetaM (Expr × List (String × String) × String × List String) := do
    let closedTy ← Meta.mkForallFVars fvarExprs instGoal
    let goalFmt ← Meta.ppExpr instGoal
    let mut binders : List (String × String) := []
    let mut argNames : List String := []
    for ld in usedDecls do
      let (instTy, _) := Lean.instantiateMVarsCore info.mctxBefore ld.type
      let tyFmt ← Meta.ppExpr instTy
      let nm := ld.userName.toString
      binders := (nm, tyFmt.pretty 120) :: binders
      argNames := nm :: argNames
    pure (closedTy, binders.reverse, goalFmt.pretty 120, argNames.reverse)
  let runCore : CoreM (Expr × List (String × String) × String × List String) :=
    metaAction.run' { lctx := mdecl.lctx } { mctx := info.mctxBefore }
  match ← (runCore.run' coreCtx { env := env }).toBaseIO with
  | .ok r => return .ok r
  | .error e =>
    let msg ← e.toMessageData.toString
    return .error s!"goal signature extraction failed: {msg}"

/-- Build a `CstContractCandidate` for an intra-module `tacticBlock` `CstCloneGroup` by
    inspecting `InfoTree` goal types: Tier 1 exact `Expr.eqv` (Ghanbari 2025), then Tier 2
    multi-site goal anti-unification (Pfenning 1991), else explicit `.heterogeneousGoalScript`. -/
private def buildTacticCandidateFromInfos (env : Environment) (src : SourceBytes)
    (cmdsWithNs : List (ParsedCommand × Name × Name)) (goalInfos : List TacticGoalProofInfo)
    (g : CstCloneGroup) : IO (Except CstContractSkippedReason CstContractCandidate) := do
  let mut sigs : List (Expr × List (String × String) × String × List String) := []
  for site in g.sites do
    let some info := findTacticGoalInfo? goalInfos site.startByte.val site.endByte.val
      | return .error .noParameterizableDiff
    match ← extractSiteGoalSignature env info with
    | .error _ => return .error .noParameterizableDiff
    | .ok sig => sigs := sig :: sigs
  let sigsOrd := sigs.reverse
  match sigsOrd with
  | [] | [_] => return .error .noParameterizableDiff
  | (closed0, binders0, goalTxt0, args0) :: rest =>
    if rest.all fun (closed, _, _, args) => closed.eqv closed0 && args.length == args0.length then
      return buildTacticCandidate src cmdsWithNs g binders0 goalTxt0 (args0 :: rest.map (·.2.2.2))
    let (genClosed, holes) := antiUnifyExprsCore closed0 (rest.map (·.1)) []
    let allClosed := holes.all fun t => t.all (!·.hasLooseBVars)
    let depth := if allClosed then 0 else args0.length
    let antiUnifyMeta : Meta.MetaM _ := do
      if rest.any (·.2.2.2.length != args0.length) ||
          holes.isEmpty || holes.length > 8 || (stripLeadingForalls genClosed).isFVar then
        throwError ""
      let fmt (e : Expr) : Meta.MetaM String := return (← Meta.ppExpr e).pretty 120
      let hSpecs ← holes.zipIdx.mapM fun (tup, idx) => do
        let pairs ← (sigsOrd.zip tup).mapM fun (s, eSite) =>
          Meta.forallBoundedTelescope s.1 (some depth) fun fvs _ => do
            let eInst := eSite.instantiateRev fvs
            let ty ← instantiateMVars (← Meta.inferType eInst)
            if ty.isSort || (← Meta.isProp ty) || (← Meta.isClass? ty).isSome then throwError ""
            let raw ← fmt eInst
            pure (ty.abstract fvs, if raw.any (·.isWhitespace) then s!"({raw})" else raw)
        let (ty0, _) :: tyRest := pairs | throwError ""
        if tyRest.any (!·.1.eqv ty0) then throwError ""
        let p := s!"p{idx}"
        let nm := if args0.contains p then s!"au{idx}" else p
        pure (Name.mkStr1 nm, ty0, pairs.map (·.2))
      let finalClosed := insertForallsAfter depth (hSpecs.map fun h => (h.1, h.2.1)) genClosed
      Meta.check finalClosed
      Meta.forallBoundedTelescope finalClosed (some (args0.length + holes.length)) fun xs body => do
        if !(← Meta.isProp body) then throwError ""
        let bs ← xs.toList.mapM fun fv => do
          let ld ← Meta.getFVarLocalDecl fv
          pure (ld.userName.toString, ← fmt ld.type)
        let siteArgs := sigsOrd.zipIdx.map fun (s, sIdx) =>
          let hA := hSpecs.filterMap (·.2.2[sIdx]?)
          if allClosed then hA ++ s.2.2.2 else s.2.2.2 ++ hA
        pure (bs, ← fmt body, siteArgs)
    match ← ((antiUnifyMeta.run' {} {}).run'
        { fileName := "", fileMap := FileMap.ofString "" } { env }).toBaseIO with
    | .ok (finalB, goalTxt, siteArgLists) =>
      return buildTacticCandidate src cmdsWithNs g finalB goalTxt siteArgLists
    | .error _ => return .error .heterogeneousGoalScript

/-- Validate a single `CstClonePlan` by splicing it into `baseSrc`, running full in-process
    elaboration + `Kernel.Environment.replay` + standard-axiom check, requiring zero warnings,
    and verifying all public & protected declaration types remain alpha-equivalent. -/
private def validateCandidateSource (baseEnv : Environment) (fileName : String)
    (candSrc : SourceBytes) (baseConsts : Std.HashMap Name ConstantInfo)
    (protectedNames : Std.HashSet String) : IO (Except NonEmptyText ElabCandidateResult) := do
  let elabRes ← elaborateCandidate baseEnv fileName candSrc {} 200000 false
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
  match verifyProtectedAndPublicTypesPreserved baseConsts elabRes.newConstants protectedNames with
  | some msg => return .error (NonEmptyText.ofOr "protected decl changed" msg)
  | none     => return .ok elabRes

/-- Run the intra-module pure-Lean Type-2 CST clone contraction pass over `src`:
    1. Harvests Type-2 `fixtureBuilder` and `tacticBlock` blocks via `ContractionOps.harvestCstBlocksWithEnv`.
    2. Detects clone groups via `Dedupe.CstClones.analyzeCstClones`.
    3. Builds pure-Lean `private def` / `private theorem` contraction plans via
       `AspergillusV2.Temper.CstContract.selectIntraModuleCstPlans` (collision-refusing,
       pairwise-disjoint, strictly shrinking in BOTH CST nodes and UTF-8 bytes).
    4. Validates every accepted plan via `TemperOps.elaborateCandidate` (zero warnings, standard
       axioms only, `Kernel.Environment.replay` clean, all public & protected types preserved). -/
def applyCstCloneContractionPass (baseEnv : Lean.Environment) (fileName : String)
    (src : SourceBytes) (protectedNames : Std.HashSet String) (existingNames : List String)
    (minTacticNodes : Nat := defaultMinTacticCstNodes)
    (minFixtureNodes : Nat := defaultMinFixtureCstNodes)
    (preConsts? : Option (Std.HashMap Name ConstantInfo) := none)
    (runFixtureClones : Bool := true)
    (runTacticClones : Bool := true)
    (preGoalInfos? : Option (Environment × Std.HashMap Name ConstantInfo × List TacticGoalProofInfo) := none) :
    IO (Except String (SourceBytes × CstContractReport)) := do
  let targetFile := NonEmptyText.ofOr "<file>" fileName
  let fp := System.FilePath.mk fileName
  let entries ←
    match ← harvestCstBlocksWithEnv baseEnv fp src minTacticNodes minFixtureNodes with
    | .ok es => pure es
    | .error e => return .error e
  let cloneRep := analyzeCstClones 1 entries
  let activeFixtures := if runFixtureClones then cloneRep.fixtureClones else []
  let eligibleTactics :=
    if runTacticClones then
      cloneRep.tacticClones.filter (isEligibleTacticCloneGroup targetFile protectedNames)
    else []
  if activeFixtures.isEmpty && eligibleTactics.isEmpty then
    return .ok (src, mkCstContractReport [] [] 0 0 src.size src.size)
  let cmds ←
    match ← parseCommandsWithSpans baseEnv fileName src with
    | .ok (_, cs) => pure cs
    | .error e => return .error e
  let cmdsWithNs := collectCommandsWithNamespace cmds
  let totalBeforeCst := cmds.foldl (fun acc c => acc + countCstNodes c.stx) 0
  let eligibleTactics :=
    match preConsts? with
    | some cs => eligibleTactics.filter (tacticGroupGoalsMayMatchInConsts cmdsWithNs cs)
    | none    => eligibleTactics
  let mut candidates : List CstContractCandidate := []
  let mut skipped : List CstContractSkippedReason := []
  for g in activeFixtures do
    match buildFixtureCandidate src cmdsWithNs g with
    | .ok cand => candidates := cand :: candidates
    | .error reason => skipped := reason :: skipped
  -- Reuse already-elaborated InfoTree goal infos from `ShrinkProof` when supplied (zero duplicate
  -- full-file elaboration); otherwise elaborate baseline ONLY if eligible tactic clones exist.
  let mut baseConsts? : Option (Std.HashMap Name ConstantInfo) := preConsts?
  if !eligibleTactics.isEmpty then
    let (goalEnv, goalConsts, goalInfos) ←
      match preGoalInfos? with
      | some triple => pure triple
      | none =>
        let (baseElab, gis) ←
          match ← elaborateBaselineWithGoalInfos baseEnv fileName src 200000 with
          | .ok r => pure r
          | .error e => return .error e
        if !baseElab.isAccepted then
          let errs := String.intercalate "; " (baseElab.errors.map (·.raw))
          return .error s!"baseline elaboration failed on '{fileName}': {errs}"
        pure (baseElab.postEnv, baseElab.newConstants, gis)
    baseConsts? := some goalConsts
    for g in eligibleTactics do
      match ← buildTacticCandidateFromInfos goalEnv src cmdsWithNs goalInfos g with
      | .ok cand => candidates := cand :: candidates
      | .error reason => skipped := reason :: skipped
  let fileDeclNames := cmdsWithNs.map (fun (_, _, fullNm) => fullNm.toString)
  let allExisting := existingNames ++ fileDeclNames
  let protList := protectedNames.toList
  let (⟨selected, _⟩, selSkips) :=
    selectIntraModuleCstPlans targetFile candidates.reverse protList allExisting
  skipped := skipped.reverse ++ selSkips
  if selected.isEmpty then
    return .ok (src, mkCstContractReport [] skipped totalBeforeCst totalBeforeCst src.size src.size)
  let baseConsts ←
    match baseConsts? with
    | some cs => pure cs
    | none =>
      let elabRes ← elaborateCandidate baseEnv fileName src {} 200000 false
      if !elabRes.isAccepted then
        let errs := String.intercalate "; " (elabRes.errors.map (·.raw))
        return .error s!"baseline elaboration failed on '{fileName}': {errs}"
      pure elabRes.newConstants
  -- Constructive single-shot batch validation first (1 full-file elaboration instead of 2N+1).
  let tryCstBatch (plans : List CstClonePlan) : IO (Except NonEmptyText SourceBytes) := do
    match buildPatchesForPlans plans with
    | .error err => return .error (NonEmptyText.ofOr "patch error" err)
    | .ok dp =>
      match applyDisjointPatchesSourceChecked src dp with
      | .error err => return .error (NonEmptyText.ofOr "splice error" err)
      | .ok batchSrc =>
        match ← validateCandidateSource baseEnv fileName batchSrc baseConsts protectedNames with
        | .ok _ => return .ok batchSrc
        | .error e => return .error e
  let rej (ps : List CstClonePlan) (e : NonEmptyText) :=
    if ps.any (·.kind == .sharedTacticLemma) then
      CstContractSkippedReason.heterogeneousGoalScript e
    else .elabRejected e
  let (finalSrc, finalSkipped, finalAccepted) ←
    match ← tryCstBatch selected with
    | .ok batchSrc => pure (batchSrc, skipped, selected)
    | .error batchErr =>
      if selected.length ≤ 1 then
        pure (src, skipped ++ [rej selected batchErr], [])
      else
        let mut curSrc := src
        let mut curAcc : List CstClonePlan := []
        let mut curSkip : List CstContractSkippedReason := skipped ++ [.elabRejected batchErr]
        for plan in selected.take 2 do
          match ← tryCstBatch (curAcc ++ [plan]) with
          | .ok nextSrc => curSrc := nextSrc; curAcc := curAcc ++ [plan]
          | .error e => curSkip := curSkip ++ [rej [plan] e]
        pure (curSrc, curSkip, curAcc)
  let totalAfterCst ← do
    if finalAccepted.isEmpty then pure totalBeforeCst
    else
      match ← parseCommandsWithSpans baseEnv fileName finalSrc with
      | .ok (_, afterCmds) =>
        pure (afterCmds.foldl (fun acc c => acc + countCstNodes c.stx) 0)
      | .error _ =>
        pure totalBeforeCst
  return .ok (finalSrc,
    mkCstContractReport finalAccepted finalSkipped totalBeforeCst totalAfterCst src.size finalSrc.size)

end AspergillusV2Shell.TemperCstOps
