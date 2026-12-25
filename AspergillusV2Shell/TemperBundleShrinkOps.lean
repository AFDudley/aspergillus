import Lean
import AspergillusV2.Types.Values
import AspergillusV2.Types.Values.Count
import AspergillusV2.Types.Values.Digest
import AspergillusV2.SyntaxPatch
import AspergillusV2.Dedupe
import AspergillusV2.Certificate
import AspergillusV2.Machine.Slice0
import AspergillusV2.ShellSupport
import AspergillusV2.Temper.Naming
import AspergillusV2.Temper.Bundle
import AspergillusV2.Temper.ShrinkProof
import AspergillusV2.Temper.BundleShrinkSupport
import AspergillusV2.Temper.CstContract
import AspergillusV2.Temper.CacheKey
import AspergillusV2Shell.TemperOps
import AspergillusV2Shell.ContractionOps
import AspergillusV2Shell.TemperCacheOps

/-!
  Thin shell runner for `Temper.Naming`, `Temper.Bundle`, and `Temper.ShrinkProof`
  (`AspergillusV2Shell.TemperBundleShrinkOps`).

  - Uses `TemperOps.preloadEnvWithParsers`, `parseCommandsWithSpans`, `reprintCommand`,
    `elaborateCandidate` (in-process `Lean.Elab` + `InfoTree` + `IO.getNumHeartbeats` +
    `Lean.Kernel.Environment.replay`), `Dedupe.exprDagNodeCount`, and
    `ContractionOps.contractTargetedSourceWith` (in-memory targeted post-shrink cleanup stripping
    only statically dead private declarations and orphaned/modified `have`/`let` bindings while
    preserving every non-private declaration and type).
  - All pure types and logic reside in `AspergillusV2.Temper.{Naming,Bundle,ShrinkProof}`.
  - Zero `partial`, zero `unsafe`, zero `sorry`, zero `!`/`getD`/`panic*`, zero subprocesses.
-/

namespace AspergillusV2Shell.TemperBundleShrinkOps

open Lean
open AspergillusV2.Types.Values
open AspergillusV2.SyntaxPatch
open AspergillusV2.ShellSupport
open AspergillusV2.Temper.Naming
open AspergillusV2.Temper.Bundle
open AspergillusV2.Temper.ShrinkProof
open AspergillusV2.Temper.BundleShrinkSupport
open AspergillusV2Shell.TemperOps

private def collectTargetEnv (baseEnv : Environment) (fileName : String) (src : SourceBytes) :
    IO (Except String (List ParsedCommand × ElabCandidateResult)) := do
  let cmds ←
    match ← parseCommandsWithSpans baseEnv fileName src with
    | .ok (_, cs) => pure cs
    | .error e => return .error e
  let res ← elaborateCandidate baseEnv fileName src
  if !res.isAccepted then
    return .error s!"baseline elaboration failed on '{fileName}': {repr res.errors}"
  return .ok (cmds, res)

/-- Run the deterministic `Temper.Naming` + `Temper.Bundle` pass over a single Lean buffer:
    - Reuses Di-Cosmo-isomorphic existing structures in `baseEnv`.
    - Otherwise matches `glossaryText` or synthesizes a PascalCase compound (zero `_1` gensym).
    - Emits the bundled `structure` + `@[simp]` projections + `@[ext]` lemma, rewrites members
      in topological order, co-rewrites lifted `Child.field` projections via Lean 4 `InfoTree`,
      elaborates in-process, and replays through the Lean kernel. -/
def runBundlePass (baseEnv : Environment) (fileName : String) (src : SourceBytes)
    (specs : List ConceptBundleSpec)
    (glossaryText : String := "")
    (targetNamespace : Lean.Name := .anonymous)
    (targetModules : List NonEmptyText := []) :
    IO (Except String BundlePassReport) := do
  let existingSigs := extractExistingStructSigs baseEnv targetModules
  let existingNames := collectExistingDeclNames baseEnv
  let glossary := parseGlossaryMarkdown glossaryText
  let nameSpecs := specs.map (·.nameSpec)
  let resolutions := resolveConceptNames existingSigs existingNames glossary targetNamespace nameSpecs
  let results := (resolutions.zip specs).map fun (res, spec) => planConceptBundle res spec
  let liftedTargets := collectLiftedProjTargets specs results
  let projPatches ←
    if liftedTargets.isEmpty then pure []
    else
      let some srcStr := String.fromUTF8? src.raw | return .error "invalid UTF-8"
      let inputCtx := Lean.Parser.mkInputContext srcStr fileName
      let .ok (_, pSt, hdrMsgs) ← (Lean.Parser.parseHeader inputCtx).toBaseIO
        | return .error "parseHeader failed"
      let .ok st ← (Elab.IO.processCommands inputCtx pSt
        (Elab.Command.mkState baseEnv {} {})).toBaseIO | return .error "InfoTree elab failed"
      if hdrMsgs.hasErrors || st.commandState.messages.hasErrors then
        return .error "baseline InfoTree elab failed"
      match planLiftedProjCoRewrites liftedTargets src st.commandState.infoState.trees.toList with
      | .error e => return .error e
      | .ok dp => pure dp.patches
  let allPatches := results.flatMap BundleResult.allPatches ++ projPatches
  let rewrittenDecls := results.flatMap fun
    | .planned p => p.rewrittenDecls
    | .skipped _ _ _ => []
  let spliced ←
    if allPatches.isEmpty then
      pure src
    else
      match applyCommandPatches src allPatches with
      | .ok sb => pure sb
      | .error e => return .error s!"bundle patch application failed: {e}"
  let cmds ←
    match ← parseCommandsWithSpans baseEnv fileName spliced with
    | .ok (_, cs) => pure cs
    | .error e => return .error s!"post-bundle parse failed: {e}"
  let elabRes ← elaborateCandidate baseEnv fileName spliced
  if !elabRes.isAccepted || !elabRes.warnings.isEmpty then
    return .error s!"post-bundle elaboration/replay failed: {repr elabRes.errors} warnings={repr elabRes.warnings} axioms={repr elabRes.nonStandardAxioms} replay={repr elabRes.replay}"
  return .ok {
    results        := results
    appliedPatches := allPatches
    rewrittenDecls := rewrittenDecls
    beforeBytes    := ByteOffset.ofProof src.size src.valid
    afterBytes     := ByteOffset.ofProof spliced.size spliced.valid
    afterCstNodes  := FiniteCount.saturate (countCommandsCstNodes cmds)
    afterDagNodes  := FiniteCount.saturate (countProofDagNodes elabRes.newConstants)
    afterSource    := spliced
  }

/-- Evaluate a single candidate proof replacement string against the real in-process elaborator,
    `Dedupe.exprDagNodeCount`, heartbeat counter, and `Temper.ShrinkProof.evaluateShrinkGate`. -/
def probeCandidateReplacement (baseEnv : Environment) (fileName : String)
    (baselineSrc : SourceBytes) (span : ByteSpan) (tactic : ShrinkTactic)
    (maxHeartbeatsPerProbe : Nat := 200000) :
    IO (Except String (ShrinkGateVerdict × ProofMetrics × ProofMetrics × SourceBytes)) := do
  let (baseCmds, baseRes) ←
    match ← collectTargetEnv baseEnv fileName baselineSrc with
    | .ok r => pure r
    | .error e => return .error e
  let beforeMetrics := proofMetricsOf (countCommandsCstNodes baseCmds) baseRes
  let patch ←
    match parseSpanPatch span tactic.render.raw with
    | .ok p => pure p
    | .error e => return .error e
  let candSrc ←
    match applyCommandPatches baselineSrc [patch] with
    | .ok sb => pure sb
    | .error e => return .error e
  let candCmds ←
    match ← parseCommandsWithSpans baseEnv fileName candSrc with
    | .ok (_, cs) => pure cs
    | .error e => return .error e
  let candRes ← elaborateCandidate baseEnv fileName candSrc {} maxHeartbeatsPerProbe
  let afterMetrics := proofMetricsOf (countCommandsCstNodes candCmds) candRes
  if !candRes.errors.isEmpty then
    return .error s!"candidate tactic '{tactic.render.raw}' failed to elaborate: {repr candRes.errors}"
  if !allPublicDeclsPreserved baseRes.newConstants candRes.newConstants then
    return .error s!"candidate tactic '{tactic.render.raw}' did not preserve all public declaration types"
  let verdict := evaluateShrinkGate beforeMetrics afterMetrics
  return .ok (verdict, beforeMetrics, afterMetrics, candSrc)

/-- Collect the transitive axiom set of every declaration in `consts` inside `env` using
    `Lean.collectAxioms`. -/
private def collectDeclAxiomsMap (env : Environment)
    (consts : Std.HashMap Lean.Name Lean.ConstantInfo) :
    IO (Std.HashMap Lean.Name (Std.HashSet Lean.Name)) := do
  if consts.isEmpty then
    return {}
  let ctx : Core.Context := { fileName := "<axiom-snapshot>", fileMap := FileMap.ofString "" }
  let mut out : Std.HashMap Lean.Name (Std.HashSet Lean.Name) := {}
  for (nm, ci) in consts.toList do
    match ci with
    | .axiomInfo _ =>
      out := out.insert nm (({} : Std.HashSet Lean.Name).insert nm)
    | _ =>
      let act : CoreM (Array Lean.Name) := Lean.collectAxioms nm
      match ← (act.run' ctx { env := env }).toBaseIO with
      | .ok axs =>
        let s := axs.foldl (init := ({} : Std.HashSet Lean.Name)) fun acc a => acc.insert a
        out := out.insert nm s
      | .error _ => pure ()
  return out

/-- Verify that every declaration in `beforeAxioms` exists in `rEnv` and satisfies
    `afterAxioms(nm) ⊆ beforeAxioms(nm)` (never introducing `Classical.choice` or any other
    axiom absent from the baseline proof). -/
private def checkAxiomsSubset (rEnv : Environment)
    (beforeAxioms : Std.HashMap Lean.Name (Std.HashSet Lean.Name)) :
    IO (List BadAxiomUsage) := do
  if beforeAxioms.isEmpty then
    return []
  let ctx : Core.Context := { fileName := "<axiom-subset>", fileMap := FileMap.ofString "" }
  let mut violations : List BadAxiomUsage := []
  for (nm, baseSet) in beforeAxioms.toList do
    if !rEnv.contains nm then
      violations := { declName := nm, axiomName := `missingDecl } :: violations
    else
      let act : CoreM (Array Lean.Name) := Lean.collectAxioms nm
      match ← (act.run' ctx { env := rEnv }).toBaseIO with
      | .ok axs =>
        for ax in axs do
          if !baseSet.contains ax then
            violations := { declName := nm, axiomName := ax } :: violations
      | .error _ =>
        violations := { declName := nm, axiomName := `axiomCheckFailed } :: violations
  return violations

/-- Verify kernel replay, standard axioms only, and (when `beforeAxioms` is non-empty)
    `afterAxioms ⊆ beforeAxioms` per declaration. -/
private def checkCmdAxiomsAndReplay (baseEnv : Environment)
    (newConsts : Std.HashMap Lean.Name Lean.ConstantInfo)
    (beforeAxioms : Std.HashMap Lean.Name (Std.HashSet Lean.Name) := {}) :
    IO ProofAxiomVerdict := do
  if newConsts.isEmpty then
    return .standardOnly
  match ← (Lean.Kernel.Environment.replay newConsts baseEnv.toKernelEnv).toBaseIO with
  | .error _ =>
    return .nonStandard [{ declName := `kernelReplay, axiomName := `kernelReplayFailed }]
  | .ok kEnv =>
    let rEnv := Environment.ofKernelEnv kEnv
    let bad ← collectBadAxiomsInEnv rEnv newConsts
    if !bad.isEmpty then
      return .nonStandard bad
    let introduced ← checkAxiomsSubset rEnv beforeAxioms
    return if introduced.isEmpty then .standardOnly else .nonStandard introduced

/-- Direct `MetaM` subgoal pre-filter executed against the exact `TacticInfo` `(mctxBefore,
    goalMVarId)` snapshot. Returns `(closed, deltaHb, refinedLemmas?)` where `closed = true` iff
    the candidate tactic closes `goalMVarId` in `MetaM` with zero remaining subgoals, `deltaHb` is
    the exact deterministic raw heartbeats consumed (charged against `cmdHbBudget`), and
    `refinedLemmas?` carries the valid E-match lemmas for `.grindWithLemmasTac`. -/
private def probeGoalInMetaM (fileName : String) (env : Environment)
    (goalCtx : GoalProbeContext) (tac : ShrinkTactic) (origHb hbCap : Nat) :
    IO (Bool × Nat × Option (List NonEmptyText)) := do
  if (goalCtx.mctxBefore.findDecl? goalCtx.goalMVarId).isNone then
    return (false, 0, none)
  let g := goalCtx.goalMVarId
  let hb0 ← IO.getNumHeartbeats
  let rawHbLimit :=
    match tac with
    | .grindTac | .grindWithLemmasTac _ | .aesopTac =>
      Nat.min (hbCap * 1000) (Nat.max 2000000 (origHb * 2))
    | _ =>
      Nat.min (hbCap * 1000) (Nat.max 2000000 (origHb * 4))
  let coreCtx : Core.Context := {
    fileName       := fileName
    fileMap        := FileMap.ofString ""
    options        := goalCtx.opts.set `maxHeartbeats hbCap
    maxRecDepth    := Lean.maxRecDepth.get goalCtx.opts
    initHeartbeats := hb0
    maxHeartbeats  := rawHbLimit
  }
  let coreState : Core.State := { env := env }
  let metaState : Meta.State := { mctx := goalCtx.mctxBefore }
  let refinedRef ← IO.mkRef (none : Option (List NonEmptyText))
  let action : MetaM Bool := do
    match tac with
    | .aesopTac =>
      -- `Aesop` lives in an external optional package; let the authoritative elaborator run only
      -- when `AesopAvailability.aesopImported` gated it in.
      return true
    | .rflTac =>
      try
        g.applyRfl
        return true
      catch _ =>
        return false
    | .decideTac =>
      try
        g.withContext do
          let mut expectedType ← Lean.instantiateMVars (← g.getType)
          if expectedType.hasFVar || expectedType.hasExprMVar then
            return false
          let dec ← Meta.mkDecide expectedType
          let r ← Meta.withAtLeastTransparency .default <| Meta.whnf dec
          return r.isConstOf ``Bool.true
      catch _ =>
        return false
    | .simpOnlyTac ls =>
      try
        let mut st : Meta.SimpTheorems := {}
        for lemmaText in ls do
          let nm := parseDottedName lemmaText.raw
          if env.contains nm then
            try
              st ← st.addConst nm
            catch _ =>
              pure ()
        let congrThms ← Meta.getSimpCongrTheorems
        let ctx ← Meta.Simp.mkContext {} #[st] congrThms
        let (mvarId?, _) ← Meta.simpTarget g ctx #[]
        return mvarId?.isNone
      catch _ =>
        return false
    | .simpTac =>
      try
        let thms ← Meta.getSimpTheorems
        let congrThms ← Meta.getSimpCongrTheorems
        let simprocs ← Meta.Simp.getSimprocs
        let ctx ← Meta.Simp.mkContext {} #[thms] congrThms
        let (mvarId?, _) ← Meta.simpTarget g ctx #[simprocs]
        return mvarId?.isNone
      catch _ =>
        return false
    | .simpAllTac =>
      try
        let thms ← Meta.getSimpTheorems
        let congrThms ← Meta.getSimpCongrTheorems
        let simprocs ← Meta.Simp.getSimprocs
        let ctx ← Meta.Simp.mkContext {} #[thms] congrThms
        let (mvarId?, _) ← Meta.simpAll g ctx #[simprocs]
        return mvarId?.isNone
      catch _ =>
        return false
    | .omegaTac =>
      try
        if ← Meta.withReducibleAndInstances g.assumptionCore then
          return true
        let some g' ← g.falseOrByContra | return true
        g'.withContext do
          let hyps := (← Lean.getLocalHyps).toList
          Lean.Elab.Tactic.Omega.omega hyps g' {}
        return true
      catch _ =>
        return false
    | .grindTac =>
      try
        let params ← Meta.Grind.mkDefaultParams {}
        let res ← Meta.Grind.main g params
        return res.failure?.isNone
      catch _ =>
        return false
    | .grindWithLemmasTac ls =>
      try
        let mut params ← Meta.Grind.mkDefaultParams {}
        let mut validRev : List NonEmptyText := []
        for lemmaText in ls do
          let rawNm := parseDottedName lemmaText.raw
          let nm := if env.contains rawNm then rawNm else Lean.mkPrivateName env rawNm
          if !env.contains nm || (← Meta.Grind.grindExt.isEMatchTheorem nm) then
            continue
          match env.find? nm with
          | some (.thmInfo _) =>
            try
              let thm ← Meta.Grind.mkEMatchTheoremAndSuggest .missing nm params.symPrios false
                (isParam := true)
              params := { params with extra := params.extra.push thm }
              validRev := lemmaText :: validRev
            catch _ => pure ()
          | some (.defnInfo _) =>
            if !(← Meta.isInstance nm) then
              try
                match ← Meta.Grind.mkEMatchEqTheoremsForDef? nm with
                | some thms =>
                  if !thms.isEmpty then
                    params := { params with extra := thms.foldl (·.push ·) params.extra }
                    validRev := lemmaText :: validRev
                | none => pure ()
              catch _ => pure ()
          | _ => pure ()
        if validRev.isEmpty then
          return false
        let res ← Meta.Grind.main g params
        if res.failure?.isNone then
          refinedRef.set (some validRev.reverse)
          return true
        return false
      catch _ =>
        return false
  let res ← (action.toIO coreCtx coreState {} metaState).toBaseIO
  let hb1 ← IO.getNumHeartbeats
  let deltaHb := hb1 - hb0
  let refined? ← refinedRef.get
  match res with
  | .ok (closed, _, _) => return (closed, deltaHb, refined?)
  | .error _ => return (false, deltaHb, none)

/-- Elaborate a single command slice in-process via `Lean.Elab.IO.processCommands` (zero
    `elabCommandTopLevel`, zero `evalTactic`, zero `runParserCategory`, 100% `check`-clean)
    starting from the live scoped `baseCmdState`. -/
private def elabSingleCommandWithState (fileName : String) (cmdSrc : SourceBytes)
    (baseCmdState : Elab.Command.State) (maxHeartbeats : Nat)
    (rejectWarnings : Bool := false) (extractTactics : Bool := true) :
    IO (Bool × FiniteCount × List TacticSnapshot ×
        Std.HashMap (Nat × Nat) GoalProbeContext × Elab.Command.State) := do
  let some srcStr := String.fromUTF8? cmdSrc.raw
    | return (false, FiniteCount.zero, [], {}, baseCmdState)
  let inputCtx := Lean.Parser.mkInputContext srcStr fileName
  let scope := match baseCmdState.scopes with
    | s :: _ => { s with opts := s.opts.set `maxHeartbeats maxHeartbeats }
    | []     => { header := "", opts := ({} : Lean.Options).set `maxHeartbeats maxHeartbeats }
  let cmdStateIn := {
    baseCmdState with
    scopes    := match baseCmdState.scopes with
                 | _ :: rest => scope :: rest
                 | []        => [scope]
    messages  := {}
    infoState := { enabled := true, trees := {} }
  }
  let hb0 ← IO.getNumHeartbeats
  let res ← (Elab.IO.processCommands inputCtx {} cmdStateIn).toBaseIO
  let hb1 ← IO.getNumHeartbeats
  let hbDelta := FiniteCount.saturate (hb1 - hb0)
  match res with
  | .error _ =>
    return (false, hbDelta, [], {}, baseCmdState)
  | .ok st =>
    let cmdStateOut := st.commandState
    let hasErr :=
      cmdStateOut.messages.hasErrors ||
      (rejectWarnings && cmdStateOut.messages.toList.any fun m => m.severity == .warning)
    let (tacticsRaw, probes) :=
      if extractTactics then
        cmdStateOut.infoState.trees.foldl
          (init := (([] : List TacticSnapshot), ({} : Std.HashMap (Nat × Nat) GoalProbeContext)))
          fun acc tree =>
            collectTreeTacticsWithProbes cmdStateOut.env scope.opts cmdSrc.size cmdSrc.valid tree acc
      else
        ([], {})
    return (!hasErr, hbDelta, if extractTactics then sortTacticSnapshots tacticsRaw else [], probes, cmdStateOut)

private def tryProbeCommandLattice (fileName : String)
    (preCmdState : Elab.Command.State)
    (initCmdConsts : Std.HashMap Lean.Name Lean.ConstantInfo)
    (protectedNames : Std.HashSet String)
    (beforeAxioms : Std.HashMap Lean.Name (Std.HashSet Lean.Name))
    (origHb hbUsed hbBudget : Nat)
    (curCmdSrc : SourceBytes) (curMetrics : ProofMetrics)
    (curProbes : Std.HashMap (Nat × Nat) GoalProbeContext)
    (snap : TacticSnapshot) (maxHeartbeatsPerProbe : Nat)
    (rejectedAcc : List RejectedShrink) :
    IO (Option (AcceptedShrink × SourceBytes × Elab.Command.State × List TacticSnapshot ×
                Std.HashMap (Nat × Nat) GoalProbeContext × ProofMetrics) ×
        List RejectedShrink × Nat) := do
  let mut rejected := rejectedAcc
  let mut curHbUsed := hbUsed
  let spanKey := (snap.span.startByte.val, snap.span.endByte.val)
  let goalCtx? := curProbes[spanKey]?
  for tac in ShrinkTactic.planGoalTactics snap curMetrics.cstNodes.val do
    if curHbUsed ≥ hbBudget then
      break
    let hbCap := ShrinkTactic.probeHeartbeatCap tac origHb maxHeartbeatsPerProbe
    let mut effTac := tac
    -- Direct `MetaM` subgoal pre-filter: reject failing probes in microseconds without
    -- re-elaborating the entire theorem command via `Elab.IO.processCommands`, charging the
    -- exact consumed raw heartbeats against `curHbUsed`.
    let metaPreChecked := match tac with | .grindWithLemmasTac _ => true | _ => false
    if metaPreChecked then
      if let some goalCtx := goalCtx? then
        let (metaOk, metaHb, refined?) ←
          probeGoalInMetaM fileName preCmdState.env goalCtx tac origHb hbCap
        curHbUsed := curHbUsed + metaHb
        if !metaOk then
          continue
        if let some ls := refined? then
          effTac := .grindWithLemmasTac ls
    let patch ←
      match parseSpanPatch snap.span effTac.render.raw with
      | .ok p => pure p
      | .error _ => continue
    let candSrc ←
      match applyCommandPatches curCmdSrc [patch] with
      | .ok sb => pure sb
      | .error _ => continue
    if candSrc.raw == curCmdSrc.raw then
      continue
    let some candStx := parseSingleCmdFromSource preCmdState fileName candSrc
      | continue
    -- Check strict CST node shrinkage on this single command BEFORE elaborating!
    let candCstNodes := countSyntaxNodes candStx
    if !(candCstNodes < curMetrics.cstNodes.val) then
      continue
    if !metaPreChecked then
      match goalCtx? with
      | some goalCtx =>
        let (metaOk, metaHb, _) ←
          probeGoalInMetaM fileName preCmdState.env goalCtx tac origHb hbCap
        curHbUsed := curHbUsed + metaHb
        if !metaOk then
          continue
      | none => pure ()
    -- Since `ShrinkGateHolds` unconditionally rejects candidates > `1.10 × origHb`, cap the
    -- command re-elaboration right above `1.20 × origHb` (`maxHeartbeats` is in thousands).
    let cmdElabHbCap := Nat.min hbCap (Nat.max 500 ((origHb * 12) / 10000 + 200))
    let (ok, hbDelta, candTactics, candProbes, candState) ←
      elabSingleCommandWithState fileName candSrc preCmdState cmdElabHbCap true
    curHbUsed := curHbUsed + hbDelta.val
    if !ok then
      continue
    let candConsts := collectMap2Delta preCmdState.env.constants.map₂ candState.env.constants.map₂
    if !allPublicAndProtectedPreserved protectedNames initCmdConsts candConsts then
      continue
    if candIntroducesForbiddenEscapeHatch initCmdConsts candConsts then
      continue
    let axVerdict ← checkCmdAxiomsAndReplay preCmdState.env candConsts beforeAxioms
    -- Prevent `1.10^k` compounding of compile time across many shrinks inside one command.
    if hbDelta.val * 100 > origHb * 110 then
      continue
    let afterMetrics : ProofMetrics := {
      cstNodes   := FiniteCount.saturate candCstNodes
      dagNodes   := FiniteCount.saturate (countProofDagNodes candConsts)
      heartbeats := hbDelta
      axioms     := axVerdict
    }
    match evaluateShrinkGate curMetrics afterMetrics with
    | .accepted =>
      if hGate : ShrinkGateHolds curMetrics afterMetrics then
        let replBytes :=
          match SourceBytes.parse effTac.render.raw.toUTF8 with
          | .ok sb => sb
          | .error _ => SourceBytes.empty
        let accItem : AcceptedShrink := {
          span        := snap.span
          tactic      := effTac
          replacement := replBytes
          before      := curMetrics
          after       := afterMetrics
          gateHolds   := hGate
        }
        return (some (accItem, candSrc, candState, candTactics, candProbes, afterMetrics), rejected, curHbUsed)
    | .rejected rs =>
      rejected := {
        span    := snap.span
        tactic  := effTac
        before  := curMetrics
        after   := afterMetrics
        reasons := rs
      } :: rejected
  return (none, rejected, curHbUsed)

/-- Well-founded single-command bottom-up proof shrinking terminating on
    `(curMetrics.cstNodes.val, remaining.length)` — never re-elaborates the rest of the file,
    uses a deterministic cumulative heartbeat budget (zero wall-clock nondeterminism), and
    shifts `triedSpans` on accepted shrinks to prevent O(N^2) re-probing. -/
private def shrinkCommandFixpoint (fileName : String)
    (preCmdState : Elab.Command.State)
    (initCmdConsts : Std.HashMap Lean.Name Lean.ConstantInfo)
    (protectedNames : Std.HashSet String)
    (beforeAxioms : Std.HashMap Lean.Name (Std.HashSet Lean.Name))
    (origHb hbUsed hbBudget : Nat)
    (maxHeartbeatsPerProbe : Nat)
    (minSpanLines : Nat)
    (declRewrittenOrBloated : Bool)
    (curCmdSrc : SourceBytes) (curPostState : Elab.Command.State)
    (curProbes : Std.HashMap (Nat × Nat) GoalProbeContext)
    (curMetrics : ProofMetrics) (remaining : List TacticSnapshot)
    (triedSpans : Std.HashSet (Nat × Nat))
    (accepted : List AcceptedShrink) (rejected : List RejectedShrink) :
    IO (SourceBytes × Elab.Command.State × ProofMetrics × List AcceptedShrink × List RejectedShrink) := do
  match remaining with
  | [] => return (curCmdSrc, curPostState, curMetrics, accepted, rejected)
  | snap :: rest =>
    -- Deterministic cumulative heartbeat budget so huge multi-branch proofs get branch shrinking
    -- without wall-clock nondeterminism.
    if hbUsed ≥ hbBudget then
      return (curCmdSrc, curPostState, curMetrics, accepted, rejected)
    let spanKey := (snap.span.startByte.val, snap.span.endByte.val)
    if triedSpans.contains spanKey then
      shrinkCommandFixpoint fileName preCmdState initCmdConsts protectedNames beforeAxioms origHb hbUsed hbBudget maxHeartbeatsPerProbe minSpanLines
        declRewrittenOrBloated curCmdSrc curPostState curProbes curMetrics rest triedSpans accepted rejected
    else
      let (hit?, rejected', hbUsed') ← tryProbeCommandLattice fileName preCmdState initCmdConsts
        protectedNames beforeAxioms origHb hbUsed hbBudget curCmdSrc curMetrics curProbes snap maxHeartbeatsPerProbe rejected
      match hit? with
      | some (accItem, candSrc, candState, candTactics, candProbes, afterMetrics) =>
        if _hShrink : afterMetrics.cstNodes.val < curMetrics.cstNodes.val then
          let oldStart := snap.span.startByte.val
          let oldEnd := snap.span.endByte.val
          let newEnd := oldStart + accItem.replacement.size
          let shiftedTried := triedSpans.fold (init := ({} : Std.HashSet (Nat × Nat))) fun s (a, b) =>
            if b ≤ oldStart then s.insert (a, b)
            else if oldEnd ≤ a then
              if newEnd ≤ oldEnd then
                let d := oldEnd - newEnd
                s.insert (a - d, b - d)
              else
                let d := newEnd - oldEnd
                s.insert (a + d, b + d)
            else s
          let shiftedTried := shiftedTried.insert (oldStart, newEnd)
          let fresh := (filterMultiLineGoalSpans candSrc minSpanLines
              (selectWitnessedGoalSpans candTactics declRewrittenOrBloated)).filter fun s =>
            !shiftedTried.contains (s.span.startByte.val, s.span.endByte.val)
          shrinkCommandFixpoint fileName preCmdState initCmdConsts protectedNames beforeAxioms origHb hbUsed' hbBudget maxHeartbeatsPerProbe minSpanLines
            declRewrittenOrBloated candSrc candState candProbes afterMetrics fresh shiftedTried (accItem :: accepted) rejected'
        else
          shrinkCommandFixpoint fileName preCmdState initCmdConsts protectedNames beforeAxioms origHb hbUsed' hbBudget maxHeartbeatsPerProbe minSpanLines
            declRewrittenOrBloated curCmdSrc curPostState curProbes curMetrics rest (triedSpans.insert spanKey) accepted rejected'
      | none =>
        shrinkCommandFixpoint fileName preCmdState initCmdConsts protectedNames beforeAxioms origHb hbUsed' hbBudget maxHeartbeatsPerProbe minSpanLines
          declRewrittenOrBloated curCmdSrc curPostState curProbes curMetrics rest (triedSpans.insert spanKey) accepted rejected'
termination_by (curMetrics.cstNodes.val, remaining.length)
decreasing_by
  all_goals simp_wf
  · exact Prod.Lex.right _ (Nat.lt_succ_self rest.length)
  · exact Prod.Lex.left _ _ _hShrink
  · exact Prod.Lex.right _ (Nat.lt_succ_self rest.length)
  · exact Prod.Lex.right _ (Nat.lt_succ_self rest.length)

/-- Immutable snapshot of a shrink-eligible command captured in Phase A for concurrent
    read-only probing in Phase B. -/
private structure DirtyCmdSnapshot where
  cmdIdx                 : Nat
  lineStart              : Nat
  rawEnd                 : Nat
  cmdSrc                 : SourceBytes
  preCmdState            : Elab.Command.State
  postCmdState           : Elab.Command.State
  origConsts             : Std.HashMap Lean.Name Lean.ConstantInfo
  beforeAxioms           : Std.HashMap Lean.Name (Std.HashSet Lean.Name)
  origCst                : Nat
  origDag                : Nat
  origHb                 : FiniteCount
  declIdent?             : Option Lean.Name
  declRewrittenOrBloated : Bool
  relQueue               : List TacticSnapshot
  cmdProbes              : Std.HashMap (Nat × Nat) GoalProbeContext

/-- Immutable snapshot of a non-dirty command carrying baseline `InfoTree` redundancy or
    unused-linter diagnostics for isolated single-command cleanup. -/
private structure HaveLetCmdSnapshot where
  cmdIdx       : Nat
  lineStart    : Nat
  rawEnd       : Nat
  cmdSrc       : SourceBytes
  preCmdState  : Elab.Command.State
  origConsts   : Std.HashMap Lean.Name Lean.ConstantInfo
  beforeAxioms : Std.HashMap Lean.Name (Std.HashSet Lean.Name)
  origCst      : Nat
  origHb       : Nat
  declIdent?   : Option Lean.Name
  initMsgs     : Lean.MessageLog := {}
  initTrees    : List Elab.InfoTree := []

/-- Deterministic per-command result produced by Phase B workers, merged in strict ascending
    `cmdIdx` order. -/
private structure CmdProbeOutcome where
  cmdIdx        : Nat
  patch?        : Option RawSpanPatch
  declIdent?    : Option Lean.Name
  accepted      : List AcceptedShrink
  rejected      : List RejectedShrink
  origCst       : Nat
  finalCst      : Nat
  origDag       : Nat
  finalDag      : Nat
  origHb        : Nat
  finalHb       : Nat
  haveLetSaved  : Nat
  origConsts    : Std.HashMap Lean.Name Lean.ConstantInfo := {}
  finalConsts?  : Option (Std.HashMap Lean.Name Lean.ConstantInfo) := none

/-- Extract candidate `SpanEdit`s overlapping `linter.unusedSimpArgs` or
    `linter.unusedVariables` warnings present in `msgs`. -/
private def extractDiagnosticWarnedEdits (preCmdState : Elab.Command.State) (fileName : String)
    (cmdSrc : SourceBytes) (msgs : Lean.MessageLog) :
    IO (List AspergillusV2.Contraction.SpanEdit) := do
  let warnMsgs := msgs.toList.filter isUnusedLinterMessage
  if warnMsgs.isEmpty then return []
  let some stx := parseSingleCmdFromSource preCmdState fileName cmdSrc | return []
  let edits := harvestHaveLetEditsInCmd cmdSrc stx
  let some srcStr := String.fromUTF8? cmdSrc.raw | return []
  let fileMap := FileMap.ofString srcStr
  let warnSpans := warnMsgs.map fun msg =>
    let ws := (fileMap.ofPosition msg.pos).byteIdx
    (ws, match msg.endPos with | some ep => (fileMap.ofPosition ep).byteIdx | none => ws)
  return edits.filter fun e =>
    let es := e.anchor.span.startByte.val
    let ee := e.anchor.span.endByte.val
    warnSpans.any fun (ws, we) =>
      if ws < we then es < we && ws < ee else es ≤ ws && ws < ee

/-- Confirm definitional equivalence of before/after goal types and local contexts in `MetaM`
    using the pure `goalPairObligations?` expression pairs. -/
private def verifyDefEqNoopInMetaM (fileName : String) (env : Environment)
    (ti : Elab.TacticInfo) : IO Bool := do
  let coreCtx : Core.Context := {
    fileName, fileMap := FileMap.ofString "",
    initHeartbeats := ← IO.getNumHeartbeats, maxHeartbeats := 500000
  }
  let action : MetaM Bool :=
    (ti.goalsBefore.zip ti.goalsAfter).allM fun (gb, ga) =>
      match goalPairObligations? ti.mctxBefore ti.mctxAfter gb ga with
      | none => pure false
      | some obs => ga.withContext (obs.allM fun (a, b) => Meta.isDefEq a b)
  return match ← (action.toIO coreCtx { env } {} { mctx := ti.mctxAfter }).toBaseIO with
    | .ok (ok, _, _) => ok
    | .error _ => false

/-- Atomic `InfoTree`-driven batch deletion of state-invariant no-op tactic steps, dead local
    `have`/`let` bindings (absent `FVarId` in elaborated proof term), and baseline
    unused-linter diagnostics. Verifies zero warnings, strict CST shrink, preserved public/
    protected declarations, and standard/subset axioms, iterating cleanly on strict CST
    shrinkage (`termination_by curCst`) so chained dead bindings reach fixpoint in one run. -/
private def probeSingleCmdHaveLet (fileName : String)
    (preCmdState : Elab.Command.State)
    (origConsts : Std.HashMap Lean.Name Lean.ConstantInfo)
    (protectedNames : Std.HashSet String)
    (beforeAxioms : Std.HashMap Lean.Name (Std.HashSet Lean.Name))
    (origHb maxHeartbeatsPerProbe : Nat) (curSrc : SourceBytes) (curCst : Nat)
    (curMsgs : Lean.MessageLog := {}) (curTrees : List Elab.InfoTree := [])
    (lastConsts? : Option (Std.HashMap Lean.Name Lean.ConstantInfo) := none) :
    IO (SourceBytes × Nat × Option (Std.HashMap Lean.Name Lean.ConstantInfo)) := do
  let infoEdits ← (collectInfoTreeRedundantSteps curSrc curTrees).filterMapM fun
    | .stateInvariantNoop edit | .deadLocalBinding edit => pure (some edit)
    | .defEqCheckNoop edit ti => do
      pure (if ← verifyDefEqNoopInMetaM fileName preCmdState.env ti then some edit else none)
  let diagEdits ← extractDiagnosticWarnedEdits preCmdState fileName curSrc curMsgs
  let batchEdits :=
    selectDisjointEdits
      (AspergillusV2.Contraction.sortCandidatesDescending (infoEdits ++ diagEdits))
  if batchEdits.isEmpty then return (curSrc, curCst, lastConsts?)
  let some batchSrc := applyBatchDeleteEditsUnchecked curSrc batchEdits
    | return (curSrc, curCst, lastConsts?)
  let some batchStx := parseSingleCmdFromSource preCmdState fileName batchSrc
    | return (curSrc, curCst, lastConsts?)
  let batchCst := countSyntaxNodes batchStx
  if _hShrink : batchCst < curCst then
    let hbCap := Nat.min maxHeartbeatsPerProbe (Nat.max 5000 ((origHb * 120) / 100 + 1000))
    let (ok, _, _, _, candState) ←
      elabSingleCommandWithState fileName batchSrc preCmdState hbCap true false
    if !ok then return (curSrc, curCst, lastConsts?)
    let candConsts := collectMap2Delta preCmdState.env.constants.map₂ candState.env.constants.map₂
    if !(allPublicAndProtectedPreserved protectedNames origConsts candConsts &&
         !candIntroducesForbiddenEscapeHatch origConsts candConsts) then
      return (curSrc, curCst, lastConsts?)
    if (← checkCmdAxiomsAndReplay preCmdState.env candConsts beforeAxioms) == .standardOnly then
      probeSingleCmdHaveLet fileName preCmdState origConsts protectedNames beforeAxioms
        origHb maxHeartbeatsPerProbe batchSrc batchCst candState.messages
        candState.infoState.trees.toList (some candConsts)
    else return (curSrc, curCst, lastConsts?)
  else return (curSrc, curCst, lastConsts?)
termination_by curCst
decreasing_by exact _hShrink

/-- Phase A: single sequential baseline walk over commands `0..N-1`, producing the rolling
    `endState`, global baseline metrics, immutable `DirtyCmdSnapshot`s for parallel proof
    shrinking, and `HaveLetCmdSnapshot`s for isolated single-command targeted contraction.
    Terminates strictly on `src.raw.size - parserState.pos.byteIdx` (zero fuel, zero `partial`). -/
private def collectBaselineCommands (fileName : String) (inputCtx : Lean.Parser.InputContext)
    (src : SourceBytes) (maxHeartbeatsPerProbe : Nat)
    (minSpanLines : Nat)
    (runPostContraction : Bool)
    (protectedNames : Std.HashSet String)
    (protectedDefNames : Std.HashSet String)
    (rewrittenOrBloatedNames : Std.HashSet String)
    (cmdIdx : Nat)
    (parserState : Lean.Parser.ModuleParserState) (cmdState : Elab.Command.State)
    (dirtyRev : List DirtyCmdSnapshot) (haveLetRev : List HaveLetCmdSnapshot)
    (goalInfosRev : List AspergillusV2.Temper.CstContract.TacticGoalProofInfo)
    (collectGoalInfos : Bool)
    (totalCst totalDag totalHb maxCmdHb : Nat) :
    IO (Elab.Command.State × List DirtyCmdSnapshot × List HaveLetCmdSnapshot ×
        List AspergillusV2.Temper.CstContract.TacticGoalProofInfo ×
        Nat × Nat × Nat × Nat) := do
  let totalBytes := src.raw.size
  if _hlt : parserState.pos.byteIdx < totalBytes then
    let scope := match cmdState.scopes with
      | s :: _ => s
      | []     => { header := "" }
    let pmctx : Lean.Parser.ParserModuleContext := {
      env           := cmdState.env
      options       := scope.opts
      currNamespace := scope.currNamespace
      openDecls     := scope.openDecls
    }
    let (cmd, parserState', _) := Lean.Parser.parseCommand inputCtx pmctx parserState {}
    if cmd.getKind == ``Lean.Parser.Command.eoi then
      return (cmdState, dirtyRev.reverse, haveLetRev.reverse, goalInfosRev.reverse,
        totalCst, totalDag, totalHb, maxCmdHb)
    else
      let origCst := countSyntaxNodes cmd
      let isDecl := cmd.getKind == ``Lean.Parser.Command.declaration
      let cmdBounds? : Option (Nat × Nat × SourceBytes) :=
        match cmd.getPos?, cmd.getTailPos? with
        | some p, some q =>
          let rawEnd := q.byteIdx
          let lineStart := walkBackIndent src.raw p.byteIdx
          if lineStart ≤ rawEnd && rawEnd ≤ src.raw.size then
            match SourceBytes.parse (src.raw.extract lineStart rawEnd) with
            | .ok sb   => some (lineStart, rawEnd, sb)
            | .error _ => none
          else none
        | _, _ => none
      let (ok, origHb, cmdTactics, cmdProbes, nextCmdState) ←
        match cmdBounds? with
        | some (_, _, cmdSrc) =>
          elabSingleCommandWithState fileName cmdSrc cmdState maxHeartbeatsPerProbe false isDecl
        | none =>
          let p0 := parserState.pos.byteIdx
          let p1 := Nat.min parserState'.pos.byteIdx src.raw.size
          match SourceBytes.parse (src.raw.extract p0 p1) with
          | .ok cs   => elabSingleCommandWithState fileName cs cmdState maxHeartbeatsPerProbe false false
          | .error _ => pure (false, FiniteCount.zero, [], {}, cmdState)
      let nextGoalInfos :=
        if collectGoalInfos && ok && isDecl then
          match cmdBounds? with
          | some (lineStart, _, _) =>
            let cmdInfos := AspergillusV2.Temper.CstContract.collectShiftedTacticGoalProofInfos
              lineStart nextCmdState.infoState.trees.toList
            cmdInfos ++ goalInfosRev
          | none => goalInfosRev
        else goalInfosRev
      let (nextDirty, nextHaveLet, bDag) ←
        if !ok || !isDecl then
          pure (dirtyRev, haveLetRev, 0)
        else
          match cmdBounds? with
          | none => pure (dirtyRev, haveLetRev, 0)
          | some (lineStart, rawEnd, cmdSrc) =>
            let origConsts := collectMap2Delta cmdState.env.constants.map₂ nextCmdState.env.constants.map₂
            let declIdent? := findCommandDeclIdent? cmd
            let touchesProtectedDef := cmdTouchesProtectedDef protectedDefNames origConsts
            let touchesProtectedThm :=
              !protectedNames.isEmpty &&
              origConsts.toList.any fun (nm, _) =>
                protectedNames.contains (AspergillusV2.KernelEnv.userName nm).toString ||
                protectedNames.contains nm.toString
            let declRewrittenOrBloated :=
              !rewrittenOrBloatedNames.isEmpty &&
              (origConsts.toList.any (fun (nm, _) =>
                rewrittenOrBloatedNames.contains (AspergillusV2.KernelEnv.userName nm).toString ||
                rewrittenOrBloatedNames.contains nm.toString) ||
               match declIdent? with
               | some nm => rewrittenOrBloatedNames.contains nm.toString
               | none => false)
            let relQueue :=
              filterMultiLineGoalSpans cmdSrc minSpanLines
                (selectWitnessedGoalSpans cmdTactics declRewrittenOrBloated)
            let canShrink :=
              !relQueue.isEmpty && !touchesProtectedDef && lineStart ≤ rawEnd && rawEnd ≤ src.raw.size
            if canShrink then
              let origDag := countProofDagNodes origConsts
              let beforeAxioms ←
                if touchesProtectedThm then
                  collectDeclAxiomsMap nextCmdState.env origConsts
                else pure {}
              let snap : DirtyCmdSnapshot := {
                cmdIdx                 := cmdIdx
                lineStart              := lineStart
                rawEnd                 := rawEnd
                cmdSrc                 := cmdSrc
                preCmdState            := cmdState
                postCmdState           := nextCmdState
                origConsts             := origConsts
                beforeAxioms           := beforeAxioms
                origCst                := origCst
                origDag                := origDag
                origHb                 := origHb
                declIdent?             := declIdent?
                declRewrittenOrBloated := declRewrittenOrBloated
                relQueue               := relQueue
                cmdProbes              := cmdProbes
              }
              pure (snap :: dirtyRev, haveLetRev, origDag)
            else if runPostContraction && !touchesProtectedDef &&
                    lineStart ≤ rawEnd && rawEnd ≤ src.raw.size then
              let infoTrees := nextCmdState.infoState.trees.toList
              if !(collectInfoTreeRedundantSteps cmdSrc infoTrees).isEmpty ||
                 nextCmdState.messages.toList.any isUnusedLinterMessage then
                let beforeAxioms ←
                  if touchesProtectedThm then
                    collectDeclAxiomsMap nextCmdState.env origConsts
                  else pure {}
                let hSnap : HaveLetCmdSnapshot := {
                  cmdIdx       := cmdIdx
                  lineStart    := lineStart
                  rawEnd       := rawEnd
                  cmdSrc       := cmdSrc
                  preCmdState  := cmdState
                  origConsts   := origConsts
                  beforeAxioms := beforeAxioms
                  origCst      := origCst
                  origHb       := origHb.val
                  declIdent?   := declIdent?
                  initMsgs     := nextCmdState.messages
                  initTrees    := infoTrees
                }
                pure (dirtyRev, hSnap :: haveLetRev, 0)
              else
                pure (dirtyRev, haveLetRev, 0)
            else
              pure (dirtyRev, haveLetRev, 0)
      if _hprog : parserState.pos.byteIdx < parserState'.pos.byteIdx then
        collectBaselineCommands fileName inputCtx src maxHeartbeatsPerProbe minSpanLines runPostContraction
          protectedNames protectedDefNames rewrittenOrBloatedNames (cmdIdx + 1) parserState' nextCmdState
          nextDirty nextHaveLet nextGoalInfos collectGoalInfos (totalCst + origCst) (totalDag + bDag)
          (totalHb + origHb.val) (Nat.max maxCmdHb origHb.val)
      else
        return (nextCmdState, nextDirty.reverse, nextHaveLet.reverse, nextGoalInfos.reverse,
          totalCst + origCst, totalDag + bDag, totalHb + origHb.val, Nat.max maxCmdHb origHb.val)
  else
    return (cmdState, dirtyRev.reverse, haveLetRev.reverse, goalInfosRev.reverse,
      totalCst, totalDag, totalHb, maxCmdHb)
termination_by src.raw.size - parserState.pos.byteIdx
decreasing_by omega

/-- Run one `DirtyCmdSnapshot` probe inside a Phase B worker thread, consulting and recording
    content-addressed declaration-level fixpoint stamps when `declCacheCtx?` is supplied. -/
private def runDirtyCmdProbe (fileName : String) (totalBytes : Nat) (fileValid : totalBytes ≤ maxFileBytes)
    (maxHeartbeatsPerProbe : Nat) (minSpanLines : Nat) (runPostContraction : Bool)
    (protectedNames : Std.HashSet String)
    (declCacheCtx? : Option (System.FilePath × ContentDigest)) (snap : DirtyCmdSnapshot) :
    IO CmdProbeOutcome := do
  let declKeyInfo? : Option (System.FilePath × ContentDigest × NonEmptyText × AspergillusV2.Temper.CacheKey.DeclCacheRole) :=
    declCacheCtx?.map fun (cacheDir, moduleEnvDigest) =>
      let declNameStr :=
        match snap.declIdent? with
        | some nm => nm.toString
        | none    => s!"cmd@{snap.lineStart}"
      let declRole : AspergillusV2.Temper.CacheKey.DeclCacheRole :=
        if snap.declRewrittenOrBloated then .rewrittenOrBloated else .regular
      (cacheDir, moduleEnvDigest, NonEmptyText.ofOr "<decl>" declNameStr, declRole)
  let mkDeclKey (cacheDir : System.FilePath) (moduleEnvDigest : ContentDigest)
      (declNameNe : NonEmptyText) (declRole : AspergillusV2.Temper.CacheKey.DeclCacheRole)
      (cmdBytes : ByteArray) : System.FilePath × ContentDigest :=
    (cacheDir, AspergillusV2.Temper.CacheKey.computeDeclCacheKey {
      moduleEnvDigest  := moduleEnvDigest
      declName         := declNameNe
      declSourceDigest := AspergillusV2.Temper.CacheKey.sha256 cmdBytes
      declRole         := declRole
    })
  match declKeyInfo? with
  | some (cacheDir, envDig, declNameNe, declRole) =>
    let (_, declKey) := mkDeclKey cacheDir envDig declNameNe declRole snap.cmdSrc.raw
    if ← AspergillusV2Shell.TemperCacheOps.isDeclFixpointCached cacheDir declKey then
      return {
        cmdIdx       := snap.cmdIdx
        patch?       := none
        declIdent?   := snap.declIdent?
        accepted     := []
        rejected     := []
        origCst      := snap.origCst
        finalCst     := snap.origCst
        origDag      := snap.origDag
        finalDag     := snap.origDag
        origHb       := snap.origHb.val
        finalHb      := snap.origHb.val
        haveLetSaved := 0
      }
  | none => pure ()
  let origMetrics : ProofMetrics := {
    cstNodes   := FiniteCount.saturate snap.origCst
    dagNodes   := FiniteCount.saturate snap.origDag
    heartbeats := snap.origHb
    axioms     := .standardOnly
  }
  let cmdHbBudget := computeCmdHbBudget snap.origHb.val
  let (shrunkSrc, shrunkPostState, finalMetrics, accRev, rejRev) ←
    shrinkCommandFixpoint fileName snap.preCmdState snap.origConsts protectedNames snap.beforeAxioms
      snap.origHb.val 0 cmdHbBudget maxHeartbeatsPerProbe minSpanLines snap.declRewrittenOrBloated snap.cmdSrc
      snap.postCmdState snap.cmdProbes origMetrics snap.relQueue {} [] []
  let shrunkCst :=
    if shrunkSrc.raw != snap.cmdSrc.raw then finalMetrics.cstNodes.val else snap.origCst
  let (finalCmdSrc, finalCst, haveLetConsts?) ←
    if runPostContraction then
      probeSingleCmdHaveLet fileName snap.preCmdState snap.origConsts protectedNames
        snap.beforeAxioms snap.origHb.val maxHeartbeatsPerProbe shrunkSrc shrunkCst
        shrunkPostState.messages shrunkPostState.infoState.trees.toList
    else
      pure (shrunkSrc, shrunkCst, none)
  match declKeyInfo? with
  | some (cacheDir, envDig, declNameNe, declRole) =>
    let (_, stampKey) := mkDeclKey cacheDir envDig declNameNe declRole finalCmdSrc.raw
    AspergillusV2Shell.TemperCacheOps.recordDeclFixpointClean cacheDir stampKey
  | none => pure ()
  let haveLetSaved :=
    if finalCmdSrc.size < shrunkSrc.size then shrunkSrc.size - finalCmdSrc.size else 0
  let changed := finalCmdSrc.raw != snap.cmdSrc.raw
  let patch? :=
    if changed then mkCmdReplacePatch? totalBytes snap.lineStart snap.rawEnd fileValid finalCmdSrc
    else none
  let finalConsts? : Option (Std.HashMap Lean.Name Lean.ConstantInfo) :=
    match haveLetConsts? with
    | some cs => some cs
    | none =>
      if shrunkSrc.raw != snap.cmdSrc.raw then
        some (collectMap2Delta snap.preCmdState.env.constants.map₂ shrunkPostState.env.constants.map₂)
      else
        none
  return {
    cmdIdx       := snap.cmdIdx
    patch?       := patch?
    declIdent?   := snap.declIdent?
    accepted     := accRev.reverse
    rejected     := rejRev.reverse
    origCst      := snap.origCst
    finalCst     := finalCst
    origDag      := snap.origDag
    finalDag     := if shrunkSrc.raw != snap.cmdSrc.raw then finalMetrics.dagNodes.val else snap.origDag
    origHb       := snap.origHb.val
    finalHb      := if shrunkSrc.raw != snap.cmdSrc.raw then finalMetrics.heartbeats.val else snap.origHb.val
    haveLetSaved := haveLetSaved
    origConsts   := snap.origConsts
    finalConsts? := finalConsts?
  }

/-- Bounded `IO.asTask` worker pool mapping `f` over `items`, returning results in the exact
    input array index order regardless of task completion order. -/
private def mapBoundedParallel {α β : Type} (maxThreads : Nat) (items : Array α)
    (fallback : β) (f : α → IO β) : IO (Array β) := do
  if items.isEmpty then
    return #[]
  let nThreads := Nat.min (Nat.max 1 maxThreads) items.size
  if nThreads ≤ 1 then
    items.mapM f
  else
    let nextIdx ← Std.Mutex.new (0 : Nat)
    let outRef ← Std.Mutex.new (Array.replicate items.size fallback)
    let workerLoop : IO Unit := do
      let rec loop : Nat → IO Unit
        | 0 => pure ()
        | rem + 1 => do
          let idx ← nextIdx.atomically do
            let i ← get
            set (i + 1)
            pure i
          if h : idx < items.size then
            let res ← f items[idx]
            outRef.atomically do
              let arr ← get
              set (arr.setIfInBounds idx res)
            loop rem
          else
            pure ()
      loop items.size
    let mut tasks : Array (Task (Except IO.Error Unit)) := #[]
    for _ in List.range nThreads do
      let task ← IO.asTask (prio := .dedicated) workerLoop
      tasks := tasks.push task
    for task in tasks do
      let _ ← IO.wait task
    outRef.atomically get

/-- Run the two-phase deterministic `GoalProofClass`-driven proof shrinking pass
    (Phase A sequential baseline + Phase B bounded `IO.asTask` parallel command probing)
    followed by zero-redundant-oracle dead-private batch contraction and isolated single-command
    orphaned `have`/`let` cleanup. Returns `(report, validPostEnv?)` where `validPostEnv?` is
    `some env` iff `env` is guaranteed to match `report.afterSource` byte-for-byte. -/
def runShrinkProofPassWithGoalInfos (baseEnv : Environment) (fileName : String) (src : SourceBytes)
    (maxHeartbeatsPerProbe : Nat := 200000)
    (runPostContraction : Bool := true)
    (protectedNames : Std.HashSet String := {})
    (rewrittenOrBloatedNames : Std.HashSet String := {})
    (verifyDeadPrivatesWithElab : Bool := true)
    (maxIntraFileThreads : Nat := maxIntraFileProbeThreads)
    (declCacheCtx? : Option (System.FilePath × ContentDigest) := none)
    (protectedDefNames : Std.HashSet String := {})
    (minSpanLines : Nat := 4)
    (collectGoalInfos : Bool := true) :
    IO (Except String (ShrinkPassReport × Option Environment ×
        Std.HashMap Lean.Name Lean.ConstantInfo ×
        List AspergillusV2.Temper.CstContract.TacticGoalProofInfo)) := do
  let some srcStr := String.fromUTF8? src.raw
    | return .error s!"file '{fileName}' is not valid UTF-8"
  let inputCtx := Lean.Parser.mkInputContext srcStr fileName
  let (_, initParserSt, hdrMsgs) ←
    match ← (Lean.Parser.parseHeader inputCtx).toBaseIO with
    | .ok r => pure r
    | .error e => return .error s!"Lean.Parser.parseHeader failed on '{fileName}': {e}"
  if hdrMsgs.hasErrors then
    return .error s!"header parse error in '{fileName}'"
  let initCmdState := Elab.Command.mkState baseEnv {} ({} : Lean.Options)
  let (endState, dirtyCmds, haveLetOnlyCmds, baselineGoalInfos, bCst, bDag, bHb, maxCmdHb) ←
    collectBaselineCommands fileName inputCtx src maxHeartbeatsPerProbe minSpanLines runPostContraction
      protectedNames protectedDefNames rewrittenOrBloatedNames 0 initParserSt initCmdState [] [] [] collectGoalInfos 0 0 0 0
  -- Phase B: probe dirty commands concurrently across bounded `IO.asTask` pool.
  let emptyOutcome : CmdProbeOutcome := {
    cmdIdx := 0, patch? := none, declIdent? := none, accepted := [], rejected := [],
    origCst := 0, finalCst := 0, origDag := 0, finalDag := 0, origHb := 0, finalHb := 0,
    haveLetSaved := 0
  }
  let dirtyOutcomesArr ←
    mapBoundedParallel maxIntraFileThreads dirtyCmds.toArray emptyOutcome
      (runDirtyCmdProbe fileName src.size src.valid maxHeartbeatsPerProbe minSpanLines runPostContraction
        protectedNames declCacheCtx?)
  let haveLetOutcomesArr ←
    if runPostContraction then
      mapBoundedParallel maxIntraFileThreads haveLetOnlyCmds.toArray
        (none : Option (Nat × RawSpanPatch × Nat × Nat ×
          Std.HashMap Lean.Name Lean.ConstantInfo ×
          Option (Std.HashMap Lean.Name Lean.ConstantInfo)))
        fun hSnap => do
          let (postSrc, postCst, postConsts?) ←
            probeSingleCmdHaveLet fileName hSnap.preCmdState hSnap.origConsts protectedNames
              hSnap.beforeAxioms hSnap.origHb maxHeartbeatsPerProbe hSnap.cmdSrc hSnap.origCst
              hSnap.initMsgs hSnap.initTrees
          if postSrc.raw != hSnap.cmdSrc.raw then
            let saved := hSnap.cmdSrc.size - postSrc.size
            let cstSaved := hSnap.origCst - postCst
            match mkCmdReplacePatch? src.size hSnap.lineStart hSnap.rawEnd src.valid postSrc with
            | some p =>
              pure (some (hSnap.cmdIdx, p, saved, cstSaved, hSnap.origConsts, postConsts?))
            | none   => pure none
          else
            pure none
    else
      pure #[]
  -- Assemble accepted patches, metrics, and shrink lists in strict ascending `cmdIdx` order.
  let mut indexedPatches : List (Nat × RawSpanPatch) := []
  let mut constDeltas : List (Std.HashMap Lean.Name Lean.ConstantInfo × Std.HashMap Lean.Name Lean.ConstantInfo) := []
  let mut accepted : List AcceptedShrink := []
  let mut rejected : List RejectedShrink := []
  let mut aCst := bCst
  let mut aDag := bDag
  let mut aHb := bHb
  let mut maxAfterCmdHb := maxCmdHb
  let mut haveLetSaved : Nat := 0
  let sortedDirty := dirtyOutcomesArr.toList.mergeSort (fun a b => a.cmdIdx ≤ b.cmdIdx)
  for o in sortedDirty do
    accepted := accepted ++ o.accepted
    rejected := rejected ++ o.rejected
    aCst := aCst - o.origCst + o.finalCst
    aDag := aDag - o.origDag + o.finalDag
    aHb := aHb - o.origHb + o.finalHb
    maxAfterCmdHb := Nat.max maxAfterCmdHb o.finalHb
    haveLetSaved := haveLetSaved + o.haveLetSaved
    match o.patch? with
    | some p => indexedPatches := (o.cmdIdx, p) :: indexedPatches
    | none   => pure ()
    match o.finalConsts? with
    | some fc => constDeltas := (o.origConsts, fc) :: constDeltas
    | none    => pure ()
  for entry? in haveLetOutcomesArr do
    match entry? with
    | some (idx, p, saved, cstSaved, origCs, finalCs?) =>
      haveLetSaved := haveLetSaved + saved
      aCst := aCst - cstSaved
      indexedPatches := (idx, p) :: indexedPatches
      match finalCs? with
      | some fc => constDeltas := (origCs, fc) :: constDeltas
      | none    => pure ()
    | none => pure ()
  let orderedPatches := (indexedPatches.mergeSort (fun a b => a.1 ≤ b.1)).map (·.2)
  let curSrc ←
    if orderedPatches.isEmpty then
      pure src
    else
      match applyCommandPatches src orderedPatches with
      | .ok sb => pure sb
      | .error e => return .error s!"shrink patch application failed: {e}"
  let initMetrics : ProofMetrics := {
    cstNodes   := FiniteCount.saturate bCst
    dagNodes   := FiniteCount.saturate bDag
    heartbeats := FiniteCount.saturate bHb
    axioms     := .standardOnly
  }
  let shrinkMetrics : ProofMetrics := {
    cstNodes   := FiniteCount.saturate aCst
    dagNodes   := FiniteCount.saturate aDag
    heartbeats := FiniteCount.saturate aHb
    axioms     := .standardOnly
  }
  -- Post-shrink Step 1: batch-delete `.olean`/elaboration-proved dead private declarations.
  -- Use `collectMap2Delta baseEnv.constants.map₂ endState.env.constants.map₂` so chained
  -- `postEnv_A.setMainModule B` never mixes `A`'s private constants into `B`'s.
  let mut finalSrc := curSrc
  let mut deadPrivSaved : Nat := 0
  let verifiedDeadResRef ← IO.mkRef (none : Option (SourceBytes × ElabCandidateResult))
  if runPostContraction then
    let endConsts := collectMap2Delta baseEnv.constants.map₂ endState.env.constants.map₂
    let postPhaseBConsts := applyCmdConstDeltas endConsts constDeltas.reverse
    let fileMod := NonEmptyText.ofOr "<file>" fileName
    let deadEntries :=
      AspergillusV2.Machine.Slice0.findDeadPrivateEntriesInMap endState.env postPhaseBConsts
        postPhaseBConsts.contains (fun _ => some fileMod) protectedNames
    let deadPrivNames : Std.HashSet String :=
      deadEntries.foldl (init := {}) fun s e => s.insert e.userName.raw
    if !deadPrivNames.isEmpty then
      match ← ContractionOps.harvestDeadPrivateEditsWithEnv baseEnv fileName deadPrivNames curSrc with
      | .error e =>
        return .error s!"harvestDeadPrivateEdits failed on '{fileName}': {e}"
      | .ok [] => pure ()
      | .ok deadEdits =>
        if !verifyDeadPrivatesWithElab then
          -- Caller (`Trampoline`) verifies via real `lake build` + `Certificate` with atomic rollback.
          match applyBatchDeleteEditsUnchecked curSrc deadEdits with
          | some batchSrc =>
            deadPrivSaved := curSrc.size - batchSrc.size
            finalSrc := batchSrc
          | none => pure ()
        else
          let oracleHbCap := Nat.min maxHeartbeatsPerProbe (Nat.max 5000 ((maxAfterCmdHb * 120) / 100 + 1000))
          let mut batchOk := false
          match applyBatchDeleteEditsUnchecked curSrc deadEdits with
          | some batchSrc =>
            let r ← elaborateCandidate baseEnv fileName batchSrc {} oracleHbCap false
            if r.isAccepted && r.warnings.isEmpty && allPublicDeclsPreserved endConsts r.newConstants then
              deadPrivSaved := curSrc.size - batchSrc.size
              finalSrc := batchSrc
              verifiedDeadResRef.set (some (batchSrc, r))
              batchOk := true
          | none => pure ()
          if !batchOk then
            let memOracle : SourceBytes → IO Bool := fun sb => do
              let r ← elaborateCandidate baseEnv fileName sb {} oracleHbCap false
              if r.isAccepted && r.warnings.isEmpty && allPublicDeclsPreserved endConsts r.newConstants then
                verifiedDeadResRef.set (some (sb, r))
                return true
              else return false
            match ← ContractionOps.contractTargetedSourceWith baseEnv fileName deadPrivNames [] memOracle curSrc with
            | .ok (postSrc, rep) =>
              finalSrc := postSrc
              deadPrivSaved := rep.beforeBytes.val - rep.afterBytes.val
            | .error e =>
              return .error s!"post-shrink targeted contraction failed on '{fileName}': {e}"
  let contractionSaved := haveLetSaved + deadPrivSaved
  let endConsts := collectMap2Delta baseEnv.constants.map₂ endState.env.constants.map₂
  -- Short-circuit when nothing changed after baseline: zero extra elaborations, exact `endState.env` valid!
  if finalSrc.raw == src.raw then
    return .ok ({
      accepted         := accepted
      rejected         := rejected
      beforeMetrics    := initMetrics
      afterMetrics     := shrinkMetrics
      beforeSource     := src
      afterSource      := finalSrc
      contractionBytes := ByteOffset.ofProof (Nat.min contractionSaved maxFileBytes) (Nat.min_le_right _ _)
    }, some endState.env, endConsts, baselineGoalInfos)
  let (finalMetrics, validPostEnv?) ←
    if finalSrc.raw == curSrc.raw then
      pure (shrinkMetrics, none)
    else if !verifyDeadPrivatesWithElab then
      -- Only dead-private batch deletions changed `curSrc` -> `finalSrc`; avoid redundant
      -- full-file elaboration right before `Trampoline`'s real `lake build` + `Certificate`.
      let finalCst ←
        match ← parseCommandsWithSpans baseEnv fileName finalSrc with
        | .ok (_, cs) => pure (countCommandsCstNodes cs)
        | .error e    => return .error s!"post-shrink parse failed on '{fileName}': {e}"
      pure ({ shrinkMetrics with cstNodes := FiniteCount.saturate finalCst }, none)
    else
      let finalCmds ←
        match ← parseCommandsWithSpans baseEnv fileName finalSrc with
        | .ok (_, cs) => pure cs
        | .error e => return .error s!"post-shrink parse failed: {e}"
      let finalRes ←
        match ← verifiedDeadResRef.get with
        | some (cachedSrc, cachedRes) =>
          if cachedSrc.raw == finalSrc.raw then pure cachedRes
          else elaborateCandidate baseEnv fileName finalSrc {} maxHeartbeatsPerProbe false
        | none =>
          elaborateCandidate baseEnv fileName finalSrc {} maxHeartbeatsPerProbe false
      if !finalRes.isAccepted || !finalRes.warnings.isEmpty then
        return .error s!"post-shrink elaboration/replay failed: {repr finalRes.errors} warnings={repr finalRes.warnings}"
      pure (proofMetricsOf (countCommandsCstNodes finalCmds) finalRes, some finalRes.postEnv)
  return .ok ({
    accepted         := accepted
    rejected         := rejected
    beforeMetrics    := initMetrics
    afterMetrics     := finalMetrics
    beforeSource     := src
    afterSource      := finalSrc
    contractionBytes := ByteOffset.ofProof (Nat.min contractionSaved maxFileBytes) (Nat.min_le_right _ _)
  }, validPostEnv?, endConsts, [])

def runShrinkProofPassWithEnv (baseEnv : Environment) (fileName : String) (src : SourceBytes)
    (maxHeartbeatsPerProbe : Nat := 200000)
    (runPostContraction : Bool := true)
    (protectedNames : Std.HashSet String := {})
    (rewrittenOrBloatedNames : Std.HashSet String := {})
    (verifyDeadPrivatesWithElab : Bool := true)
    (maxIntraFileThreads : Nat := maxIntraFileProbeThreads)
    (declCacheCtx? : Option (System.FilePath × ContentDigest) := none)
    (protectedDefNames : Std.HashSet String := {})
    (minSpanLines : Nat := 4) :
    IO (Except String (ShrinkPassReport × Option Environment)) := do
  match ← runShrinkProofPassWithGoalInfos baseEnv fileName src maxHeartbeatsPerProbe
      runPostContraction protectedNames rewrittenOrBloatedNames verifyDeadPrivatesWithElab
      maxIntraFileThreads declCacheCtx? protectedDefNames minSpanLines false with
  | .ok (rep, env?, _, _) => return .ok (rep, env?)
  | .error e              => return .error e

/-- Run the deterministic two-phase `GoalProofClass`-driven proof shrinking pass
    followed by targeted dead-private batch deletion and single-command orphaned `have`/`let`
    cleanup. -/
def runShrinkProofPass (baseEnv : Environment) (fileName : String) (src : SourceBytes)
    (maxHeartbeatsPerProbe : Nat := 200000)
    (runPostContraction : Bool := true)
    (protectedNames : Std.HashSet String := {})
    (rewrittenOrBloatedNames : Std.HashSet String := {})
    (verifyDeadPrivatesWithElab : Bool := true)
    (maxIntraFileThreads : Nat := maxIntraFileProbeThreads)
    (protectedDefNames : Std.HashSet String := {})
    (minSpanLines : Nat := 3) :
    IO (Except String ShrinkPassReport) := do
  match ← runShrinkProofPassWithEnv baseEnv fileName src maxHeartbeatsPerProbe runPostContraction
      protectedNames rewrittenOrBloatedNames verifyDeadPrivatesWithElab maxIntraFileThreads
      none protectedDefNames minSpanLines with
  | .ok (rep, _) => return .ok rep
  | .error e     => return .error e

/-- Convenience wrapper preloading parent `.olean`s once via `TemperOps.preloadEnvWithParsers`
    before running `runShrinkProofPass`. -/
def runShrinkProofWithImports (searchPath : Lean.SearchPath) (imports : Array Lean.Import)
    (fileName : String) (src : SourceBytes) (maxHeartbeatsPerProbe : Nat := 200000) :
    IO (Except String ShrinkPassReport) := do
  let env ←
    match ← preloadEnvWithParsers searchPath imports with
    | .ok e => pure e
    | .error err => return .error err
  runShrinkProofPass env fileName src maxHeartbeatsPerProbe

end AspergillusV2Shell.TemperBundleShrinkOps
