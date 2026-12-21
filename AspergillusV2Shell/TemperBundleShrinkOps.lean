import Lean
import AspergillusV2.Types.Values
import AspergillusV2.Types.Values.Count
import AspergillusV2.SyntaxPatch
import AspergillusV2.Dedupe
import AspergillusV2.Certificate
import AspergillusV2.Machine.Slice0
import AspergillusV2.ShellSupport
import AspergillusV2.Temper.Naming
import AspergillusV2.Temper.Bundle
import AspergillusV2.Temper.ShrinkProof
import AspergillusV2.Temper.BundleShrinkSupport
import AspergillusV2Shell.TemperOps
import AspergillusV2Shell.ContractionOps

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
      in topological order, elaborates in-process, and replays through the Lean kernel. -/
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
  let allPatches := results.flatMap BundleResult.allPatches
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
  if !elabRes.isAccepted then
    return .error s!"post-bundle elaboration/replay failed: {repr elabRes.errors} axioms={repr elabRes.nonStandardAxioms} replay={repr elabRes.replay}"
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

private def checkCmdAxiomsAndReplay (baseEnv : Environment)
    (newConsts : Std.HashMap Lean.Name Lean.ConstantInfo) : IO ProofAxiomVerdict := do
  if newConsts.isEmpty then
    return .standardOnly
  match ← (Lean.Kernel.Environment.replay newConsts baseEnv.toKernelEnv).toBaseIO with
  | .error _ =>
    return .nonStandard [{ declName := `kernelReplay, axiomName := `kernelReplayFailed }]
  | .ok kEnv =>
    let rEnv := Environment.ofKernelEnv kEnv
    let bad ← collectBadAxiomsInEnv rEnv newConsts
    return if bad.isEmpty then .standardOnly else .nonStandard bad

/-- Direct `MetaM` subgoal pre-filter executed against the exact `TacticInfo` `(mctxBefore,
    goalMVarId)` snapshot. Returns `true` iff the candidate tactic closes `goalMVarId` in `MetaM`
    with zero remaining subgoals (zero `evalTactic`, zero `runParserCategory`, zero
    `elabCommandTopLevel`). Returns `false` on any failure or heartbeat timeout so failing probes
    skip full-command `Elab.IO.processCommands`. -/
private def probeGoalInMetaM (fileName : String) (env : Environment)
    (goalCtx : GoalProbeContext) (tac : ShrinkTactic) (origHb hbCap : Nat) : IO Bool := do
  if (goalCtx.mctxBefore.findDecl? goalCtx.goalMVarId).isNone then
    return false
  let g := goalCtx.goalMVarId
  let hb0 ← IO.getNumHeartbeats
  let rawHbLimit :=
    match tac with
    | .grindTac | .aesopTac => Nat.min (hbCap * 1000) (Nat.max 2000000 (origHb * 2))
    | _                     => Nat.min (hbCap * 1000) (Nat.max 2000000 (origHb * 4))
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
  match ← (action.toIO coreCtx coreState {} metaState).toBaseIO with
  | .ok (closed, _, _) => return closed
  | .error _ => return false

/-- Elaborate a single command slice in-process via `Lean.Elab.IO.processCommands` (zero
    `elabCommandTopLevel`, zero `evalTactic`, zero `runParserCategory`, 100% `check`-clean)
    starting from the live scoped `baseCmdState`. -/
private def elabSingleCommandWithState (fileName : String) (cmdSrc : SourceBytes)
    (baseCmdState : Elab.Command.State) (maxHeartbeats : Nat)
    (rejectWarnings : Bool := false) :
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
    let (tacticsRaw, probes) := cmdStateOut.infoState.trees.foldl
      (init := (([] : List TacticSnapshot), ({} : Std.HashMap (Nat × Nat) GoalProbeContext)))
      fun acc tree =>
        collectTreeTacticsWithProbes cmdStateOut.env scope.opts cmdSrc.size cmdSrc.valid tree acc
    return (!hasErr, hbDelta, sortTacticSnapshots tacticsRaw, probes, cmdStateOut)

private def tryProbeCommandLattice (fileName : String)
    (preCmdState : Elab.Command.State)
    (initCmdConsts : Std.HashMap Lean.Name Lean.ConstantInfo)
    (origHb : Nat)
    (curCmdSrc : SourceBytes) (curMetrics : ProofMetrics)
    (curProbes : Std.HashMap (Nat × Nat) GoalProbeContext)
    (snap : TacticSnapshot) (maxHeartbeatsPerProbe : Nat)
    (rejectedAcc : List RejectedShrink) :
    IO (Option (AcceptedShrink × SourceBytes × Elab.Command.State × List TacticSnapshot ×
                Std.HashMap (Nat × Nat) GoalProbeContext × ProofMetrics) ×
        List RejectedShrink) := do
  let mut rejected := rejectedAcc
  let spanKey := (snap.span.startByte.val, snap.span.endByte.val)
  let goalCtx? := curProbes[spanKey]?
  for tac in ShrinkTactic.planGoalTactics snap curMetrics.cstNodes.val do
    let hbCap := ShrinkTactic.probeHeartbeatCap tac origHb maxHeartbeatsPerProbe
    let patch ←
      match parseSpanPatch snap.span tac.render.raw with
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
    -- Direct `MetaM` subgoal pre-filter: reject failing probes in microseconds without
    -- re-elaborating the entire theorem command via `Elab.IO.processCommands`.
    match goalCtx? with
    | some goalCtx =>
      let metaOk ← probeGoalInMetaM fileName preCmdState.env goalCtx tac origHb hbCap
      if !metaOk then
        continue
    | none => pure ()
    let (ok, hbDelta, candTactics, candProbes, candState) ←
      elabSingleCommandWithState fileName candSrc preCmdState hbCap true
    if !ok then
      continue
    let candConsts := collectMap2Delta preCmdState.env.constants.map₂ candState.env.constants.map₂
    if !allPublicDeclsPreserved initCmdConsts candConsts then
      continue
    let axVerdict ← checkCmdAxiomsAndReplay preCmdState.env candConsts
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
          match SourceBytes.parse tac.render.raw.toUTF8 with
          | .ok sb => sb
          | .error _ => SourceBytes.empty
        let accItem : AcceptedShrink := {
          span        := snap.span
          tactic      := tac
          replacement := replBytes
          before      := curMetrics
          after       := afterMetrics
          gateHolds   := hGate
        }
        return (some (accItem, candSrc, candState, candTactics, candProbes, afterMetrics), rejected)
    | .rejected rs =>
      rejected := {
        span    := snap.span
        tactic  := tac
        before  := curMetrics
        after   := afterMetrics
        reasons := rs
      } :: rejected
  return (none, rejected)

/-- Well-founded single-command bottom-up proof shrinking terminating on
    `(curMetrics.cstNodes.val, remaining.length)` — never re-elaborates the rest of the file
    and shifts `triedSpans` on accepted shrinks to prevent O(N^2) re-probing. -/
private def shrinkCommandFixpoint (fileName : String)
    (preCmdState : Elab.Command.State)
    (initCmdConsts : Std.HashMap Lean.Name Lean.ConstantInfo)
    (origHb : Nat)
    (cmdStartMs : Nat)
    (maxHeartbeatsPerProbe : Nat)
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
    -- Per-command wall-time budget cap (5 s) so a pathological proof never stalls the repo.
    let nowMs ← IO.monoMsNow
    if nowMs - cmdStartMs > 5000 then
      return (curCmdSrc, curPostState, curMetrics, accepted, rejected)
    let spanKey := (snap.span.startByte.val, snap.span.endByte.val)
    if triedSpans.contains spanKey then
      shrinkCommandFixpoint fileName preCmdState initCmdConsts origHb cmdStartMs maxHeartbeatsPerProbe
        declRewrittenOrBloated curCmdSrc curPostState curProbes curMetrics rest triedSpans accepted rejected
    else
      let (hit?, rejected') ← tryProbeCommandLattice fileName preCmdState initCmdConsts
        origHb curCmdSrc curMetrics curProbes snap maxHeartbeatsPerProbe rejected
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
          let fresh := (selectWitnessedGoalSpans candTactics declRewrittenOrBloated).filter fun s =>
            !shiftedTried.contains (s.span.startByte.val, s.span.endByte.val)
          shrinkCommandFixpoint fileName preCmdState initCmdConsts origHb cmdStartMs maxHeartbeatsPerProbe
            declRewrittenOrBloated candSrc candState candProbes afterMetrics fresh shiftedTried (accItem :: accepted) rejected'
        else
          shrinkCommandFixpoint fileName preCmdState initCmdConsts origHb cmdStartMs maxHeartbeatsPerProbe
            declRewrittenOrBloated curCmdSrc curPostState curProbes curMetrics rest (triedSpans.insert spanKey) accepted rejected'
      | none =>
        shrinkCommandFixpoint fileName preCmdState initCmdConsts origHb cmdStartMs maxHeartbeatsPerProbe
          declRewrittenOrBloated curCmdSrc curPostState curProbes curMetrics rest (triedSpans.insert spanKey) accepted rejected'
termination_by (curMetrics.cstNodes.val, remaining.length)
decreasing_by
  all_goals simp_wf
  · exact Prod.Lex.right _ (Nat.lt_succ_self rest.length)
  · exact Prod.Lex.left _ _ _hShrink
  · exact Prod.Lex.right _ (Nat.lt_succ_self rest.length)
  · exact Prod.Lex.right _ (Nat.lt_succ_self rest.length)

/-- Walk a source file command-by-command using a single rolling `Elab.Command.State`, shrinking
    only individual commands with non-trivial closed tactic spans. Terminates strictly on
    `src.raw.size - parserState.pos.byteIdx` (zero fuel, zero `partial`). -/
private def walkCommandsIncremental (fileName : String) (inputCtx : Lean.Parser.InputContext)
    (src : SourceBytes) (maxHeartbeatsPerProbe : Nat)
    (protectedNames : Std.HashSet String)
    (rewrittenOrBloatedNames : Std.HashSet String)
    (parserState : Lean.Parser.ModuleParserState) (cmdState : Elab.Command.State)
    (patches : List RawSpanPatch) (modifiedDecls : Std.HashSet Lean.Name)
    (accepted : List AcceptedShrink) (rejected : List RejectedShrink)
    (totalCstBefore totalCstAfter totalDagBefore totalDagAfter totalHbBefore totalHbAfter maxCmdHb : Nat) :
    IO (Elab.Command.State × List RawSpanPatch × Std.HashSet Lean.Name ×
        List AcceptedShrink × List RejectedShrink ×
        Nat × Nat × Nat × Nat × Nat × Nat × Nat) := do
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
      return (cmdState, patches, modifiedDecls, accepted, rejected,
        totalCstBefore, totalCstAfter, totalDagBefore, totalDagAfter, totalHbBefore, totalHbAfter, maxCmdHb)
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
      let cmdT0 ← IO.monoMsNow
      let (ok, origHb, cmdTactics, cmdProbes, nextCmdState) ←
        match cmdBounds? with
        | some (_, _, cmdSrc) =>
          elabSingleCommandWithState fileName cmdSrc cmdState maxHeartbeatsPerProbe
        | none =>
          -- Fallback slice from `parserState.pos` to `parserState'.pos` for non-positioned cmds.
          let p0 := parserState.pos.byteIdx
          let p1 := Nat.min parserState'.pos.byteIdx src.raw.size
          match SourceBytes.parse (src.raw.extract p0 p1) with
          | .ok cs   => elabSingleCommandWithState fileName cs cmdState maxHeartbeatsPerProbe
          | .error _ => pure (false, FiniteCount.zero, [], {}, cmdState)
      let cmdT1 ← IO.monoMsNow
      let baselineElapsedMs := cmdT1 - cmdT0
      let (nextState, nextPatches, nextModDecls, nextAcc, nextRej, aCst, bDag, aDag, aHb) ← do
        -- Skip probing if baseline failed, isn't a declaration, exceeds half the probe heartbeat
        -- budget, or already took >1.5s to elaborate (avoids stalling on pathological proofs).
        if !ok || !isDecl || origHb.val * 2 > maxHeartbeatsPerProbe || baselineElapsedMs > 1500 then
          pure (nextCmdState, patches, modifiedDecls, accepted, rejected, origCst, 0, 0, origHb.val)
        else
          match cmdBounds? with
          | none =>
            pure (nextCmdState, patches, modifiedDecls, accepted, rejected, origCst, 0, 0, origHb.val)
          | some (lineStart, rawEnd, cmdSrc) =>
            let origConsts := collectMap2Delta cmdState.env.constants.map₂ nextCmdState.env.constants.map₂
            let touchesProtected :=
              !protectedNames.isEmpty &&
              origConsts.toList.any fun (nm, _) =>
                protectedNames.contains (AspergillusV2.KernelEnv.userName nm).toString ||
                protectedNames.contains nm.toString
            let declRewrittenOrBloated :=
              !rewrittenOrBloatedNames.isEmpty &&
              (origConsts.toList.any (fun (nm, _) =>
                rewrittenOrBloatedNames.contains (AspergillusV2.KernelEnv.userName nm).toString ||
                rewrittenOrBloatedNames.contains nm.toString) ||
               match findCommandDeclIdent? cmd with
               | some nm => rewrittenOrBloatedNames.contains nm.toString
               | none => false)
            let relQueue := selectWitnessedGoalSpans cmdTactics declRewrittenOrBloated
            if relQueue.isEmpty || touchesProtected then
              pure (nextCmdState, patches, modifiedDecls, accepted, rejected, origCst, 0, 0, origHb.val)
            else if hB : lineStart ≤ rawEnd ∧ rawEnd ≤ src.raw.size then
              let origDag := countProofDagNodes origConsts
              let origMetrics : ProofMetrics := {
                cstNodes   := FiniteCount.saturate origCst
                dagNodes   := FiniteCount.saturate origDag
                heartbeats := origHb
                axioms     := .standardOnly
              }
              let (finalCmdSrc, finalCmdState, finalMetrics, acc', rej') ←
                shrinkCommandFixpoint fileName cmdState origConsts origHb.val cmdT1 maxHeartbeatsPerProbe
                  declRewrittenOrBloated cmdSrc nextCmdState cmdProbes origMetrics relQueue {} accepted rejected
              if finalCmdSrc.raw == cmdSrc.raw then
                pure (nextCmdState, patches, modifiedDecls, acc', rej',
                  origCst, origDag, origDag, origHb.val)
              else
                let hEndMax : rawEnd ≤ maxFileBytes := Nat.le_trans hB.2 src.valid
                let hStartMax : lineStart ≤ maxFileBytes := Nat.le_trans hB.1 hEndMax
                let span := ByteSpan.ofProof
                  (ByteOffset.ofProof lineStart hStartMax)
                  (ByteOffset.ofProof rawEnd hEndMax) hB.1
                let patch : RawSpanPatch := {
                  anchor      := { nodeKind := NonEmptyText.ofLiteral "command", span := span }
                  replacement := finalCmdSrc
                }
                let mod' :=
                  match findCommandDeclIdent? cmd with
                  | some nm => modifiedDecls.insert nm
                  | none    => modifiedDecls
                pure (finalCmdState, patch :: patches, mod', acc', rej',
                  finalMetrics.cstNodes.val, origDag, finalMetrics.dagNodes.val,
                  finalMetrics.heartbeats.val)
            else
              pure (nextCmdState, patches, modifiedDecls, accepted, rejected, origCst, 0, 0, origHb.val)
      if _hprog : parserState.pos.byteIdx < parserState'.pos.byteIdx then
        walkCommandsIncremental fileName inputCtx src maxHeartbeatsPerProbe protectedNames
          rewrittenOrBloatedNames parserState' nextState nextPatches nextModDecls nextAcc nextRej
          (totalCstBefore + origCst) (totalCstAfter + aCst)
          (totalDagBefore + bDag) (totalDagAfter + aDag)
          (totalHbBefore + origHb.val) (totalHbAfter + aHb) (Nat.max maxCmdHb (Nat.max origHb.val aHb))
      else
        return (nextState, nextPatches, nextModDecls, nextAcc, nextRej,
          totalCstBefore + origCst, totalCstAfter + aCst,
          totalDagBefore + bDag, totalDagAfter + aDag,
          totalHbBefore + origHb.val, totalHbAfter + aHb, Nat.max maxCmdHb (Nat.max origHb.val aHb))
  else
    return (cmdState, patches, modifiedDecls, accepted, rejected,
      totalCstBefore, totalCstAfter, totalDagBefore, totalDagAfter, totalHbBefore, totalHbAfter, maxCmdHb)
termination_by src.raw.size - parserState.pos.byteIdx
decreasing_by omega

/-- Run the deterministic incremental per-command `GoalProofClass`-driven proof shrinking pass
    followed by targeted in-memory `ContractionOps` cleanup (stripping only statically dead
    private helpers and orphaned/modified `have`/`let` bindings while preserving every non-private
    declaration and every declaration in `protectedNames`). -/
def runShrinkProofPass (baseEnv : Environment) (fileName : String) (src : SourceBytes)
    (maxHeartbeatsPerProbe : Nat := 200000)
    (runPostContraction : Bool := true)
    (protectedNames : Std.HashSet String := {})
    (rewrittenOrBloatedNames : Std.HashSet String := {}) :
    IO (Except String ShrinkPassReport) := do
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
  let (endState, patchesRev, modifiedDecls, acceptedRev, rejectedRev,
       bCst, aCst, bDag, aDag, bHb, aHb, maxCmdHb) ←
    walkCommandsIncremental fileName inputCtx src maxHeartbeatsPerProbe protectedNames
      rewrittenOrBloatedNames initParserSt initCmdState [] {} [] [] 0 0 0 0 0 0 0
  let curSrc ←
    if patchesRev.isEmpty then
      pure src
    else
      match applyCommandPatches src patchesRev.reverse with
      | .ok sb => pure sb
      | .error e => return .error s!"shrink patch application failed: {e}"
  let accepted := acceptedRev.reverse
  let rejected := rejectedRev.reverse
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
  let mut finalSrc := curSrc
  let mut contractionSaved : Nat := 0
  let cachedOracleRes ← IO.mkRef (none : Option (SourceBytes × ElabCandidateResult))
  if runPostContraction then
    let endConsts := collectMap2All endState.env.constants.map₂
    let rawDeadPrivNames :=
      AspergillusV2.Machine.Slice0.findDeadPrivateNamesInConsts endState.env endConsts
    let deadPrivNames : Std.HashSet String :=
      rawDeadPrivNames.fold (init := {}) fun s nm =>
        if protectedNames.contains nm then s else s.insert nm
    let modifiedSpans : List ByteSpan ←
      if modifiedDecls.isEmpty then pure []
      else
        match ← parseCommandsWithSpans baseEnv fileName curSrc with
        | .error _ => pure []
        | .ok (_, curCmds) =>
          pure (curCmds.filterMap fun cmd =>
            match findCommandDeclIdent? cmd.stx with
            | some nm => if modifiedDecls.contains nm then some cmd.anchor.span else none
            | none    => none)
    -- `maxHeartbeats` is per-command, so bound against `maxCmdHb` (NOT the whole-file sum `bHb`)
    -- with a safe floor so small commands never falsely time out during deletion verification.
    let oracleHbCap := Nat.min maxHeartbeatsPerProbe (Nat.max 5000 ((maxCmdHb * 120) / 100 + 1000))
    let memOracle : SourceBytes → IO Bool := fun sb => do
      let r ← elaborateCandidate baseEnv fileName sb {} oracleHbCap false
      let ok := r.isAccepted && allPublicDeclsPreserved endConsts r.newConstants
      if ok then
        cachedOracleRes.set (some (sb, r))
      return ok
    match ← ContractionOps.contractTargetedSourceWith baseEnv fileName deadPrivNames
        modifiedSpans memOracle curSrc with
    | .ok (postSrc, rep) =>
      finalSrc := postSrc
      contractionSaved := rep.beforeBytes.val - rep.afterBytes.val
    | .error _ => pure ()
  let finalMetrics ←
    if finalSrc.raw == curSrc.raw then
      pure shrinkMetrics
    else
      let finalCmds ←
        match ← parseCommandsWithSpans baseEnv fileName finalSrc with
        | .ok (_, cs) => pure cs
        | .error e => return .error s!"post-shrink parse failed: {e}"
      let finalRes ←
        match ← cachedOracleRes.get with
        | some (cachedSrc, cachedRes) =>
          if cachedSrc.raw == finalSrc.raw then pure cachedRes
          else elaborateCandidate baseEnv fileName finalSrc {} maxHeartbeatsPerProbe false
        | none =>
          elaborateCandidate baseEnv fileName finalSrc {} maxHeartbeatsPerProbe false
      if !finalRes.isAccepted then
        return .error s!"post-shrink elaboration/replay failed: {repr finalRes.errors}"
      pure (proofMetricsOf (countCommandsCstNodes finalCmds) finalRes)
  return .ok {
    accepted         := accepted
    rejected         := rejected
    beforeMetrics    := initMetrics
    afterMetrics     := finalMetrics
    beforeSource     := src
    afterSource      := finalSrc
    contractionBytes := ByteOffset.ofProof (Nat.min contractionSaved maxFileBytes) (Nat.min_le_right _ _)
  }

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
