import Lean
import AspergillusV2.Types.Values
import AspergillusV2.Types.Values.Count
import AspergillusV2.SyntaxPatch
import AspergillusV2.Dedupe
import AspergillusV2.Certificate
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
    `ContractionOps.contractLeanFileWith` (post-shrink cleanup stripping orphaned `have`
    bindings and dead private helpers while preserving every non-private declaration and type).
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

private def tryProbeLattice (baseEnv : Environment) (fileName : String)
    (initConsts : Std.HashMap Lean.Name Lean.ConstantInfo)
    (curSrc : SourceBytes) (curMetrics : ProofMetrics)
    (snap : TacticSnapshot) (usedLemmas : List NonEmptyText) (maxHeartbeatsPerProbe : Nat)
    (rejectedAcc : List RejectedShrink) :
    IO (Option (AcceptedShrink × SourceBytes × List ParsedCommand × ElabCandidateResult × ProofMetrics) ×
        List RejectedShrink) := do
  let hbCap := Nat.min maxHeartbeatsPerProbe (Nat.max 50000 (curMetrics.heartbeats.val * 2 + 10000))
  let mut rejected := rejectedAcc
  for tac in ShrinkTactic.baseLattice usedLemmas do
    let patch ←
      match parseSpanPatch snap.span tac.render.raw with
      | .ok p => pure p
      | .error _ => continue
    let candSrc ←
      match applyCommandPatches curSrc [patch] with
      | .ok sb => pure sb
      | .error _ => continue
    if candSrc.raw == curSrc.raw then
      continue
    let candCmds ←
      match ← parseCommandsWithSpans baseEnv fileName candSrc with
      | .ok (_, cs) => pure cs
      | .error _ => continue
    let candRes ← elaborateCandidate baseEnv fileName candSrc {} hbCap
    if !candRes.errors.isEmpty then
      continue
    if !allPublicDeclsPreserved initConsts candRes.newConstants then
      continue
    let afterMetrics := proofMetricsOf (countCommandsCstNodes candCmds) candRes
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
        return (some (accItem, candSrc, candCmds, candRes, afterMetrics), rejected)
    | .rejected rs =>
      rejected := {
        span    := snap.span
        tactic  := tac
        before  := curMetrics
        after   := afterMetrics
        reasons := rs
      } :: rejected
  return (none, rejected)

/-- Well-founded bottom-up proof-shrinking loop terminating on
    `(curMetrics.cstNodes.val, remaining.length)` — zero fuel, zero `partial`. -/
private def shrinkFixpoint (baseEnv : Environment) (fileName : String)
    (initConsts : Std.HashMap Lean.Name Lean.ConstantInfo) (maxHeartbeatsPerProbe : Nat)
    (curSrc : SourceBytes) (curCmds : List ParsedCommand) (curRes : ElabCandidateResult)
    (curMetrics : ProofMetrics) (remaining : List TacticSnapshot)
    (accepted : List AcceptedShrink) (rejected : List RejectedShrink) :
    IO (SourceBytes × List AcceptedShrink × List RejectedShrink) := do
  match remaining with
  | [] => return (curSrc, accepted, rejected)
  | snap :: rest =>
    let declName? := enclosingDeclName? curCmds snap.span
    let usedLemmas := extractUsedLemmaNames curRes.postEnv curRes.newConstants declName?
    let (hit?, rejected') ← tryProbeLattice baseEnv fileName initConsts
      curSrc curMetrics snap usedLemmas maxHeartbeatsPerProbe rejected
    match hit? with
    | some (accItem, candSrc, candCmds, candRes, afterMetrics) =>
      if _hShrink : afterMetrics.cstNodes.val < curMetrics.cstNodes.val then
        let fresh := selectClosedTacticSpans candRes.tactics
        shrinkFixpoint baseEnv fileName initConsts maxHeartbeatsPerProbe
          candSrc candCmds candRes afterMetrics fresh (accItem :: accepted) rejected'
      else
        shrinkFixpoint baseEnv fileName initConsts maxHeartbeatsPerProbe
          curSrc curCmds curRes curMetrics rest accepted rejected'
    | none =>
      shrinkFixpoint baseEnv fileName initConsts maxHeartbeatsPerProbe
        curSrc curCmds curRes curMetrics rest accepted rejected'
termination_by (curMetrics.cstNodes.val, remaining.length)
decreasing_by
  all_goals simp_wf
  · exact Prod.Lex.left _ _ _hShrink
  · exact Prod.Lex.right _ (Nat.lt_succ_self rest.length)
  · exact Prod.Lex.right _ (Nat.lt_succ_self rest.length)

/-- Run the deterministic bottom-up `InfoTree`-sliced proof shrinking pass followed by
    `ContractionOps` cleanup (stripping orphaned `have` bindings and unused private helpers
    while preserving every non-private declaration and type). -/
def runShrinkProofPass (baseEnv : Environment) (fileName : String) (src : SourceBytes)
    (maxHeartbeatsPerProbe : Nat := 200000)
    (runPostContraction : Bool := true) :
    IO (Except String ShrinkPassReport) := do
  let (initCmds, initRes) ←
    match ← collectTargetEnv baseEnv fileName src with
    | .ok r => pure r
    | .error e => return .error e
  let initMetrics := proofMetricsOf (countCommandsCstNodes initCmds) initRes
  let initQueue := selectClosedTacticSpans initRes.tactics
  let (curSrc, acceptedRev, rejectedRev) ← shrinkFixpoint baseEnv fileName initRes.newConstants
    maxHeartbeatsPerProbe src initCmds initRes initMetrics initQueue [] []
  let accepted := acceptedRev.reverse
  let rejected := rejectedRev.reverse
  let mut finalSrc := curSrc
  let mut contractionSaved : Nat := 0
  if runPostContraction then
    let nonce ← IO.monoNanosNow
    let tmpDir := System.FilePath.mk s!"/var/tmp/aspergillus-shrink-{nonce}"
    IO.FS.createDirAll tmpDir
    let tmpFile := tmpDir / fileName
    try
      match tmpFile.parent with
      | some p => IO.FS.createDirAll p
      | none   => pure ()
      IO.FS.writeBinFile tmpFile curSrc.raw
      let oracle : System.FilePath → IO Bool := fun fp => do
        match ← (IO.FS.readBinFile fp).toBaseIO with
        | .error _ => return false
        | .ok bs =>
          match SourceBytes.parse bs with
          | .error _ => return false
          | .ok sb =>
            let r ← elaborateCandidate baseEnv fileName sb {} maxHeartbeatsPerProbe
            return r.isAccepted && allPublicDeclsPreserved initRes.newConstants r.newConstants
      match ← ContractionOps.contractLeanFileWith oracle tmpFile with
      | .ok rep =>
        let postRaw ← IO.FS.readBinFile tmpFile
        match SourceBytes.parse postRaw with
        | .ok sb =>
          finalSrc := sb
          contractionSaved := rep.beforeBytes.val - rep.afterBytes.val
        | .error _ => pure ()
      | .error _ => pure ()
    finally
      let _ ← (IO.FS.removeDirAll tmpDir).toBaseIO
  let finalCmds ←
    match ← parseCommandsWithSpans baseEnv fileName finalSrc with
    | .ok (_, cs) => pure cs
    | .error e => return .error s!"post-shrink parse failed: {e}"
  let finalRes ← elaborateCandidate baseEnv fileName finalSrc {} maxHeartbeatsPerProbe
  if !finalRes.isAccepted then
    return .error s!"post-shrink elaboration/replay failed: {repr finalRes.errors}"
  let finalMetrics := proofMetricsOf (countCommandsCstNodes finalCmds) finalRes
  return .ok {
    accepted         := accepted.reverse
    rejected         := rejected.reverse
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
