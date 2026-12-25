import Lean
import AspergillusV2.Types.Values
import AspergillusV2.Types.Values.Count
import AspergillusV2.KernelEnv
import AspergillusV2.TypeDoctrine
import AspergillusV2.Certificate
import AspergillusV2.Dedupe
import AspergillusV2.SyntaxPatch
import AspergillusV2.ShellSupport
import AspergillusV2.Temper.Local
import AspergillusV2.Temper.Hoist
import AspergillusV2.Temper.PolyHoist
import AspergillusV2Shell.TemperOps
import AspergillusV2Shell.TemperPolyHoistOps
import AspergillusV2Shell.CertificateOps

/-!
  Thin imperative shell runner for `AspergillusV2.Temper.Local` and `AspergillusV2.Temper.Hoist`
  (`AspergillusV2Shell.TemperLocalHoistOps`).

  - All pure types and pure planning logic live in `AspergillusV2.Temper.Local` and
    `AspergillusV2.Temper.Hoist` (strict `ModuleRoleAllowlist` compliance: every public decl in
    this module is an `IO` effect adapter).
  - Orchestrates `TemperOps.parseCommandsWithSpans`, `TemperOps.applyCommandPatches`,
    `TemperOps.elaborateCandidate`, and `Certificate.verifyProtectedClosure` in-process,
    rolling back any candidate whose elaboration, kernel replay, standard-axiom check, or
    `Certificate` verification fails, or whose kernel terms introduce `Eq.ndrec` / `Eq.rec`.
  - Zero `leanprover-community/repl`, zero subprocesses, zero `partial`, zero `unsafe`,
    zero `sorry`, zero `!`/`getD`/`panic*`.
-/

namespace AspergillusV2Shell.TemperLocalHoistOps

open Lean
open AspergillusV2.Types.Values
open AspergillusV2.KernelEnv
open AspergillusV2.TypeDoctrine
open AspergillusV2.Certificate
open AspergillusV2.Dedupe
open AspergillusV2.SyntaxPatch
open AspergillusV2.ShellSupport
open AspergillusV2.Temper.Local
open AspergillusV2.Temper.Hoist
open AspergillusV2.Temper.PolyHoist
open AspergillusV2Shell.TemperOps
open AspergillusV2Shell.TemperPolyHoistOps

/-- When stripping no-op `subst`/`clear`/`rw [hv]` tactics leaves a broken subgoal (or an empty
    `by` block), probe the fixed deterministic fallback sequence (`rfl`, `simp`, `omega`, `grind`,
    `aesop`) against `preSrc` together with the non-tactic alias patches. -/
private def tryAliasFallbackTactics (baseEnv : Environment) (fileName : String)
    (origElab : ElabCandidateResult) (preSrc : SourceBytes) (plan : AliasPlanResult)
    (protectedRoots : List ProtectedRoot) :
    IO (Option (SourceBytes × ElabCandidateResult) × List NonEmptyText) := do
  let parsed ← parseCommandsWithSpans baseEnv fileName preSrc
  match parsed with
  | .error _ => return (none, [])
  | .ok (_, cmds) =>
    match cmds.find? (fun c =>
      match commandDeclName? c.stx with
      | some nm => nameMatches nm plan.spec.declName
      | none    => false) with
    | none => return (none, [])
    | some cmd =>
      match commandSigAndVal? cmd.stx with
      | none => return (none, [])
      | some (_, val) =>
        match declValSimpleRhs? val with
        | none => return (none, [])
        | some rhs =>
          match mkExactAnchor? preSrc rhs with
          | none => return (none, [])
          | some rhsAnchor =>
            let rhsStart := rhsAnchor.span.startByte.val
            let rhsEnd := rhsAnchor.span.endByte.val
            -- Keep alias patches outside the replaced `by ...` RHS (binders, sigs, callers).
            let outsidePatches := plan.patches.patches.filter fun p =>
              p.anchor.span.endByte.val ≤ rhsStart || rhsEnd ≤ p.anchor.span.startByte.val
            let mut diags : List NonEmptyText := []
            for step in TacticFallbackStep.all do
              let replacement := s!"by {step.render.raw}"
              match mkTextPatch? rhsAnchor replacement with
              | none => pure ()
              | some p =>
                match applyCommandPatches preSrc (p :: outsidePatches) with
                | .error e =>
                  let msg := s!"'{fileName}': alias fallback patch failed: {e}"
                  diags := mkDiag "local-alias: " msg :: diags
                | .ok patched =>
                  let res ← elaborateCandidate baseEnv fileName patched {} 5000 false
                  if verifyAdapterFreeCandidate origElab res protectedRoots then
                    return (some (patched, res), diags.reverse)
            return (none, diags.reverse)

/-- Apply `Temper.Local` Cleanup 1 (`reexportWrapperTheorem` deletion) to a single Lean source
    buffer, rolling back on any elaboration, replay, axiom, or `Certificate` refusal. -/
def applyReexportCleanup (baseEnv : Environment) (fileName : String) (src : SourceBytes)
    (protectedRoots : List ProtectedRoot)
    (preElab? : Option ElabCandidateResult := none)
    (preCmds? : Option (List ParsedCommand) := none) :
    IO (Except String (SourceBytes × ReexportPlan × ElabCandidateResult)) := do
  let baseElab ←
    match preElab? with
    | some e => pure e
    | none   => elaborateCandidate baseEnv fileName src {} 200000 false
  if !baseElab.isAccepted then
    return .error s!"baseline elaboration failed on '{fileName}': {repr baseElab.errors}"
  let cmds ←
    match preCmds? with
    | some cs => pure cs
    | none =>
      match ← parseCommandsWithSpans baseEnv fileName src with
      | .ok (_, cs) => pure cs
      | .error e    => return .error e
  let plan ←
    match planReexportDeletion baseElab.postEnv src cmds protectedRoots with
    | .ok p    => pure p
    | .error e => return .error e
  if plan.patches.patches.isEmpty then
    return .ok (src, plan, baseElab)
  let spliced ←
    match applyDisjointPatchesSourceChecked src plan.patches with
    | .ok sb   => pure sb
    | .error e => return .error e
  let candElab ← elaborateCandidate baseEnv fileName spliced {} 200000 false
  if verifyAdapterFreeCandidate baseElab candElab protectedRoots then
    return .ok (spliced, plan, candElab)
  else
    -- Roll back cleanly on failure.
    let emptyPlan : ReexportPlan := {
      protectedRoots     := protectedRoots
      deleted            := []
      rewritten          := []
      skippedProtected   := plan.skippedProtected
      patches            := DisjointPatches.empty
      protectedPreserved := by intro _ _ _ h; cases h
    }
    return .ok (src, emptyPlan, baseElab)

private def applyAliasCleanupCore (baseEnv : Environment) (fileName : String) (src : SourceBytes)
    (protectedRoots : List ProtectedRoot)
    (preElab? : Option ElabCandidateResult := none)
    (preCmds? : Option (List ParsedCommand) := none) :
    IO (Except String
      (SourceBytes × List AliasPlanResult × ElabCandidateResult × List NonEmptyText)) := do
  let origElab ←
    match preElab? with
    | some e => pure e
    | none   => elaborateCandidate baseEnv fileName src {} 200000 false
  if !origElab.isAccepted then
    return .error s!"baseline elaboration failed on '{fileName}': {repr origElab.errors}"
  let initCmds ←
    match preCmds? with
    | some cs => pure cs
    | none =>
      match ← parseCommandsWithSpans baseEnv fileName src with
      | .ok (_, cs) => pure cs
      | .error e    => return .error e
  let mut curSrc := src
  let mut curElab := origElab
  let mut curCmds := initCmds
  let mut results : List AliasPlanResult := []
  let mut diags : List NonEmptyText := []
  let orderedNames := topologicalCommandOrder initCmds
  for declNm in orderedNames do
    match curCmds.find? (fun c => commandDeclName? c.stx == some declNm) with
    | none => pure ()
    | some cmd =>
      let specs := detectAliasBindersInCommand curElab.postEnv curSrc cmd
      match specs with
      | [] => pure ()
      | spec :: _ =>
        match planAliasElimination curSrc cmd spec curCmds with
        | .error e =>
          let msg := s!"'{fileName}' ({declNm}): alias planning failed: {e}"
          diags := mkDiag "local-alias: " msg :: diags
        | .ok plan =>
          match plan.outcome with
          | .failClosedIndexedInduction =>
            results := plan :: results
            let msg := s!"'{fileName}' ({declNm}): skipped indexed induction"
            diags := mkDiag "local-alias: " msg :: diags
          | .deleteUnused | .substituteUsed =>
            if plan.patches.patches.isEmpty then
              pure ()
            else
              match applyDisjointPatchesSourceChecked curSrc plan.patches with
              | .error e =>
                let msg := s!"'{fileName}' ({declNm}): alias patch apply failed: {e}"
                diags := mkDiag "local-alias: " msg :: diags
              | .ok spliced =>
                let candElab ← elaborateCandidate baseEnv fileName spliced {} 5000 false
                if verifyAdapterFreeCandidate origElab candElab protectedRoots then
                  curSrc := spliced
                  curElab := candElab
                  results := plan :: results
                  match ← parseCommandsWithSpans baseEnv fileName curSrc with
                  | .ok (_, nextCmds) => curCmds := nextCmds
                  | .error _          => pure ()
                else if candElab.errors.length ≤ 1 then
                  let (fbRes?, fbDiags) ←
                    tryAliasFallbackTactics baseEnv fileName origElab curSrc plan protectedRoots
                  diags := fbDiags.reverse ++ diags
                  match fbRes? with
                  | some (fixedSrc, fixedElab) =>
                    curSrc := fixedSrc
                    curElab := fixedElab
                    results := plan :: results
                    match ← parseCommandsWithSpans baseEnv fileName curSrc with
                    | .ok (_, nextCmds) => curCmds := nextCmds
                    | .error _          => pure ()
                  | none =>
                    let msg := s!"'{fileName}' ({declNm}): rolled back alias after elab failure"
                    diags := mkDiag "local-alias: " msg :: diags
                else
                  let msg := s!"'{fileName}' ({declNm}): rolled back alias (caller/elab errors)"
                  diags := mkDiag "local-alias: " msg :: diags
  return .ok (curSrc, results.reverse, curElab, diags.reverse)

/-- Apply `Temper.Local` Cleanup 2 (`aliasHypothesis` elimination, zero `Eq.ndrec` adapters)
    across a Lean source buffer in deterministic order. Genuine `v`-indexed inductions fail
    closed untouched; locally broken subgoals probe `TacticFallbackStep.all` (`rfl`, `simp`,
    `omega`, `grind`, `aesop`) before rolling back. -/
def applyAliasCleanup (baseEnv : Environment) (fileName : String) (src : SourceBytes)
    (protectedRoots : List ProtectedRoot)
    (preElab? : Option ElabCandidateResult := none)
    (preCmds? : Option (List ParsedCommand) := none) :
    IO (Except String (SourceBytes × List AliasPlanResult × ElabCandidateResult)) := do
  match ← applyAliasCleanupCore baseEnv fileName src protectedRoots preElab? preCmds? with
  | .ok (s, rs, e, _) => return .ok (s, rs, e)
  | .error err        => return .error err

/-- Apply `Temper.Local` Cleanup 3 (`rawScalarIfChain` → `match` lowering) to a Lean source
    buffer, rolling back on any elaboration, replay, axiom, or `Certificate` refusal. -/
def applyScalarIfChainLowering (baseEnv : Environment) (fileName : String) (src : SourceBytes)
    (protectedRoots : List ProtectedRoot) (minArms : Nat := 3)
    (preElab? : Option ElabCandidateResult := none)
    (preCmds? : Option (List ParsedCommand) := none) :
    IO (Except String (SourceBytes × List ScalarIfChainCandidate × ElabCandidateResult)) := do
  let baseElab ←
    match preElab? with
    | some e => pure e
    | none   => elaborateCandidate baseEnv fileName src {} 200000 false
  if !baseElab.isAccepted then
    return .error s!"baseline elaboration failed on '{fileName}': {repr baseElab.errors}"
  let cmds ←
    match preCmds? with
    | some cs => pure cs
    | none =>
      match ← parseCommandsWithSpans baseEnv fileName src with
      | .ok (_, cs) => pure cs
      | .error e    => return .error e
  let (cands, dp) ←
    match planScalarIfChainLowering src cmds minArms with
    | .ok r    => pure r
    | .error e => return .error e
  if dp.patches.isEmpty then
    return .ok (src, [], baseElab)
  let spliced ←
    match applyDisjointPatchesSourceChecked src dp with
    | .ok sb   => pure sb
    | .error e => return .error e
  let candElab ← elaborateCandidate baseEnv fileName spliced {} 200000 false
  if verifyAdapterFreeCandidate baseElab candElab protectedRoots then
    return .ok (spliced, cands, candElab)
  else
    return .ok (src, [], baseElab)

/-- Infer the Lean type of a candidate hole argument expression by elaborating a helper probe
    against `env` inside the exact enclosing `namespace` / `open` scope of the cloned cluster.
    Returns explicit `.error` diagnostics on failure instead of silently returning `none`. -/
private def inferHoleTypeText (env : Environment)
    (enclosingNs : Name) (openHeader closeFooter : String)
    (paramBinders : List NonEmptyText) (argText : String) : IO (Except String String) := do
  let trimmedArg := argText.trimAscii.toString
  if trimmedArg.isEmpty then
    return .error "skipped empty hole argument expression"
  let bindersStr := String.intercalate " " (paramBinders.map (·.raw))
  let probeLeaf := `_aspHoistTypeProbe
  let probeFull := if enclosingNs.isAnonymous then probeLeaf else enclosingNs ++ probeLeaf
  let defLine :=
    if bindersStr.isEmpty then s!"def {probeLeaf} := {argText}\n"
    else s!"def {probeLeaf} {bindersStr} := {argText}\n"
  let probeSrc := s!"{openHeader}{defLine}{closeFooter}"
  let ic := Lean.Parser.mkInputContext probeSrc "<hoist-type-probe>"
  let cmdState := Elab.Command.mkState env {} {}
  match ← (Elab.IO.processCommands ic {} cmdState).toBaseIO with
  | .error e => return .error s!"hole type probe failed to run for '{argText}': {e}"
  | .ok st =>
    if st.commandState.messages.hasErrors then
      let errs ← st.commandState.messages.toList.filterMapM fun msg =>
        if msg.severity == .error then do pure (some (← msg.toString)) else pure none
      return .error s!"hole type probe error for '{argText}': {String.intercalate "; " errs}"
    match st.commandState.env.find? probeFull with
    | some (.defnInfo dv) =>
      -- Peel the `paramBinders.length` leading `forallE` binders to get the argument's type.
      let mut ty := dv.type
      for _ in paramBinders do
        match ty with
        | .forallE _ _ b _ => ty := b
        | _                => pure ()
      let ctx : Core.Context := { fileName := "<hoist-pp>", fileMap := FileMap.ofString "" }
      let mctx : Meta.Context := {}
      let action : Meta.MetaM String := do
        let fmt ← Meta.ppExpr ty
        pure fmt.pretty
      match ← ((action.run' mctx {}).run' ctx { env := st.commandState.env }).toBaseIO with
      | .ok s =>
        let trimmed := s.trimAscii.toString
        if trimmed.isEmpty then return .error s!"hole type probe pretty-printed empty type for '{argText}'"
        else return .ok trimmed
      | .error e =>
        let msg ← e.toMessageData.toString
        return .error s!"hole type probe pretty-print failed for '{argText}': {msg}"
    | _ => return .error s!"hole type probe did not produce '{probeFull}' for '{argText}'"

/-- Try elaborating a hoisted helper candidate in strict preference order:
    1. `private def <name>` + `@[simp] private theorem <name>_eq ... := rfl`
    2. `private def <name>` + `@[simp] private theorem <name>_eq ... := by unfold <name>; rfl`
    3. `private def <name>` + `@[simp] private theorem <name>_eq ... := by simp [<name>]`
    4. `private def <name>` without the unfolding lemma (`.omitted`)
    Returns the first candidate passing elaboration, kernel replay, standard-axiom checks, and
    `Certificate` verification, or an explicit error diagnostic summarizing why all failed. -/
private def tryBuildHoistClusterInput
    (baseEnv : Environment) (moduleName : NonEmptyText) (fileName : String)
    (src : SourceBytes) (baseElab : ElabCandidateResult)
    (protectedRoots : List ProtectedRoot)
    (effAvailMods : List NonEmptyText)
    (clusterId : Nat) (members : List CloneMember) (skeleton : LggSkeleton)
    (previewName : NonEmptyText) (enclosingNs : Name)
    (paramBinders paramNames : List NonEmptyText) (retTyNe bodyNe : NonEmptyText)
    (insAnc : SubtreeAnchor) (memberEdits : List HoistMemberEdit)
    (beforeDag beforeCst : Nat) :
    IO (Except String HoistClusterInput) := do
  let mNames := members.map (·.declName.raw)
  let allCands := renderHoistedHelperCandidates true previewName paramBinders paramNames retTyNe bodyNe
  -- Try at most the preferred `@[simp]` form and the `.omitted` fallback (never 4× full-file elabs).
  let cands :=
    match allCands with
    | first :: rest =>
      match rest.reverse.head? with
      | some last => [first, last]
      | none      => [first]
    | [] => []
  let trialHbCap := Nat.min 200000 (Nat.max 5000 ((baseElab.heartbeats.val * 150) / 100 + 5000))
  let mut lastErr := s!"no hoist candidates produced for '{previewName.raw}'"
  for (defTxt, simpOpt) in cands do
    let defParse := SourceBytes.parse defTxt.raw.toUTF8
    let simpParse : Except String HoistSimpLemma :=
      match simpOpt with
      | none         => .ok .omitted
      | some simpTxt => (SourceBytes.parse simpTxt.raw.toUTF8).map .emitted
    match defParse, simpParse with
    | .error e, _ => lastErr := s!"helper def buffer invalid for '{previewName.raw}': {e}"
    | _, .error e => lastErr := s!"simp lemma buffer invalid for '{previewName.raw}': {e}"
    | .ok helperBuf, .ok simpLem =>
      let combinedBytes :=
        match simpLem with
        | .emitted sb => helperBuf.raw ++ "\n".toUTF8 ++ sb.raw ++ "\n".toUTF8
        | .omitted    => helperBuf.raw ++ "\n".toUTF8
      match SourceBytes.parse combinedBytes with
      | .error e => lastErr := s!"combined helper buffer invalid for '{previewName.raw}': {e}"
      | .ok helperCombined =>
        let trialPatches :=
          RawSpanPatch.insert insAnc helperCombined ::
          memberEdits.map fun me => { anchor := me.anchor, replacement := me.replacement }
        match applyCommandPatches src trialPatches with
        | .error e => lastErr := s!"patch splice failed for '{previewName.raw}': {e}"
        | .ok trialSrc =>
          let trialElab ← elaborateCandidate baseEnv fileName trialSrc {} trialHbCap false
          if verifyAdapterFreeCandidate baseElab trialElab protectedRoots then
            let names := previewName.raw :: mNames
            let afterCst ←
              match ← parseCommandsWithSpans baseEnv fileName trialSrc with
              | .error e =>
                lastErr := s!"re-parse failed for '{previewName.raw}': {e}"
                pure (beforeCst + 1)
              | .ok (_, tCmds) =>
                pure (sumNamespacedCstNodes tCmds names enclosingNs)
            let trialLocalNames := trialElab.newConstants.toList.map (·.1)
            let (afterDag, _) :=
              sumResolvedDefDagNodes trialElab.postEnv names enclosingNs trialLocalNames moduleName.raw
            return .ok {
              clusterId       := FiniteCount.saturate clusterId
              members         := members
              skeleton        := skeleton
              availableMods   := effAvailMods
              helperDefSource := helperBuf
              simpLemma       := simpLem
              helperAnchor    := insAnc
              memberEdits     := memberEdits
              before          := { dagNodes := FiniteCount.saturate beforeDag, cstNodes := FiniteCount.saturate beforeCst }
              after           := { dagNodes := FiniteCount.saturate afterDag, cstNodes := FiniteCount.saturate afterCst }
            }
          else
            let errSummary := String.intercalate "; " (trialElab.errors.map (·.raw))
            let replayMsg := match trialElab.replay with | .clean => "" | .failed m => s!" replay={m.raw}"
            lastErr := s!"trial elaboration rejected for '{previewName.raw}': {errSummary}{replayMsg}{forbiddenRecursorNote baseElab trialElab}"
  return .error lastErr

/-- Run `Temper.Hoist` over Channel A `MdlCluster`s and `StitchAbstraction`s discovered in `src`:
    - Resolves every constant strictly via proof-carrying `ResolvedConstName` (zero `Name.mkSimple`).
    - Probes hole types inside the exact enclosing `namespace` / `open` scope (`activeScopeHeader`).
    - Derives clean longest-shared-stem names (refusing collisions with zero `_1`/`_2` suffixes).
    - Emits `private def <stem> ...` + resilient `@[simp] private theorem <stem>_eq` (omitting
      only the lemma if equation-compiler splitting prevents unfolding while helper + callers pass).
    - Applies ALL pairwise-disjoint accepted hoist plans in one pass (zero dropped plans after 1).
    - Surfaces explicit `skippedErrors` diagnostics (zero silent swallows). -/
def applyHoistPass (baseEnv : Environment) (moduleName : NonEmptyText) (fileName : String)
    (src : SourceBytes) (protectedRoots : List ProtectedRoot)
    (availableMods : List NonEmptyText := []) (extraExistingNames : List String := [])
    (preElab? : Option ElabCandidateResult := none)
    (preCmds? : Option (List ParsedCommand) := none)
    (externallyUnfoldedDefs : Std.HashSet Lean.Name := {}) :
    IO (Except String (SourceBytes × HoistSelectionReport × ElabCandidateResult)) := do
  let baseElab ←
    match preElab? with
    | some e => pure e
    | none   => elaborateCandidate baseEnv fileName src {} 200000 false
  if !baseElab.isAccepted then
    return .error s!"baseline elaboration failed on '{fileName}': {repr baseElab.errors}"
  let cmds ←
    match preCmds? with
    | some cs => pure cs
    | none =>
      match ← parseCommandsWithSpans baseEnv fileName src with
      | .ok (_, cs) => pure cs
      | .error e    => return .error e
  let targets := collectInMemoryDefTargets moduleName baseElab
  if targets.length < 2 then
    return .ok (src, {
      accepted := [], skippedCollisions := [], skippedNoStem := FiniteCount.zero,
      skippedNonShrinking := FiniteCount.zero, skippedOverlap := FiniteCount.zero,
      skippedErrors := []
    }, baseElab)
  let auReport := analyzeNearMissClones targets
  let stitchReport := Stitch.analyzeStitchAbstractions (collectStitchItemsFromTargets targets)
  let srcClusters := collectHoistSourceClusters auReport.clusters stitchReport.abstractions
  let selectedClusters := (selectNonOverlappingClusters srcClusters).val
  let existingDecls :=
    extraExistingNames ++
    (collectCommandsWithNamespace cmds |>.map fun (_, _, fullNm) => fullNm.toString) ++
    (baseElab.newConstants.toList.map fun (n, _) => (userName n).toString)
  let baseLocalNames := baseElab.newConstants.toList.map (·.1)
  let effAvailMods := if availableMods.isEmpty then [moduleName] else availableMods
  -- Pass A (`PolyHoist`): constructive single-shot `MetaM` dependent pattern anti-unification
  -- over BOTH Channel A `HoistSourceCluster`s AND polymorphic multi-declaration clusters.
  let (polyInputs, polyCollisions, polyNoStem, polyDiags) ←
    collectPolyHoistCandidates baseEnv moduleName fileName src baseElab cmds
      protectedRoots effAvailMods existingDecls selectedClusters [] 0 externallyUnfoldedDefs
  let mut clusterInputs : List HoistClusterInput := polyInputs.reverse
  let mut earlyCollisions : List NonEmptyText := polyCollisions.reverse
  let mut earlyNoStem : Nat := polyNoStem
  let earlyErrorsRef ← IO.mkRef (polyDiags.reverse.map (·.toNonEmptyText))
  let recordErr (stage detail : String) : IO Unit := do
    earlyErrorsRef.modify fun es => (HoistDiagnostic.mkText stage detail).toNonEmptyText :: es
  let polyClaimedNames : List String :=
    polyInputs.flatMap fun inp => inp.members.map (·.declName.raw)
  let mut nextId : Nat := polyInputs.length
  for sc in selectedClusters do
    let members := sc.members
    let mNames := members.map (·.declName.raw)
    let isStitch := match sc with | .stitch _ => true | .antiUnify _ => false
    if isStitch && !mNames.any (fun nm => polyClaimedNames.contains nm) then
      let memberCmds : Option (List (CloneMember × ParsedCommand × Lean.Syntax × Lean.Syntax)) :=
        members.mapM fun m =>
          match findDeclCommandByUserName? cmds m.declName.raw with
          | none => none
          | some (cmd, _, _) =>
            match commandSigAndVal? cmd.stx with
            | none => none
            | some (sig, val) =>
              match declValSimpleRhs? val with
              | none => none
              | some rhs => some (m, cmd, sig, rhs)
      match memberCmds with
      | none => pure ()
      | some mRows =>
        match mRows with
        | [] | [_] => pure ()
        | (_, firstCmd, firstSig, _) :: _ =>
          let rhss := mRows.map (fun (_, _, _, rhs) => rhs)
          let (baseBinders, baseNames) := extractBinderParams src firstSig
          let minStart := mRows.foldl (init := firstCmd.anchor.span.startByte.val) fun acc (_, c, _, _) =>
            min acc c.anchor.span.startByte.val
          let (enclosingNs, openHeader, closeFooter) := activeScopeHeader src cmds minStart
          let beforeCst := rhss.foldl (fun acc r => acc + countCstNodes r) 0
          let (beforeDag, missingBefore) :=
            sumResolvedDefDagNodes baseElab.postEnv mNames enclosingNs baseLocalNames moduleName.raw
          if !missingBefore.isEmpty then
            recordErr "resolve" s!"could not resolve definitions in env: {String.intercalate ", " missingBefore.reverse}"
          -- For Stitch abstractions where full-body outer shapes differ, hoist the shared compound
          -- subexpression directly into a helper + resilient @[simp] lemma.
          match rhss, findCommonCstSubexpr? src rhss 5 with
          | r0 :: _, some (subTxt, subAncs) =>
            match findSubexprByText? src r0 subTxt.raw with
            | none => pure ()
            | some subStx =>
                let (usedBinders, usedNames) := filterBindersUsedInSubexpr baseBinders baseNames subStx
                match ← inferHoleTypeText baseElab.postEnv enclosingNs openHeader closeFooter usedBinders subTxt.raw with
                | .error e => recordErr "stitchTypeProbe" e
                | .ok subTyTxt =>
                  match resolveHoistName mNames sc.skeleton existingDecls with
                  | .skippedNoStem =>
                    earlyNoStem := earlyNoStem + 1
                  | .skippedCollision cand =>
                    earlyCollisions := cand :: earlyCollisions
                  | .named previewName =>
                    let subTyNe := NonEmptyText.ofOr "Nat" subTyTxt
                    match mkRangeAnchor? src (NonEmptyText.ofLiteral "hoistInsert") minStart minStart with
                    | none =>
                      recordErr "anchor" s!"failed to construct Stitch insert anchor at byte {minStart} for '{previewName.raw}'"
                    | some insAnc =>
                      let callTxt := renderDelegationCall previewName usedNames
                      match SourceBytes.parse callTxt.raw.toUTF8 with
                      | .error e =>
                        recordErr "stitchCall" s!"invalid call buffer for '{previewName.raw}': {e}"
                      | .ok callBuf =>
                        let memberEdits : List HoistMemberEdit :=
                          (mRows.zip subAncs).map fun ((m, _, _, _), subAnc) =>
                            { member      := m
                              modulePath  := NonEmptyText.ofOr "file" fileName
                              anchor      := subAnc
                              replacement := callBuf }
                        match ← tryBuildHoistClusterInput baseEnv moduleName fileName src baseElab
                            protectedRoots effAvailMods nextId members sc.skeleton previewName
                            enclosingNs usedBinders usedNames subTyNe subTxt
                            insAnc memberEdits beforeDag beforeCst with
                        | .ok inp =>
                          clusterInputs := inp :: clusterInputs
                          nextId := nextId + 1
                        | .error e =>
                          recordErr "stitchTrial" e
          | _, _ => pure ()
  let earlyErrors ← earlyErrorsRef.get
  let rawReport := planHoistBatch clusterInputs.reverse existingDecls
  let baseReport : HoistSelectionReport := {
    accepted            := rawReport.accepted
    skippedCollisions   := earlyCollisions.reverse ++ rawReport.skippedCollisions
    skippedNoStem       := FiniteCount.saturate (earlyNoStem + rawReport.skippedNoStem.val)
    skippedNonShrinking := rawReport.skippedNonShrinking
    skippedOverlap      := rawReport.skippedOverlap
    skippedErrors       := earlyErrors.reverse ++ rawReport.skippedErrors
  }
  match baseReport.accepted with
  | [] => return .ok (src, baseReport, baseElab)
  | plans =>
    -- Fast path: apply ALL pairwise-disjoint accepted plans in one atomic batch.
    match planHoistIntraFilePatchesBatch plans with
    | .ok dp =>
      match applyDisjointPatchesSourceChecked src dp with
      | .ok finalSrc =>
        let finalElab ← elaborateCandidate baseEnv fileName finalSrc {} 200000 false
        if verifyAdapterFreeCandidate baseElab finalElab protectedRoots then
          return .ok (finalSrc, baseReport, finalElab)
      | .error e =>
        recordErr "batchApply" e
    | .error e =>
      recordErr "batchPlan" e
    -- Fallback on rare cross-plan interaction: apply each accepted plan individually in order,
    -- reporting any rolled-back plan explicitly in `skippedErrors`.
    let mut curSrc := src
    let mut curElab := baseElab
    let mut appliedPlans : List HoistCandidatePlan := []
    let mut applyErrors : List NonEmptyText := []
    for plan in plans do
      -- Re-parse only when applying onto an already-modified buffer (anchors shifted).
      if appliedPlans.isEmpty then
        match planHoistIntraFilePatches plan with
        | .error e =>
          applyErrors := (HoistDiagnostic.mkText "plan" s!"{plan.hoistedName.raw}: {e}").toNonEmptyText :: applyErrors
        | .ok dp =>
          match applyDisjointPatchesSourceChecked curSrc dp with
          | .error e =>
            applyErrors := (HoistDiagnostic.mkText "apply" s!"{plan.hoistedName.raw}: {e}").toNonEmptyText :: applyErrors
          | .ok candSrc =>
            let candElab ← elaborateCandidate baseEnv fileName candSrc {} 200000 false
            if verifyAdapterFreeCandidate baseElab candElab protectedRoots then
              curSrc := candSrc
              curElab := candElab
              appliedPlans := plan :: appliedPlans
            else
              let errStr := String.intercalate "; " (candElab.errors.map (·.raw)) ++ forbiddenRecursorNote baseElab candElab
              applyErrors := (HoistDiagnostic.mkText "elab" s!"{plan.hoistedName.raw}: {errStr}").toNonEmptyText :: applyErrors
      else
        -- Re-run single-plan hoist on the updated buffer so byte anchors stay exact.
        match ← parseCommandsWithSpans baseEnv fileName curSrc with
        | .error e =>
          applyErrors := (HoistDiagnostic.mkText "reparse" s!"{plan.hoistedName.raw}: {e}").toNonEmptyText :: applyErrors
        | .ok (_, nextCmds) =>
          let mNames := plan.memberEdits.map (·.member.declName.raw)
          let reRows? : Option (List (CloneMember × ParsedCommand × Lean.Syntax × Lean.Syntax)) :=
            plan.memberEdits.mapM fun me =>
              match findDeclCommandByUserName? nextCmds me.member.declName.raw with
              | none => none
              | some (cmd, _, _) =>
                match commandSigAndVal? cmd.stx with
                | none => none
                | some (sig, val) =>
                  match declValSimpleRhs? val with
                  | none => none
                  | some rhs => some (me.member, cmd, sig, rhs)
          match reRows? with
          | none =>
            applyErrors := (HoistDiagnostic.mkText "reanchor" s!"could not relocate members for '{plan.hoistedName.raw}'").toNonEmptyText :: applyErrors
          | some [] | some [_] =>
            applyErrors := (HoistDiagnostic.mkText "reanchor" s!"fewer than 2 members relocated for '{plan.hoistedName.raw}'").toNonEmptyText :: applyErrors
          | some (reRows@((_, firstC, _, _) :: _)) =>
            let minS := reRows.foldl (init := firstC.anchor.span.startByte.val) fun acc (_, c, _, _) =>
              min acc c.anchor.span.startByte.val
            match mkRangeAnchor? curSrc (NonEmptyText.ofLiteral "hoistInsert") minS minS with
            | none =>
              applyErrors := (HoistDiagnostic.mkText "reanchor" s!"insert anchor failed for '{plan.hoistedName.raw}'").toNonEmptyText :: applyErrors
            | some insA =>
              let newEdits : List HoistMemberEdit :=
                (reRows.zip plan.memberEdits).filterMap fun ((m, _, _, rhs), oldMe) =>
                  (mkExactAnchor? curSrc rhs).map fun rhsA =>
                    { member := m, modulePath := oldMe.modulePath, anchor := rhsA, replacement := oldMe.replacement }
              if hLen : 2 ≤ newEdits.length then
                let rePlan : HoistCandidatePlan := {
                  plan with
                  helperAnchor     := insA
                  memberEdits      := newEdits
                  memberCountGeTwo := hLen
                }
                match planHoistIntraFilePatches rePlan with
                | .error e =>
                  applyErrors := (HoistDiagnostic.mkText "plan" s!"{plan.hoistedName.raw}: {e}").toNonEmptyText :: applyErrors
                | .ok dp =>
                  match applyDisjointPatchesSourceChecked curSrc dp with
                  | .error e =>
                    applyErrors := (HoistDiagnostic.mkText "apply" s!"{plan.hoistedName.raw}: {e}").toNonEmptyText :: applyErrors
                  | .ok candSrc =>
                    let candElab ← elaborateCandidate baseEnv fileName candSrc {} 200000 false
                    if verifyAdapterFreeCandidate baseElab candElab protectedRoots then
                      curSrc := candSrc
                      curElab := candElab
                      appliedPlans := rePlan :: appliedPlans
                    else
                      let errStr := String.intercalate "; " (candElab.errors.map (·.raw)) ++ forbiddenRecursorNote baseElab candElab
                      applyErrors := (HoistDiagnostic.mkText "elab" s!"{plan.hoistedName.raw}: {errStr}").toNonEmptyText :: applyErrors
              else
                applyErrors := (HoistDiagnostic.mkText "reanchor" s!"fewer than 2 re-anchored edits for '{plan.hoistedName.raw}'").toNonEmptyText :: applyErrors
    let finalReport : HoistSelectionReport := {
      accepted            := appliedPlans.reverse
      skippedCollisions   := baseReport.skippedCollisions
      skippedNoStem       := baseReport.skippedNoStem
      skippedNonShrinking := baseReport.skippedNonShrinking
      skippedOverlap      := baseReport.skippedOverlap
      skippedErrors       := earlyErrors.reverse ++ rawReport.skippedErrors ++ applyErrors.reverse
    }
    return .ok (curSrc, finalReport, curElab)

/-- Run `Temper.Local` (`reexport` → `alias` → `scalarIfChain`) and `Temper.Hoist` to a bounded
    deterministic fixpoint, reusing the already-elaborated `ElabCandidateResult` and parsed
    commands across sub-passes and stopping as soon as a pass produces byte-identical output. -/
def applyLocalAndHoistFixpoint (baseEnv : Environment) (moduleName : NonEmptyText)
    (fileName : String) (src : SourceBytes) (protectedRoots : List ProtectedRoot)
    (availableMods : List NonEmptyText := [])
    (runHoist : Bool := true)
    (preElab? : Option ElabCandidateResult := none)
    (preCmds? : Option (List ParsedCommand) := none)
    (externallyUnfoldedDefs : Std.HashSet Lean.Name := {}) :
    IO (Except String
      (SourceBytes × FiniteCount × ElabCandidateResult × List ParsedCommand ×
        Std.HashSet String × List NonEmptyText)) := do
  let mut cur := src
  let mut curElab ←
    match preElab? with
    | some e => pure e
    | none   => elaborateCandidate baseEnv fileName src {} 200000 false
  if !curElab.isAccepted then
    return .error s!"baseline elaboration failed on '{fileName}': {repr curElab.errors}"
  let mut curCmds ←
    match preCmds? with
    | some cs => pure cs
    | none =>
      match ← parseCommandsWithSpans baseEnv fileName src with
      | .ok (_, cs) => pure cs
      | .error _    => pure []
  let mut edits : Nat := 0
  let mut rewrittenNames : Std.HashSet String := {}
  let mut diags : List NonEmptyText := []
  let initCmdCount := curCmds.length
  let reparse := fun (sb : SourceBytes) (fallback : List ParsedCommand) => do
    match ← parseCommandsWithSpans baseEnv fileName sb with
    | .ok (_, cs) => pure cs
    | .error _    => pure fallback
  for _ in List.range (initCmdCount + 1) do
    let start := cur
    match ← applyReexportCleanup baseEnv fileName cur protectedRoots
        (some curElab) (some curCmds) with
    | .ok (next, plan, elabRes) =>
      for nm in plan.skippedProtected do
        let msg := s!"'{fileName}': skipped protected reexport '{nm}'"
        diags := mkDiag "local-reexport: " msg :: diags
      if next != cur then
        cur := next; curElab := elabRes; curCmds ← reparse cur curCmds
        edits := edits + plan.deleted.length
        for cs in plan.rewritten do
          rewrittenNames := rewrittenNames.insert cs.callerName.toString
    | .error e => return .error s!"reexport cleanup failed on '{fileName}': {e}"
    match ← applyAliasCleanupCore baseEnv fileName cur protectedRoots
        (some curElab) (some curCmds) with
    | .ok (next, resList, elabRes, aliasDiags) =>
      diags := aliasDiags.reverse ++ diags
      if next != cur then
        cur := next; curElab := elabRes; curCmds ← reparse cur curCmds
        let applied := resList.filter (fun r => r.outcome != .failClosedIndexedInduction)
        edits := edits + applied.length
        for r in applied do
          rewrittenNames := rewrittenNames.insert r.spec.declName.toString
    | .error e => return .error s!"alias cleanup failed on '{fileName}': {e}"
    match ← applyScalarIfChainLowering baseEnv fileName cur protectedRoots 3
        (some curElab) (some curCmds) with
    | .ok (next, cands, elabRes) =>
      if next != cur then
        cur := next; curElab := elabRes; curCmds ← reparse cur curCmds
        edits := edits + cands.length
        for c in cands do
          rewrittenNames := rewrittenNames.insert c.declName.toString
    | .error e => return .error s!"scalar if-chain lowering failed on '{fileName}': {e}"
    if runHoist then
      match ← applyHoistPass baseEnv moduleName fileName cur protectedRoots availableMods []
          (some curElab) (some curCmds) externallyUnfoldedDefs with
      | .ok (next, rep, elabRes) =>
        for c in rep.skippedCollisions do
          let msg := s!"'{fileName}': skipped hoist name collision '{c.raw}'"
          diags := mkDiag "hoist: " msg :: diags
        if rep.skippedNoStem.val > 0 then
          let n := rep.skippedNoStem.val
          let msg := s!"'{fileName}': skipped {n} candidate(s) with no shared stem"
          diags := mkDiag "hoist: " msg :: diags
        if rep.skippedNonShrinking.val > 0 then
          let n := rep.skippedNonShrinking.val
          let msg := s!"'{fileName}': skipped {n} non-shrinking candidate(s)"
          diags := mkDiag "hoist: " msg :: diags
        if rep.skippedOverlap.val > 0 then
          let n := rep.skippedOverlap.val
          let msg := s!"'{fileName}': skipped {n} overlapping candidate(s)"
          diags := mkDiag "hoist: " msg :: diags
        for err in rep.skippedErrors do
          diags := mkDiag "hoist: " s!"'{fileName}': {err.raw}" :: diags
        if next != cur then
          cur := next; curElab := elabRes; curCmds ← reparse cur curCmds
          edits := edits + rep.accepted.length
          for plan in rep.accepted do
            for edit in plan.memberEdits do
              rewrittenNames := rewrittenNames.insert edit.member.declName.raw
      | .error e => return .error s!"hoist pass failed on '{fileName}': {e}"
    if cur == start then
      break
  return .ok (cur, FiniteCount.saturate edits, curElab, curCmds,
    rewrittenNames, diags.reverse.eraseDups)

/-- Parse a module's current source bytes against a cached `Environment` loader. -/
private def parseModWithCache (searchPath : Lean.SearchPath)
    (envCache : IO.Ref (Std.HashMap String Environment))
    (modName relPath : String) (imports : Array Lean.Import) (sb : SourceBytes) :
    IO (Option (List ParsedCommand)) := do
  let cached? := (← envCache.get)[modName]?
  let env? ←
    match cached? with
    | some e => pure (some e)
    | none =>
      match ← preloadEnvWithParsers searchPath imports with
      | .ok e =>
        envCache.modify (fun m => m.insert modName e)
        pure (some e)
      | .error _ => pure none
  match env? with
  | none => return none
  | some env =>
    match ← parseCommandsWithSpans env relPath sb with
    | .ok (_, cs) => return some cs
    | .error _    => return none

/-- Repo-level cross-module pass executed BEFORE per-module workers when `modSel == .allModules`:
    1. Non-protected exact `duplicateTheoremStatement` deduplication (same-module earlier or
       strictly transitively imported non-`private`, α-equal types & matching `levelParams`,
       redirecting callers or failing closed).
    2. Cross-module exact `duplicateDefinition` deduplication/hoisting (Case 1 direct upstream
       member module `M_up`; Case 2 shared imported local ancestor `M_host`; Case 3 fail closed).
    3. Cross-module Channel A near-miss / Stitch hoisting into a DAG-verified shared local
       ancestor `M_host` (collision-free stem name, zero `_1` suffixes).
    Returns modified `(filePath, newBytes)` pairs; caller runs `lake build` + `Certificate` and
    rolls back atomically on any failure. -/
def applyCrossModuleDedupeAndHoistPass
    (searchPath : Lean.SearchPath)
    (preEnv : Environment)
    (checkedModules : List NonEmptyText)
    (importDag : Std.HashMap String (List String))
    (metaMap : Std.HashMap String (String × System.FilePath × Array Lean.Import × ByteArray))
    (roots : List ProtectedRoot)
    (protectedClosureNames : List Name)
    (dedupeRep : DedupeReport) :
    IO (List (System.FilePath × ByteArray) × List NonEmptyText) := do
  if dedupeRep.exactTheoremClones.isEmpty &&
     dedupeRep.exactDefClones.isEmpty &&
     dedupeRep.nearMissClusters.isEmpty &&
     dedupeRep.stitchAbstractions.isEmpty then
    return ([], [])
  let envCache ← IO.mkRef ({} : Std.HashMap String Environment)
  let bufRef ← IO.mkRef ({} : Std.HashMap String SourceBytes)
  let cmdsRef ← IO.mkRef ({} : Std.HashMap String (List ParsedCommand))
  let patchRef ← IO.mkRef ({} : Std.HashMap String (List RawSpanPatch))
  let mut usedHoistNames : Std.HashMap String (List String) := {}
  -- Helper IO closures for lazy per-module parsing & patching.
  let ensureParsed (modName : String) : IO (Option (SourceBytes × List ParsedCommand)) := do
    match metaMap[modName]? with
    | none => return none
    | some (relPath, _, imports, origBytes) =>
      let sb ←
        match (← bufRef.get)[modName]? with
        | some s => pure s
        | none =>
          match SourceBytes.parse origBytes with
          | .ok s =>
            bufRef.modify (fun m => m.insert modName s)
            pure s
          | .error _ => return none
      match (← cmdsRef.get)[modName]? with
      | some cs => return some (sb, cs)
      | none =>
        match ← parseModWithCache searchPath envCache modName relPath imports sb with
        | none => return none
        | some cs =>
          cmdsRef.modify (fun m => m.insert modName cs)
          return some (sb, cs)
  let addPatches (modName : String) (ps : List RawSpanPatch) : IO Unit := do
    if !ps.isEmpty then
      patchRef.modify fun m =>
        let prev := match m[modName]? with | some xs => xs | none => []
        m.insert modName (prev ++ ps)
  let baseElabRef ← IO.mkRef ({} : Std.HashMap String ElabCandidateResult)
  let hostHoistAllowed (hostMod : String) (hostSrc : SourceBytes) (patch : RawSpanPatch) :
      IO Bool := do
    let envMap ← envCache.get
    match metaMap[hostMod]?, envMap[hostMod]? with
    | some (hostRel, _, _, _), some hostEnv =>
      let baseMap ← baseElabRef.get
      let baseElab ←
        match baseMap[hostMod]? with
        | some e => pure e
        | none =>
          let e ← elaborateCandidate hostEnv hostRel hostSrc {} 200000 false
          baseElabRef.modify fun m => m.insert hostMod e
          pure e
      if !baseElab.isAccepted then return false
      match applyCommandPatches hostSrc [patch] with
      | .error _ => return false
      | .ok candSrc =>
        let candElab ← elaborateCandidate hostEnv hostRel candSrc {} 200000 false
        let hostRoots := roots.filter fun r => (baseElab.postEnv.find? r.name).isSome
        return verifyAdapterFreeCandidate baseElab candElab hostRoots
    | _, _ => return false
  -- Sub-pass A: Non-protected exact `duplicateTheoremStatement` deduplication.
  if !dedupeRep.exactTheoremClones.isEmpty then
    let mut sameModOrder : Std.HashMap String (List Name) := {}
    let mut thmMods : List String := []
    for g in dedupeRep.exactTheoremClones do
      for m in g.members do
        if !thmMods.contains m.moduleName.raw then
          thmMods := m.moduleName.raw :: thmMods
    for mn in thmMods do
      match ← ensureParsed mn with
      | none => pure ()
      | some (_, cs) =>
        let ord := (collectCommandsWithNamespace cs).map (·.2.2)
        sameModOrder := sameModOrder.insert mn ord
    let plan := planDupTheoremDeletions preEnv dedupeRep.exactTheoremClones
      roots protectedClosureNames (transitiveImports importDag) sameModOrder
    for d in plan.deletions do
      let refMods := findReferencingModules preEnv checkedModules d.dupKernel
      let dupMod := d.dupMember.moduleName.raw
      let canonMod := d.canonMember.moduleName.raw
      let allRefsEditable := refMods.all fun rm =>
        metaMap.contains rm &&
        (rm == dupMod || (transitiveImports importDag rm).contains canonMod)
      if allRefsEditable then
        match ← ensureParsed dupMod with
        | none => pure ()
        | some (dupSrc, dupCmds) =>
          match findDeclCommandByUserName? dupCmds d.dupMember.declName.raw with
          | none => pure ()
          | some (dupCmd, _, dupFullNm) =>
            let delPatch := expandCommandDeletePatch dupSrc dupCmd
            let intraRedirects := collectRedirectIdentPatches dupSrc dupCmds
              d.dupKernel d.canonCallTxt.raw true [d.dupKernel, dupFullNm]
            -- Verify every external referencing module can be parsed cleanly before committing.
            let mut extOk := true
            let mut extBatch : List (String × List RawSpanPatch) := []
            for rm in refMods do
              if rm != dupMod then
                match ← ensureParsed rm with
                | none => extOk := false
                | some (rSrc, rCmds) =>
                  let rPatches := collectRedirectIdentPatches rSrc rCmds
                    d.dupKernel d.canonCallTxt.raw false []
                  extBatch := (rm, rPatches) :: extBatch
            if extOk then
              addPatches dupMod (delPatch :: intraRedirects)
              for (rm, rps) in extBatch do
                addPatches rm rps
  -- Sub-pass B: Cross-module exact `duplicateDefinition` deduplication / hoisting.
  for g in dedupeRep.exactDefClones do
    let uniqMembers := g.members.eraseDups
    if uniqMembers.all (fun m => !isMemberProtected roots protectedClosureNames m) then
      let memberMods := (uniqMembers.map (·.moduleName)).eraseDups
      if memberMods.length ≥ 2 then
        match resolveCrossModuleHoistTarget memberMods importDag with
        | none => pure ()
        | some hostModNe =>
          let hostMod := hostModNe.raw
          let sortedMembers := uniqMembers.mergeSort cloneMemberLe
          if memberMods.any (fun m => m.raw == hostMod) then
            -- Case 1: direct upstream member module `M_up`.
            match sortedMembers.find? (fun m => m.moduleName.raw == hostMod) with
            | none => pure ()
            | some canonMem =>
              match findDefKernelName? preEnv hostMod canonMem.declName.raw, ← ensureParsed hostMod with
              | some canonKn, some (hostSrc, hostCmds) =>
                match findDeclCommandByUserName? hostCmds canonMem.declName.raw, preEnv.find? canonKn with
                | some (canonCmd, _, canonFullNm), some (.defnInfo canonDv) =>
                  let stripPatch? :=
                    if isPrivateDeclSyntax canonCmd.stx then
                      stripPrivateModifierPatch? hostSrc canonCmd
                    else none
                  let canonCallStr := renderQualifiedPublicCall canonFullNm
                  let mut okAll := true
                  let mut pending : List (String × List RawSpanPatch) := []
                  for dm in sortedMembers do
                    if dm.moduleName.raw != hostMod then
                      match findDefKernelName? preEnv dm.moduleName.raw dm.declName.raw,
                            ← ensureParsed dm.moduleName.raw with
                      | some dKn, some (dSrc, dCmds) =>
                        match findDeclCommandByUserName? dCmds dm.declName.raw, preEnv.find? dKn with
                        | some (dCmd, _, dFullNm), some (.defnInfo dDv) =>
                          if !(dDv.levelParams == canonDv.levelParams && alphaEqExpr dDv.type canonDv.type) then
                            okAll := false
                          else if isPrivateDeclSyntax dCmd.stx then
                            let delP := expandCommandDeletePatch dSrc dCmd
                            let redP := collectRedirectIdentPatches dSrc dCmds dKn canonCallStr true [dKn, dFullNm]
                            pending := (dm.moduleName.raw, delP :: redP) :: pending
                          else
                            match commandSigAndVal? dCmd.stx with
                            | none => okAll := false
                            | some (sig, val) =>
                              match declValSimpleRhs? val with
                              | none => okAll := false
                              | some rhs =>
                                match mkExactAnchor? dSrc rhs with
                                | none => okAll := false
                                | some rhsAnc =>
                                  let (_, baseNames) := extractBinderParams dSrc sig
                                  let callTxt := renderDelegationCall (NonEmptyText.ofOr "fn" canonCallStr) baseNames
                                  match mkTextPatch? rhsAnc callTxt.raw with
                                  | none => okAll := false
                                  | some p => pending := (dm.moduleName.raw, [p]) :: pending
                        | _, _ => okAll := false
                      | _, _ => okAll := false
                  if okAll then
                    match stripPatch? with
                    | some sp => addPatches hostMod [sp]
                    | none    => pure ()
                    for (mn, ps) in pending do
                      addPatches mn ps
                | _, _ => pure ()
              | _, _ => pure ()
          else
            -- Case 2: shared imported local ancestor `M_host`.
            match sortedMembers.head? with
            | none => pure ()
            | some repMem =>
              match findDefKernelName? preEnv repMem.moduleName.raw repMem.declName.raw,
                    ← ensureParsed repMem.moduleName.raw,
                    ← ensureParsed hostMod with
              | some repKn, some (repSrc, repCmds), some (hostSrc, _) =>
                match findDeclCommandByUserName? repCmds repMem.declName.raw, preEnv.find? repKn with
                | some (repCmd, _, repFullNm), some (.defnInfo repDv) =>
                  match commandSigAndVal? repCmd.stx with
                  | none => pure ()
                  | some (repSig, repVal) =>
                    match declValSimpleRhs? repVal with
                    | none => pure ()
                    | some repRhs =>
                      let (baseBinders, baseNames) := extractBinderParams repSrc repSig
                      let retTyStr := extractTypeSpecText repSrc repSig
                      if !retTyStr.isEmpty then
                        let prevUsed := match usedHoistNames[hostMod]? with | some xs => xs | none => []
                        let existing :=
                          collectModuleDeclNames preEnv hostMod ++ prevUsed ++
                          (sortedMembers.flatMap fun m => collectModuleDeclNames preEnv m.moduleName.raw)
                        let dummySkel : LggSkeleton := {
                          channel := .compDef, nodes := #[], root := FiniteCount.zero, holes := []
                        }
                        match resolveHoistName (sortedMembers.map (·.declName.raw)) dummySkel existing with
                        | .named hoistNm =>
                          let bodyTxt := renameSelfIdentInBody repSrc repRhs repFullNm ("_root_." ++ hoistNm.raw)
                          let retTyNe := NonEmptyText.ofOr "Nat" retTyStr
                          let (helperDef, simpLem) :=
                            renderHoistedHelperAndLemmaWithVis false hoistNm baseBinders baseNames retTyNe
                              (NonEmptyText.ofOr "0" bodyTxt)
                          let hostInsertTxt := "\n" ++ helperDef.raw ++ "\n" ++ simpLem.raw ++ "\n"
                          match SourceBytes.parse hostInsertTxt.toUTF8,
                                mkRangeAnchor? hostSrc (NonEmptyText.ofLiteral "crossHoistInsert")
                                  hostSrc.raw.size hostSrc.raw.size with
                          | .ok hostBuf, some hostInsAnc =>
                            let callPrefix := "_root_." ++ hoistNm.raw
                            let mut okAll := true
                            let mut pending : List (String × List RawSpanPatch) := []
                            for dm in sortedMembers do
                              match findDefKernelName? preEnv dm.moduleName.raw dm.declName.raw,
                                    ← ensureParsed dm.moduleName.raw with
                              | some dKn, some (dSrc, dCmds) =>
                                match findDeclCommandByUserName? dCmds dm.declName.raw, preEnv.find? dKn with
                                | some (dCmd, _, dFullNm), some (.defnInfo dDv) =>
                                  if !(dDv.levelParams == repDv.levelParams && alphaEqExpr dDv.type repDv.type) then
                                    okAll := false
                                  else if isPrivateDeclSyntax dCmd.stx then
                                    let delP := expandCommandDeletePatch dSrc dCmd
                                    let redP := collectRedirectIdentPatches dSrc dCmds dKn callPrefix true [dKn, dFullNm]
                                    pending := (dm.moduleName.raw, delP :: redP) :: pending
                                  else
                                    match commandSigAndVal? dCmd.stx with
                                    | none => okAll := false
                                    | some (sig, val) =>
                                      match declValSimpleRhs? val with
                                      | none => okAll := false
                                      | some rhs =>
                                        match mkExactAnchor? dSrc rhs with
                                        | none => okAll := false
                                        | some rhsAnc =>
                                          let (_, dNames) := extractBinderParams dSrc sig
                                          let callTxt := renderDelegationCall (NonEmptyText.ofOr "fn" callPrefix) dNames
                                          match mkTextPatch? rhsAnc callTxt.raw with
                                          | none => okAll := false
                                          | some p => pending := (dm.moduleName.raw, [p]) :: pending
                                | _, _ => okAll := false
                              | _, _ => okAll := false
                            if okAll then
                              let hostPatch := RawSpanPatch.insert hostInsAnc hostBuf
                              if ← hostHoistAllowed hostMod hostSrc hostPatch then
                                let nextNames := hoistNm.raw :: prevUsed
                                usedHoistNames := usedHoistNames.insert hostMod nextNames
                                addPatches hostMod [hostPatch]
                                for (mn, ps) in pending do
                                  addPatches mn ps
                          | _, _ => pure ()
                        | _ => pure ()
                | _, _ => pure ()
              | _, _, _ => pure ()
  -- Sub-pass C: Cross-module Channel A near-miss / Stitch hoisting into a shared local ancestor.
  let crossClusters :=
    (selectNonOverlappingClusters
      (collectHoistSourceClusters dedupeRep.nearMissClusters dedupeRep.stitchAbstractions)).val
  for sc in crossClusters do
    let members := sc.members
    let memberMods := sc.memberModules
    if memberMods.length ≥ 2 &&
       members.all (fun m => !isMemberProtected roots protectedClosureNames m) then
      match resolveCrossModuleHoistTarget memberMods importDag with
      | none => pure ()
      | some hostModNe =>
        let hostMod := hostModNe.raw
        if !memberMods.any (fun m => m.raw == hostMod) then
          -- Gather member syntax rows across their owning modules.
          let mut rows : List (CloneMember × SourceBytes × ParsedCommand × Lean.Syntax × Lean.Syntax) := []
          let mut allFound := true
          for m in members do
            match ← ensureParsed m.moduleName.raw with
            | none => allFound := false
            | some (mSrc, mCmds) =>
              match findDeclCommandByUserName? mCmds m.declName.raw with
              | none => allFound := false
              | some (cmd, _, _) =>
                match commandSigAndVal? cmd.stx with
                | none => allFound := false
                | some (sig, val) =>
                  match declValSimpleRhs? val with
                  | none => allFound := false
                  | some rhs => rows := rows ++ [(m, mSrc, cmd, sig, rhs)]
          if allFound && rows.length ≥ 2 then
            match rows, ← ensureParsed hostMod with
            | (firstMem, firstSrc, firstCmd, firstSig, _) :: _, some (hostSrc, _) =>
              let pairs := rows.map fun (_, ms, _, sig, rhs) => (ms, rhs, extractTypeSpecSyntax? sig)
              match extractAstTemplateMulti pairs with
              | .error _ => pure ()
              | .ok auRes =>
                let (baseBinders, baseNames) := extractBinderParams firstSrc firstSig
                let retTyStr := auRes.templateRetTyText.raw
                if !retTyStr.isEmpty then
                  let prevUsed := match usedHoistNames[hostMod]? with | some xs => xs | none => []
                  let existing :=
                    collectModuleDeclNames preEnv hostMod ++ prevUsed ++
                    (members.flatMap fun m => collectModuleDeclNames preEnv m.moduleName.raw)
                  match resolvePolyHoistName (members.map (·.declName.raw)) sc.skeleton existing with
                  | .named hoistNm =>
                    -- Infer hole types against the first member's cached environment & lexical scope.
                    let probeEnv? := (← envCache.get)[firstMem.moduleName.raw]?
                    let firstCmds := match (← cmdsRef.get)[firstMem.moduleName.raw]? with | some cs => cs | none => []
                    let (enclosingNs, openHeader, closeFooter) :=
                      activeScopeHeader firstSrc firstCmds firstCmd.anchor.span.startByte.val
                    match probeEnv? with
                    | none => pure ()
                    | some probeEnv =>
                      let mut holeBinders : List NonEmptyText := []
                      let mut holeParamNames : List NonEmptyText := []
                      let mut typesOk := true
                      for h in auRes.holes do
                        match h.argTexts with
                        | [] => typesOk := false
                        | firstArg :: _ =>
                          match ← inferHoleTypeText probeEnv enclosingNs openHeader closeFooter baseBinders firstArg.raw with
                          | .error _ => typesOk := false
                          | .ok tyTxt =>
                            holeBinders := holeBinders ++ [NonEmptyText.ofOr "(p : Nat)" s!"({h.paramName.raw} : {tyTxt})"]
                            holeParamNames := holeParamNames ++ [h.paramName]
                      if typesOk then
                        let allBinders := baseBinders ++ holeBinders
                        let allParamNames := baseNames ++ holeParamNames
                        let retTyNe := NonEmptyText.ofOr "Nat" retTyStr
                        let (helperDef, simpLem) :=
                          renderHoistedHelperAndLemmaWithVis false hoistNm allBinders allParamNames retTyNe auRes.templateBodyText
                        let hostInsertTxt := "\n" ++ helperDef.raw ++ "\n" ++ simpLem.raw ++ "\n"
                        match SourceBytes.parse hostInsertTxt.toUTF8,
                              mkRangeAnchor? hostSrc (NonEmptyText.ofLiteral "crossHoistInsert")
                                hostSrc.raw.size hostSrc.raw.size with
                        | .ok hostBuf, some hostInsAnc =>
                          let callPrefix := "_root_." ++ hoistNm.raw
                          let mut okAll := true
                          let mut pending : List (String × List RawSpanPatch) := []
                          for ((m, mSrc, _, _, rhs), idx) in rows.zipIdx do
                            match mkExactAnchor? mSrc rhs with
                            | none => okAll := false
                            | some rhsAnc =>
                              let holeArgs := auRes.holes.filterMap fun h => h.argTexts[idx]?
                              let callTxt := renderDelegationCall (NonEmptyText.ofOr "fn" callPrefix) (baseNames ++ holeArgs)
                              match mkTextPatch? rhsAnc callTxt.raw with
                              | none => okAll := false
                              | some p => pending := (m.moduleName.raw, [p]) :: pending
                          if okAll then
                            let hostPatch := RawSpanPatch.insert hostInsAnc hostBuf
                            if ← hostHoistAllowed hostMod hostSrc hostPatch then
                              let nextNames := hoistNm.raw :: prevUsed
                              usedHoistNames := usedHoistNames.insert hostMod nextNames
                              addPatches hostMod [hostPatch]
                              for (mn, ps) in pending do
                                addPatches mn ps
                        | _, _ => pure ()
                  | _ => pure ()
            | _, _ => pure ()
  -- Apply disjoint patches per modified module.
  let finalPatchMap ← patchRef.get
  let finalBufMap ← bufRef.get
  let mut out : List (System.FilePath × ByteArray) := []
  let mut diags : List NonEmptyText := []
  for (modName, ps) in finalPatchMap.toList do
    if !ps.isEmpty then
      match metaMap[modName]?, finalBufMap[modName]? with
      | some (_, fp, _, origBytes), some sb =>
        match applyCommandPatches sb ps with
        | .ok patched =>
          if patched.raw != origBytes then
            out := (fp, patched.raw) :: out
        | .error e =>
          let msg := s!"'{modName}': cross-module patch failed: {e}"
          diags := mkDiag "cross-hoist: " msg :: diags
      | _, _ => pure ()
  return (out, diags.reverse)

end AspergillusV2Shell.TemperLocalHoistOps
