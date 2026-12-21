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
import AspergillusV2Shell.TemperOps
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
    `Certificate` verification fails.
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
open AspergillusV2Shell.TemperOps

/-- When stripping no-op `subst`/`clear`/`rw [hv]` tactics leaves a broken subgoal (or an empty
    `by` block), probe the fixed deterministic fallback sequence (`rfl`, `simp`, `omega`, `grind`,
    `aesop`) against `preSrc` together with the non-tactic alias patches. -/
private def tryAliasFallbackTactics (baseEnv : Environment) (fileName : String)
    (origElabEnv : Environment) (preSrc : SourceBytes) (plan : AliasPlanResult)
    (protectedRoots : List ProtectedRoot) : IO (Option (SourceBytes × ElabCandidateResult)) := do
  let parsed ← parseCommandsWithSpans baseEnv fileName preSrc
  match parsed with
  | .error _ => return none
  | .ok (_, cmds) =>
    match cmds.find? (fun c =>
      match commandDeclName? c.stx with
      | some nm => nameMatches nm plan.spec.declName
      | none    => false) with
    | none => return none
    | some cmd =>
      match commandSigAndVal? cmd.stx with
      | none => return none
      | some (_, val) =>
        match declValSimpleRhs? val with
        | none => return none
        | some rhs =>
          match mkExactAnchor? preSrc rhs with
          | none => return none
          | some rhsAnchor =>
            let rhsStart := rhsAnchor.span.startByte.val
            let rhsEnd := rhsAnchor.span.endByte.val
            -- Keep only alias patches outside the replaced `by ...` RHS (binders, sig substs, callers).
            let outsidePatches := plan.patches.patches.filter fun p =>
              p.anchor.span.endByte.val ≤ rhsStart || rhsEnd ≤ p.anchor.span.startByte.val
            for step in TacticFallbackStep.all do
              let replacement := s!"by {step.render.raw}"
              match mkTextPatch? rhsAnchor replacement with
              | none => pure ()
              | some p =>
                match applyCommandPatches preSrc (p :: outsidePatches) with
                | .error _ => pure ()
                | .ok patched =>
                  let res ← elaborateCandidate baseEnv fileName patched {} 5000 false
                  if verifyCandidateResult origElabEnv res protectedRoots then
                    return some (patched, res)
            return none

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
  if verifyCandidateResult baseElab.postEnv candElab protectedRoots then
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

/-- Apply `Temper.Local` Cleanup 2 (`aliasHypothesis` elimination, zero `Eq.ndrec` adapters)
    across a Lean source buffer in deterministic order. Genuine `v`-indexed inductions fail
    closed untouched; locally broken subgoals probe `TacticFallbackStep.all` (`rfl`, `simp`,
    `omega`, `grind`, `aesop`) before rolling back. -/
def applyAliasCleanup (baseEnv : Environment) (fileName : String) (src : SourceBytes)
    (protectedRoots : List ProtectedRoot)
    (preElab? : Option ElabCandidateResult := none)
    (preCmds? : Option (List ParsedCommand) := none) :
    IO (Except String (SourceBytes × List AliasPlanResult × ElabCandidateResult)) := do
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
        | .error _ => pure ()
        | .ok plan =>
          match plan.outcome with
          | .failClosedIndexedInduction =>
            results := plan :: results
          | .deleteUnused | .substituteUsed =>
            if plan.patches.patches.isEmpty then
              pure ()
            else
              match applyDisjointPatchesSourceChecked curSrc plan.patches with
              | .error _ => pure ()
                | .ok spliced =>
                  let candElab ← elaborateCandidate baseEnv fileName spliced {} 5000 false
                  if verifyCandidateResult origElab.postEnv candElab protectedRoots then
                    curSrc := spliced
                    curElab := candElab
                    results := plan :: results
                    match ← parseCommandsWithSpans baseEnv fileName curSrc with
                    | .ok (_, nextCmds) => curCmds := nextCmds
                    | .error _          => pure ()
                  else if candElab.errors.length ≤ 1 then
                    match ← tryAliasFallbackTactics baseEnv fileName origElab.postEnv curSrc
                        plan protectedRoots with
                    | some (fixedSrc, fixedElab) =>
                      curSrc := fixedSrc
                      curElab := fixedElab
                      results := plan :: results
                      match ← parseCommandsWithSpans baseEnv fileName curSrc with
                      | .ok (_, nextCmds) => curCmds := nextCmds
                      | .error _          => pure ()
                    | none =>
                      -- Roll back this alias candidate cleanly.
                      pure ()
                  else
                    -- Multiple errors (e.g. broken callers outside this command): roll back immediately.
                    pure ()
  return .ok (curSrc, results.reverse, curElab)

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
  if verifyCandidateResult baseElab.postEnv candElab protectedRoots then
    return .ok (spliced, cands, candElab)
  else
    return .ok (src, [], baseElab)

/-- Infer the Lean type of a candidate hole argument expression by elaborating a helper probe
    against `baseEnv` / `postEnv` using the declaring member's parameter binders. -/
private def inferHoleTypeText (env : Environment) (paramBinders : List NonEmptyText)
    (argText : String) : IO (Option String) := do
  let bindersStr := String.intercalate " " (paramBinders.map (·.raw))
  let probeName := `_aspHoistTypeProbe
  let probeSrc :=
    if bindersStr.isEmpty then s!"def {probeName} := {argText}\n"
    else s!"def {probeName} {bindersStr} := {argText}\n"
  let ic := Lean.Parser.mkInputContext probeSrc "<hoist-type-probe>"
  let cmdState := Elab.Command.mkState env {} {}
  match ← (Elab.IO.processCommands ic {} cmdState).toBaseIO with
  | .error _ => return none
  | .ok st =>
    if st.commandState.messages.hasErrors then return none
    match st.commandState.env.find? probeName with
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
      | .ok s    => return if s.trimAscii.toString.isEmpty then none else some s.trimAscii.toString
      | .error _ => return none
    | _ => return none

/-- Run `Temper.Hoist` over Channel A `MdlCluster`s discovered in `src` via `Dedupe.AntiUnify`:
    - Derives clean longest-shared-stem names (refusing collisions with zero `_1`/`_2` suffixes).
    - Emits `private def <stem> ...` + `@[simp] private theorem <stem>_eq ... := rfl`.
    - Rewrites member bodies to delegate to `<stem>`.
    - Gates acceptance on simultaneous strict reduction of BOTH `DedupeIR` DAG nodes AND CST
      syntax nodes, plus in-process elaboration, kernel replay, and `Certificate`. -/
def applyHoistPass (baseEnv : Environment) (moduleName : NonEmptyText) (fileName : String)
    (src : SourceBytes) (protectedRoots : List ProtectedRoot)
    (availableMods : List NonEmptyText := []) (extraExistingNames : List String := [])
    (preElab? : Option ElabCandidateResult := none)
    (preCmds? : Option (List ParsedCommand) := none) :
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
      skippedNonShrinking := FiniteCount.zero, skippedOverlap := FiniteCount.zero
    }, baseElab)
  let auReport := analyzeNearMissClones targets
  let srcClusters : List HoistSourceCluster := auReport.clusters.map .antiUnify
  let selectedClusters := (selectNonOverlappingClusters srcClusters).val
  let existingDecls :=
    extraExistingNames ++
    (cmds.filterMap fun c => (commandDeclName? c.stx).map (·.toString)) ++
    (baseElab.newConstants.toList.map fun (n, _) => (userName n).toString)
  let effAvailMods := if availableMods.isEmpty then [moduleName] else availableMods
  -- Assemble validated `HoistClusterInput`s for clusters whose members reside in this file.
  let mut clusterInputs : List HoistClusterInput := []
  let mut earlyCollisions : List NonEmptyText := []
  let mut earlyNoStem : Nat := 0
  let mut nextId : Nat := 0
  for sc in selectedClusters do
    match sc with
    | .stitch _ => pure ()
    | .antiUnify cl =>
      let members := cl.instances.map (·.member)
      let memberCmds : Option (List (CloneMember × ParsedCommand × Lean.Syntax × Lean.Syntax)) :=
        members.mapM fun m =>
          match cmds.find? (fun c =>
            match commandDeclName? c.stx with
            | some nm => nameMatches nm (Name.mkSimple m.declName.raw)
            | none    => false) with
          | none => none
          | some cmd =>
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
          match antiUnifyCstBodies src rhss with
          | none => pure ()
          | some auRes =>
            let (baseBinders, baseNames) := extractBinderParams src firstSig
            let retTyStr :=
              match sigTypeSpec? firstSig with
              | some ts =>
                match ts with
                | .node _ `Lean.Parser.Term.typeSpec args =>
                  match args[1]? with
                  | some tyStx => syntaxText src tyStx
                  | none       => ""
                | _ => ""
              | none => ""
            if retTyStr.isEmpty then pure ()
            else
              -- Infer each hole parameter's Lean type against `baseElab.postEnv`.
              let mut holeBinders : List NonEmptyText := []
              let mut holeParamNames : List NonEmptyText := []
              let mut typesOk := true
              for h in auRes.holes do
                match h.argTexts with
                | [] => typesOk := false
                | firstArg :: _ =>
                  match ← inferHoleTypeText baseElab.postEnv baseBinders firstArg.raw with
                  | none => typesOk := false
                  | some tyTxt =>
                    holeBinders := holeBinders ++ [NonEmptyText.ofOr "(p : Nat)" s!"({h.paramName.raw} : {tyTxt})"]
                    holeParamNames := holeParamNames ++ [h.paramName]
              if !typesOk then pure ()
              else
                let mNames := members.map (·.declName.raw)
                -- Determine candidate helper name; skip immediately on collision or missing stem.
                match resolveHoistName mNames cl.skeleton existingDecls with
                | .skippedNoStem =>
                  earlyNoStem := earlyNoStem + 1
                | .skippedCollision cand =>
                  earlyCollisions := cand :: earlyCollisions
                | .named previewName =>
                let allBinders := baseBinders ++ holeBinders
                let allParamNames := baseNames ++ holeParamNames
                let retTyNe := NonEmptyText.ofOr "Nat" retTyStr
                let (helperDefTxt, simpLemmaTxt) :=
                  renderHoistedHelperAndLemma previewName allBinders allParamNames retTyNe auRes.templateText
                let helperBuf? := SourceBytes.parse helperDefTxt.raw.toUTF8
                let simpBuf? := SourceBytes.parse simpLemmaTxt.raw.toUTF8
                match helperBuf?, simpBuf? with
                | .ok helperBuf, .ok simpBuf =>
                  -- Insert helper immediately before the earliest cluster member command.
                  let minStart := mRows.foldl (init := firstCmd.anchor.span.startByte.val) fun acc (_, c, _, _) =>
                    min acc c.anchor.span.startByte.val
                  match mkRangeAnchor? src (NonEmptyText.ofLiteral "hoistInsert") minStart minStart with
                  | none => pure ()
                  | some insAnc =>
                    -- Build member delegation edits.
                    let memberEdits : List HoistMemberEdit :=
                      mRows.zipIdx.filterMap fun ((m, _, _, rhs), idx) =>
                        match mkExactAnchor? src rhs with
                        | none => none
                        | some rhsAnc =>
                          let holeArgs := auRes.holes.filterMap fun h => h.argTexts[idx]?
                          let callTxt := renderDelegationCall previewName (baseNames ++ holeArgs)
                          match SourceBytes.parse callTxt.raw.toUTF8 with
                          | .error _ => none
                          | .ok callBuf =>
                            some {
                              member      := m
                              modulePath  := NonEmptyText.ofOr "file" fileName
                              anchor      := rhsAnc
                              replacement := callBuf
                            }
                    -- Measure real BEFORE DAG & CST nodes.
                    let beforeCst := rhss.foldl (fun acc r => acc + countCstNodes r) 0
                    let beforeDag := mRows.foldl (init := 0) fun acc (m, _, _, _) =>
                      match baseElab.postEnv.find? (Name.mkSimple m.declName.raw) with
                      | some (.defnInfo dv) =>
                        acc + (irRootDagNodes (lowerCompDefParametric baseElab.postEnv [] (Name.mkSimple m.declName.raw) dv)).val
                      | _ => acc
                    -- Trial-elaborate candidate to measure real AFTER DAG & CST nodes!
                    let combinedBytes := helperBuf.raw ++ "\n".toUTF8 ++ simpBuf.raw ++ "\n".toUTF8
                    match SourceBytes.parse combinedBytes with
                    | .error _ => pure ()
                    | .ok helperCombined =>
                      let trialPatches :=
                        RawSpanPatch.insert insAnc helperCombined ::
                        memberEdits.map fun me => { anchor := me.anchor, replacement := me.replacement }
                      match applyCommandPatches src trialPatches with
                      | .error _ => pure ()
                      | .ok trialSrc =>
                        let trialHbCap := Nat.min 200000 (Nat.max 5000 ((baseElab.heartbeats.val * 150) / 100 + 5000))
                        let trialElab ← elaborateCandidate baseEnv fileName trialSrc {} trialHbCap false
                        if verifyCandidateResult baseElab.postEnv trialElab protectedRoots then
                          let afterCst :=
                            match ← parseCommandsWithSpans baseEnv fileName trialSrc with
                            | .error _ => beforeCst
                            | .ok (_, tCmds) =>
                              let names := previewName.raw :: mNames
                              tCmds.foldl (init := 0) fun acc tc =>
                                match commandDeclName? tc.stx with
                                | some nm =>
                                  if names.any (fun wn => nameMatches nm (Name.mkSimple wn)) then
                                    match commandSigAndVal? tc.stx with
                                    | some (_, val) =>
                                      match declValSimpleRhs? val with
                                      | some r => acc + countCstNodes r
                                      | none   => acc
                                    | none => acc
                                  else acc
                                | none => acc
                          let afterDag :=
                            let names := previewName.raw :: mNames
                            names.foldl (init := 0) fun acc wn =>
                              match trialElab.postEnv.find? (Name.mkSimple wn) with
                              | some (.defnInfo dv) =>
                                acc + (irRootDagNodes (lowerCompDefParametric trialElab.postEnv [] (Name.mkSimple wn) dv)).val
                              | _ => acc
                          clusterInputs := {
                            clusterId       := FiniteCount.saturate nextId
                            members         := members
                            skeleton        := cl.skeleton
                            availableMods   := effAvailMods
                            helperDefSource := helperBuf
                            simpLemmaSource := simpBuf
                            helperAnchor    := insAnc
                            memberEdits     := memberEdits
                            before          := { dagNodes := FiniteCount.saturate beforeDag, cstNodes := FiniteCount.saturate beforeCst }
                            after           := { dagNodes := FiniteCount.saturate afterDag, cstNodes := FiniteCount.saturate afterCst }
                          } :: clusterInputs
                          nextId := nextId + 1
                        else pure ()
                | _, _ => pure ()
  let rawReport := planHoistBatch clusterInputs.reverse existingDecls
  let report : HoistSelectionReport := {
    accepted            := rawReport.accepted
    skippedCollisions   := earlyCollisions.reverse ++ rawReport.skippedCollisions
    skippedNoStem       := FiniteCount.saturate (earlyNoStem + rawReport.skippedNoStem.val)
    skippedNonShrinking := rawReport.skippedNonShrinking
    skippedOverlap      := rawReport.skippedOverlap
  }
  match report.accepted with
  | [] => return .ok (src, report, baseElab)
  | plan :: _ =>
    match planHoistIntraFilePatches plan with
    | .error e => return .error e
    | .ok dp =>
      match applyDisjointPatchesSourceChecked src dp with
      | .error e => return .error e
      | .ok finalSrc =>
        let finalElab ← elaborateCandidate baseEnv fileName finalSrc {} 200000 false
        if verifyCandidateResult baseElab.postEnv finalElab protectedRoots then
          return .ok (finalSrc, report, finalElab)
        else
          let emptyRep : HoistSelectionReport := {
            accepted            := []
            skippedCollisions   := report.skippedCollisions
            skippedNoStem       := report.skippedNoStem
            skippedNonShrinking := report.skippedNonShrinking
            skippedOverlap      := report.skippedOverlap
          }
          return .ok (src, emptyRep, baseElab)

/-- Run `Temper.Local` (`reexport` → `alias` → `scalarIfChain`) and `Temper.Hoist` to a bounded
    deterministic fixpoint, reusing the already-elaborated `ElabCandidateResult` and parsed
    commands across sub-passes and stopping as soon as a pass produces byte-identical output. -/
def applyLocalAndHoistFixpoint (baseEnv : Environment) (moduleName : NonEmptyText)
    (fileName : String) (src : SourceBytes) (protectedRoots : List ProtectedRoot)
    (availableMods : List NonEmptyText := [])
    (runHoist : Bool := true)
    (preElab? : Option ElabCandidateResult := none)
    (preCmds? : Option (List ParsedCommand) := none) :
    IO (Except String (SourceBytes × FiniteCount × ElabCandidateResult × List ParsedCommand × Std.HashSet String)) := do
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
  let initCmdCount := curCmds.length
  let reparse := fun (sb : SourceBytes) (fallback : List ParsedCommand) => do
    match ← parseCommandsWithSpans baseEnv fileName sb with
    | .ok (_, cs) => pure cs
    | .error _    => pure fallback
  for _ in List.range (initCmdCount + 1) do
    let start := cur
    match ← applyReexportCleanup baseEnv fileName cur protectedRoots (some curElab) (some curCmds) with
    | .ok (next, plan, elabRes) =>
      if next != cur then
        cur := next; curElab := elabRes; curCmds ← reparse cur curCmds
        edits := edits + plan.deleted.length
        for cs in plan.rewritten do
          rewrittenNames := rewrittenNames.insert cs.callerName.toString
    | .error _ => pure ()
    match ← applyAliasCleanup baseEnv fileName cur protectedRoots (some curElab) (some curCmds) with
    | .ok (next, resList, elabRes) =>
      if next != cur then
        cur := next; curElab := elabRes; curCmds ← reparse cur curCmds
        let applied := resList.filter (fun r => r.outcome != .failClosedIndexedInduction)
        edits := edits + applied.length
        for r in applied do
          rewrittenNames := rewrittenNames.insert r.spec.declName.toString
    | .error _ => pure ()
    match ← applyScalarIfChainLowering baseEnv fileName cur protectedRoots 3 (some curElab) (some curCmds) with
    | .ok (next, cands, elabRes) =>
      if next != cur then
        cur := next; curElab := elabRes; curCmds ← reparse cur curCmds
        edits := edits + cands.length
        for c in cands do
          rewrittenNames := rewrittenNames.insert c.declName.toString
    | .error _ => pure ()
    if runHoist then
      match ← applyHoistPass baseEnv moduleName fileName cur protectedRoots availableMods [] (some curElab) (some curCmds) with
      | .ok (next, rep, elabRes) =>
        if next != cur then
          cur := next; curElab := elabRes; curCmds ← reparse cur curCmds
          edits := edits + rep.accepted.length
          for plan in rep.accepted do
            for edit in plan.memberEdits do
              rewrittenNames := rewrittenNames.insert edit.member.declName.raw
      | .error _ => pure ()
    if cur == start then
      break
  return .ok (cur, FiniteCount.saturate edits, curElab, curCmds, rewrittenNames)

end AspergillusV2Shell.TemperLocalHoistOps
