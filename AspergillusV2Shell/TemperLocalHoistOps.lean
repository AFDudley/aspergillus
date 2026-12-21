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

/-- Run `Temper.Hoist` over Channel A `MdlCluster`s and `StitchAbstraction`s discovered in `src`:
    - Derives clean longest-shared-stem names (refusing collisions with zero `_1`/`_2` suffixes).
    - Emits `private def <stem> ...` + `@[simp] private theorem <stem>_eq ... := rfl`.
    - Rewrites member bodies (or Stitch-matched shared compound subexpressions) to delegate to `<stem>`.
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
  let stitchReport := Stitch.analyzeStitchAbstractions (collectStitchItemsFromTargets targets)
  let srcClusters := collectHoistSourceClusters auReport.clusters stitchReport.abstractions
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
    let members := sc.members
    let isStitch := match sc with | .stitch _ => true | .antiUnify _ => false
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
        let retTyStr := extractTypeSpecText src firstSig
        let mNames := members.map (·.declName.raw)
        let minStart := mRows.foldl (init := firstCmd.anchor.span.startByte.val) fun acc (_, c, _, _) =>
          min acc c.anchor.span.startByte.val
        let beforeCst := rhss.foldl (fun acc r => acc + countCstNodes r) 0
        let beforeDag := mRows.foldl (init := 0) fun acc (m, _, _, _) =>
          match baseElab.postEnv.find? (Name.mkSimple m.declName.raw) with
          | some (.defnInfo dv) =>
            acc + (irRootDagNodes (lowerCompDefParametric baseElab.postEnv [] (Name.mkSimple m.declName.raw) dv)).val
          | _ => acc
        -- Try full-body lockstep CST anti-unification first (works for both AntiUnify and Stitch).
        let mut builtOne := false
        match antiUnifyCstBodies src rhss with
        | none => pure ()
        | some auRes =>
          if !retTyStr.isEmpty then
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
            if typesOk then
              match resolveHoistName mNames sc.skeleton existingDecls with
              | .skippedNoStem =>
                earlyNoStem := earlyNoStem + 1
                builtOne := true
              | .skippedCollision cand =>
                earlyCollisions := cand :: earlyCollisions
                builtOne := true
              | .named previewName =>
                let allBinders := baseBinders ++ holeBinders
                let allParamNames := baseNames ++ holeParamNames
                let retTyNe := NonEmptyText.ofOr "Nat" retTyStr
                let (helperDefTxt, simpLemmaTxt) :=
                  renderHoistedHelperAndLemma previewName allBinders allParamNames retTyNe auRes.templateText
                match SourceBytes.parse helperDefTxt.raw.toUTF8, SourceBytes.parse simpLemmaTxt.raw.toUTF8,
                      mkRangeAnchor? src (NonEmptyText.ofLiteral "hoistInsert") minStart minStart with
                | .ok helperBuf, .ok simpBuf, some insAnc =>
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
                          skeleton        := sc.skeleton
                          availableMods   := effAvailMods
                          helperDefSource := helperBuf
                          simpLemmaSource := simpBuf
                          helperAnchor    := insAnc
                          memberEdits     := memberEdits
                          before          := { dagNodes := FiniteCount.saturate beforeDag, cstNodes := FiniteCount.saturate beforeCst }
                          after           := { dagNodes := FiniteCount.saturate afterDag, cstNodes := FiniteCount.saturate afterCst }
                        } :: clusterInputs
                        nextId := nextId + 1
                        builtOne := true
                | _, _, _ => pure ()
        -- For Stitch abstractions where full-body outer shapes differ, hoist the shared compound
        -- subexpression directly into a helper + @[simp] lemma.
        if !builtOne && isStitch then
          match rhss, findCommonCstSubexpr? src rhss 5 with
          | r0 :: _, some (subTxt, subAncs) =>
            match findSubexprByText? src r0 subTxt.raw with
            | none => pure ()
            | some subStx =>
                let (usedBinders, usedNames) := filterBindersUsedInSubexpr baseBinders baseNames subStx
                match ← inferHoleTypeText baseElab.postEnv usedBinders subTxt.raw with
                | none => pure ()
                | some subTyTxt =>
                  match resolveHoistName mNames sc.skeleton existingDecls with
                  | .skippedNoStem =>
                    earlyNoStem := earlyNoStem + 1
                  | .skippedCollision cand =>
                    earlyCollisions := cand :: earlyCollisions
                  | .named previewName =>
                    let subTyNe := NonEmptyText.ofOr "Nat" subTyTxt
                    let (helperDefTxt, simpLemmaTxt) :=
                      renderHoistedHelperAndLemma previewName usedBinders usedNames subTyNe subTxt
                    match SourceBytes.parse helperDefTxt.raw.toUTF8, SourceBytes.parse simpLemmaTxt.raw.toUTF8,
                          mkRangeAnchor? src (NonEmptyText.ofLiteral "hoistInsert") minStart minStart with
                    | .ok helperBuf, .ok simpBuf, some insAnc =>
                      let callTxt := renderDelegationCall previewName usedNames
                      match SourceBytes.parse callTxt.raw.toUTF8 with
                      | .error _ => pure ()
                      | .ok callBuf =>
                        let memberEdits : List HoistMemberEdit :=
                          (mRows.zip subAncs).map fun ((m, _, _, _), subAnc) =>
                            { member      := m
                              modulePath  := NonEmptyText.ofOr "file" fileName
                              anchor      := subAnc
                              replacement := callBuf }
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
                                skeleton        := sc.skeleton
                                availableMods   := effAvailMods
                                helperDefSource := helperBuf
                                simpLemmaSource := simpBuf
                                helperAnchor    := insAnc
                                memberEdits     := memberEdits
                                before          := { dagNodes := FiniteCount.saturate beforeDag, cstNodes := FiniteCount.saturate beforeCst }
                                after           := { dagNodes := FiniteCount.saturate afterDag, cstNodes := FiniteCount.saturate afterCst }
                              } :: clusterInputs
                              nextId := nextId + 1
                    | _, _, _ => pure ()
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
    IO (List (System.FilePath × ByteArray)) := do
  if dedupeRep.exactTheoremClones.isEmpty &&
     dedupeRep.exactDefClones.isEmpty &&
     dedupeRep.nearMissClusters.isEmpty &&
     dedupeRep.stitchAbstractions.isEmpty then
    return []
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
                              usedHoistNames := usedHoistNames.insert hostMod (hoistNm.raw :: prevUsed)
                              addPatches hostMod [RawSpanPatch.insert hostInsAnc hostBuf]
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
            | (firstMem, firstSrc, _, firstSig, _) :: _, some (hostSrc, _) =>
              let pairs := rows.map fun (_, ms, _, _, rhs) => (ms, rhs)
              match antiUnifyCstBodiesMulti pairs with
              | none => pure ()
              | some auRes =>
                let (baseBinders, baseNames) := extractBinderParams firstSrc firstSig
                let retTyStr := extractTypeSpecText firstSrc firstSig
                if !retTyStr.isEmpty then
                  let prevUsed := match usedHoistNames[hostMod]? with | some xs => xs | none => []
                  let existing :=
                    collectModuleDeclNames preEnv hostMod ++ prevUsed ++
                    (members.flatMap fun m => collectModuleDeclNames preEnv m.moduleName.raw)
                  match resolveHoistName (members.map (·.declName.raw)) sc.skeleton existing with
                  | .named hoistNm =>
                    -- Infer hole types against the first member's cached environment.
                    let probeEnv? := (← envCache.get)[firstMem.moduleName.raw]?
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
                          match ← inferHoleTypeText probeEnv baseBinders firstArg.raw with
                          | none => typesOk := false
                          | some tyTxt =>
                            holeBinders := holeBinders ++ [NonEmptyText.ofOr "(p : Nat)" s!"({h.paramName.raw} : {tyTxt})"]
                            holeParamNames := holeParamNames ++ [h.paramName]
                      if typesOk then
                        let allBinders := baseBinders ++ holeBinders
                        let allParamNames := baseNames ++ holeParamNames
                        let retTyNe := NonEmptyText.ofOr "Nat" retTyStr
                        let (helperDef, simpLem) :=
                          renderHoistedHelperAndLemmaWithVis false hoistNm allBinders allParamNames retTyNe auRes.templateText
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
                            usedHoistNames := usedHoistNames.insert hostMod (hoistNm.raw :: prevUsed)
                            addPatches hostMod [RawSpanPatch.insert hostInsAnc hostBuf]
                            for (mn, ps) in pending do
                              addPatches mn ps
                        | _, _ => pure ()
                  | _ => pure ()
            | _, _ => pure ()
  -- Apply disjoint patches per modified module.
  let finalPatchMap ← patchRef.get
  let finalBufMap ← bufRef.get
  let mut out : List (System.FilePath × ByteArray) := []
  for (modName, ps) in finalPatchMap.toList do
    if !ps.isEmpty then
      match metaMap[modName]?, finalBufMap[modName]? with
      | some (_, fp, _, origBytes), some sb =>
        match applyCommandPatches sb ps with
        | .ok patched =>
          if patched.raw != origBytes then
            out := (fp, patched.raw) :: out
        | .error _ => pure ()
      | _, _ => pure ()
  return out

end AspergillusV2Shell.TemperLocalHoistOps
