import Lean.Data.Json
import AspergillusV2.Cli
import AspergillusV2.Certificate
import AspergillusV2.Dedupe
import AspergillusV2.Machine.Slice0
import AspergillusV2.ReachabilityAndLedger
import AspergillusV2.ShellSupport
import AspergillusV2.Temper.Bundle
import AspergillusV2.Temper.ShrinkProof
import AspergillusV2.Types.NonEmpty
import AspergillusV2.Types.Values
import AspergillusV2.Types.Values.Count
import AspergillusV2.Types.Domain
import AspergillusV2Shell.Store
import AspergillusV2Shell.Doctrine
import AspergillusV2Shell.ExternalTool
import AspergillusV2Shell.ContractionOps
import AspergillusV2Shell.TemperOps
import AspergillusV2Shell.TemperLocalHoistOps
import AspergillusV2Shell.TemperBundleShrinkOps

/-!
  Thin Topology-2 effect trampoline (`AspergillusV2Shell.Trampoline`).
  - Zero domain control flow: argument parsing, routing, refusal and outcome classification live
    in the pure `AspergillusV2.Machine.Slice0.step`.
  - Executes one `Effect` at a time, feeds the resulting closed `Event` back to `step`; the loop
    terminates by `State.rank` (`step_emit_rank_lt`), with no fuel.
  - Renders `TerminalOutcome` for `--json` and text, and maps `ExitCode` to the process status.
-/

namespace AspergillusV2Shell.Trampoline

open Lean (Json)
open AspergillusV2.Cli
open AspergillusV2.Certificate
open AspergillusV2.Dedupe
open AspergillusV2.Machine.Slice0
open AspergillusV2.ReachabilityAndLedger
open AspergillusV2.ShellSupport
open AspergillusV2.Temper.ShrinkProof
open AspergillusV2.Types
open AspergillusV2.Types.Values
open AspergillusV2.Types.Domain
open AspergillusV2.TypeDoctrine
open AspergillusV2Shell.Store
open AspergillusV2Shell.Doctrine

private def resolveRepoPath (selection : RepoSelection) : IO Event := do
  let remedy := NonEmptyText.ofLiteral "pass an existing readable repository directory"
  match ← (IO.FS.realPath (System.FilePath.mk selection.rawPath)).toBaseIO with
  | .error e =>
    pure (.repoPathRefused (mkRefusal "repo path: " s!"cannot resolve repository path '{selection.rawPath}': {e}" remedy))
  | .ok abs =>
    match NonEmptyText.parse abs.toString with
    | .error e => pure (.repoPathRefused (mkRefusal "repo path: " e remedy))
    | .ok path => pure (.repoPathResolved ⟨path⟩)

private def runDoctrine (repo : TargetRepo) : IO Event := do
  let remedy := NonEmptyText.ofLiteral "inspect the repository build graph and rerun"
  match ← (runDoctrineCheck.run repo).run with
  | .error r => pure (.doctrineRefused r)
  | .ok (.violations []) =>
    pure (.doctrineRefused (mkRefusal "doctrine: " "violations outcome carried no violations" remedy))
  | .ok (.violations (v :: vs)) => pure (.doctrineViolations ⟨v, vs⟩)
  | .ok (.clean summary) => pure (.doctrineClean summary.toCleanReport)

private def buildTemperAuditEvent (repoRoot : System.FilePath) (loaded : LoadedRepoEnv)
    (targetMods : List NonEmptyText) (protectedRootCount : Nat) (certVerdict : CertVerdict) :
    IO Event := do
  let snap := loaded.disc.snapshot
  let dedupeRep := analyzeDedupe loaded.env targetMods
  let cstPaths : List System.FilePath :=
    ((loaded.disc.modToRelPath.toList.map (·.2)).mergeSort (· ≤ ·)).map fun rel =>
      repoRoot / System.FilePath.mk rel
  let cstCloneCount ←
    match ← AspergillusV2Shell.ContractionOps.analyzeCstClonesFiles cstPaths with
    | .ok rep => pure (rep.tacticClones.length + rep.fixtureClones.length)
    | .error _ => pure 0
  let defFindings : List TemperFinding :=
    dedupeRep.exactDefClones.map fun g =>
      let v := defCloneGroupToViolation g
      { kind := .duplicateDef, target := v.target, detail := v.detail }
  let thmFindings : List TemperFinding :=
    dedupeRep.exactTheoremClones.map fun g =>
      let v := thmCloneGroupToViolation g
      { kind := .duplicateTheorem, target := v.target, detail := v.detail }
  let contractionFindings : List TemperFinding :=
    findDeadPrivateDecls loaded.env targetMods loaded.disc.checkedModules
  let certFindings : List TemperFinding :=
    match certVerdict with
    | .refused fs =>
      fs.toList.map fun f =>
        { kind   := .certFailure
          target := NonEmptyText.ofOr "<cert>" f.rootName.toString
          detail := f.detail }
    | .unchangedExact | .entailedByBridge _ => []
  let summary : TemperSummary := {
    packageName           := snap.packageName
    dedupeDefClones       := FiniteCount.saturate dedupeRep.exactDefClones.length
    dedupeTheoremClones   := FiniteCount.saturate dedupeRep.exactTheoremClones.length
    stitchAbstractions    := FiniteCount.saturate dedupeRep.stitchAbstractions.length
    cstCloneGroups        := FiniteCount.saturate cstCloneCount
    proofBloatHotspots    := FiniteCount.saturate dedupeRep.proofBloatHotspots.length
    contractionCandidates := FiniteCount.saturate contractionFindings.length
    protectedRoots        := FiniteCount.saturate protectedRootCount
    certVerdict           := certVerdict
  }
  let allFindings := defFindings ++ thmFindings ++ contractionFindings ++ certFindings
  match allFindings with
  | []      => pure (.temperClean summary)
  | f :: fs => pure (.temperFindings summary ⟨f, fs⟩)

private def readEnforcesNames (repoRoot : System.FilePath) (loaded : LoadedRepoEnv) :
    IO (List Lean.Name) := do
  let invariantsMdPath := repoRoot / "docs" / "invariants.md"
  match ← (IO.FS.readFile invariantsMdPath).toBaseIO with
  | .ok _ => pure (extractEnforcesDeclNames loaded.env loaded.disc.checkedModules)
  | .error _ => pure []

private def rollbackFileSnapshots (snaps : List (System.FilePath × ByteArray)) : IO Unit := do
  for (fp, origBytes) in snaps do
    let _ ← (IO.FS.writeBinFile fp origBytes).toBaseIO

private def readOptionalGlossary (repoRoot : System.FilePath) : IO String := do
  for rel in [System.FilePath.mk "glossary.md", System.FilePath.mk "docs" / "glossary.md"] do
    let p := repoRoot / rel
    match ← AspergillusV2Shell.ExternalTool.probePath p with
    | .ok .regularFile | .ok .symlink =>
      match ← (IO.FS.readFile p).toBaseIO with
      | .ok txt => return txt
      | .error _ => pure ()
    | .ok .absent | .ok .directory | .ok .other | .error _ => pure ()
  return ""

private def runBundleSpecsByNamespace (baseEnv preEnv : Lean.Environment)
    (modName relPath : String) (modNe : NonEmptyText)
    (protectedClosureNames : List Lean.Name) (glossaryText : String)
    (synth : Lean.Environment → List Lean.Name → List ParsedCommand → SourceBytes → List Lean.Name →
      List AspergillusV2.Temper.Bundle.ConceptBundleSpec)
    (src : SourceBytes) : IO (SourceBytes × List Lean.Name) := do
  let initCmds ←
    match ← AspergillusV2Shell.TemperOps.parseCommandsWithSpans baseEnv relPath src with
    | .ok (_, cs) => pure cs
    | .error _ => return (src, [])
  let initSpecs := synth preEnv [modName.toName] initCmds src protectedClosureNames
  if initSpecs.isEmpty then
    return (src, [])
  let namespaces := (initSpecs.map (·.targetNamespace)).eraseDups
  let mut cur := src
  let mut rewritten : List Lean.Name := []
  let mut first := true
  for ns in namespaces do
    let specs ←
      if first then
        first := false
        pure initSpecs
      else
        match ← AspergillusV2Shell.TemperOps.parseCommandsWithSpans baseEnv relPath cur with
        | .ok (_, cs) =>
          pure (synth preEnv [modName.toName] cs cur protectedClosureNames)
        | .error _ => pure []
    let nsSpecs := specs.filter fun s => s.targetNamespace == ns
    if !nsSpecs.isEmpty then
      match ← AspergillusV2Shell.TemperBundleShrinkOps.runBundlePass
          baseEnv relPath cur nsSpecs glossaryText ns [modNe] with
      | .ok rep =>
        if rep.afterSource.raw != cur.raw then
          cur := rep.afterSource
          rewritten := rewritten ++ rep.rewrittenDecls
      | .error _ =>
        -- Fail closed per bundle group: leave unbundled source intact if a brownfield
        -- caller uses incompatible positional constructors or an unsupported rewrite.
        pure ()
  return (cur, rewritten)

private def runAutoBundlePass (baseEnv preEnv : Lean.Environment)
    (modName relPath : String) (modNe : NonEmptyText)
    (protectedClosureNames : List Lean.Name) (glossaryText : String)
    (src : SourceBytes) : IO (SourceBytes × List Lean.Name) := do
  let (afterStruct, rwStruct) ← runBundleSpecsByNamespace baseEnv preEnv modName relPath modNe
    protectedClosureNames glossaryText
    (fun e ms cs s ps => AspergillusV2.Temper.Bundle.synthesizeStructBundleSpecs e ms cs s ps) src
  let (afterPremise, rwPremise) ← runBundleSpecsByNamespace baseEnv preEnv modName relPath modNe
    protectedClosureNames glossaryText
    (fun e ms cs s ps => AspergillusV2.Temper.Bundle.synthesizePremiseBundleSpecs e ms cs s ps) afterStruct
  return (afterPremise, rwStruct ++ rwPremise)

private def temperSingleFilePass (searchPath : Lean.SearchPath)
    (preEnv : Lean.Environment)
    (protectedRoots : List ProtectedRoot)
    (protectedClosureNames : List Lean.Name)
    (bloatHotspotNames : Std.HashSet String)
    (glossaryText : String)
    (modName relPath : String) (imports : Array Lean.Import)
    (runHoist runBundle : Bool)
    (curRaw : ByteArray) :
    IO (Except String ByteArray) := do
  let curSrc ←
    match SourceBytes.parse curRaw with
    | .ok sb => pure sb
    | .error e => return .error s!"invalid source buffer for '{relPath}': {e}"
  let baseEnv ←
    match ← AspergillusV2Shell.TemperOps.preloadEnvWithParsers searchPath imports with
    | .ok e => pure e
    | .error e => return .error s!"preloadEnvWithParsers failed for '{relPath}': {e}"
  let modNe := NonEmptyText.ofOr "<mod>" modName
  let needLocal :=
    AspergillusV2.Temper.BundleShrinkSupport.moduleNeedsLocalPass preEnv modName curSrc protectedRoots
  -- Pass 1 & 2: skip Local/Hoist completely when the module has zero Local/Hoist candidates.
  let (afterLocalHoist, localHoistRewritten) ←
    if needLocal || runHoist then
      match ← AspergillusV2Shell.TemperLocalHoistOps.applyLocalAndHoistFixpoint
          baseEnv modNe relPath curSrc protectedRoots [modNe] runHoist with
      | .ok (nextSrc, _, _, _, rwNames) => pure (nextSrc, rwNames)
      | .error e => return .error s!"Local/Hoist failed on '{relPath}': {e}"
    else
      pure (curSrc, {})
  -- Pass 3: automatic Fca -> ConceptBundleSpec structure bundling.
  let (afterBundle, bundleRewritten) ←
    if runBundle then
      runAutoBundlePass baseEnv preEnv modName relPath modNe protectedClosureNames glossaryText afterLocalHoist
    else
      pure (afterLocalHoist, [])
  let rewrittenOrBloated : Std.HashSet String :=
    let withLocal := localHoistRewritten.fold (init := bloatHotspotNames) fun s nm => s.insert nm
    bundleRewritten.foldl (init := withLocal) fun s nm => s.insert nm.toString
  -- Pass 4: incremental per-command GoalProofClass-driven Temper.ShrinkProof + targeted in-memory
  -- ContractionOps cleanup. Strictly skip every declaration in `protectedClosureNames` so
  -- `Certificate` stays unchangedExact.
  let protectedNameSet : Std.HashSet String :=
    protectedClosureNames.foldl (fun s n => s.insert n.toString) {}
  let afterShrink ←
    match ← AspergillusV2Shell.TemperBundleShrinkOps.runShrinkProofPass
        baseEnv relPath afterBundle 200000 true protectedNameSet rewrittenOrBloated with
    | .ok rep => pure rep.afterSource
    | .error _ => pure afterBundle
  return .ok afterShrink.raw

private def workerStageDir (buildDir : System.FilePath) : System.FilePath :=
  buildDir / "aspergillus-temper-stage"

private def workerStageFile (buildDir : System.FilePath) (modName : String) : System.FilePath :=
  workerStageDir buildDir / (modName ++ ".lean")

private def runWorkerTemperModule (repoRoot : System.FilePath) (modName : String) :
    IO (Except String Unit) := do
  let args := #["--json", "temper", "--module", modName, "--no-rebuild", repoRoot.toString]
  match ← AspergillusV2Shell.ExternalTool.runTool .aspergillusSelf args .probeExitStatus (some repoRoot) with
  | .error e =>
    return .error s!"failed spawning isolated temper worker for '{modName}': {e}"
  | .ok (.exitedZero _ _) =>
    return .ok ()
  | .ok (.exitedNonZero code stdout stderr) =>
    let detail := (stderr ++ "\n" ++ stdout).trimAscii.toString
    return .error s!"isolated temper worker for '{modName}' exited {code}: {detail}"

private def runTemperApply (repoRoot : System.FilePath) (preLoaded : LoadedRepoEnv)
    (modSel : ModuleSelection) (rebuild : RebuildPolicy) : IO Event := do
  let targetMods := selectTemperTargetModules preLoaded.disc.snapshot preLoaded.disc.checkedModules
  let enforcesNames ← readEnforcesNames repoRoot preLoaded
  let roots := collectProtectedRoots preLoaded.env enforcesNames
  let preClosure := computeProtectedClosure preLoaded.env roots
  let valueCone := collectProtectedLocalCone preLoaded.env roots preLoaded.disc.checkedModules
  let extStructs := AspergillusV2.Temper.Bundle.collectExternallyDestructuredStructs
    preLoaded.env targetMods preLoaded.disc.checkedModules
  let protectedClosureNames :=
    ((preClosure.members ++ valueCone).map AspergillusV2.KernelEnv.userName) ++ extStructs
  let glossaryText ← readOptionalGlossary repoRoot
  let targetSet : Std.HashSet String := targetMods.foldl (fun s m => s.insert m.raw) {}
  -- Filter to single module when `--module <Name>` is supplied.
  let selectedMods ←
    match modSel with
    | .allModules => pure targetMods
    | .single modNe =>
      if targetMods.any (fun m => m.raw == modNe.raw) then
        pure [modNe]
      else
        return .temperRefused (mkRefusal "temper: "
          s!"module '{modNe.raw}' is not a temper target module"
          (NonEmptyText.ofLiteral "pass a module belonging to a pure library of this repository"))
  -- Single authoritative static analysis from `preLoaded.env` (zero extra `importModules` calls).
  let deadEntries := findDeadPrivateDeclEntries preLoaded.env selectedMods preLoaded.disc.checkedModules
  let deadPrivMods : Std.HashSet String :=
    deadEntries.foldl (fun s e => s.insert e.moduleName.raw) {}
  let hoistMods :=
    AspergillusV2.Temper.BundleShrinkSupport.detectHoistCandidateModules preLoaded.env selectedMods
  let structBundleMods :=
    AspergillusV2.Temper.Bundle.detectBundleCandidateModules preLoaded.env selectedMods protectedClosureNames
  let premiseBundleMods :=
    AspergillusV2.Temper.Bundle.detectPremiseBundleCandidateModules preLoaded.env selectedMods protectedClosureNames
  let bundleMods : Std.HashSet String :=
    premiseBundleMods.fold (init := structBundleMods) fun s m => s.insert m
  let dedupeRep := analyzeDedupe preLoaded.env selectedMods
  let bloatHotspotNames : Std.HashSet String :=
    dedupeRep.proofBloatHotspots.foldl (init := {}) fun s h => s.insert h.declName.raw
  -- Read original bytes and parse headers only (`parseModuleImports` <0.1ms/file); skip clean
  -- modules without ever calling `preloadEnvWithParsers` or `elaborateCandidate`.
  let mut snapshots : List (System.FilePath × ByteArray) := []
  let mut rawEntries : List (String × List String) := []
  let mut metaMap : Std.HashMap String (String × System.FilePath × Array Lean.Import × ByteArray) := {}
  let mut activeMods : Std.HashSet String := {}
  for m in selectedMods do
    match preLoaded.disc.modToRelPath[m.raw]? with
    | none => pure ()
    | some relPath =>
      let fp := repoRoot / System.FilePath.mk relPath
      match ← (IO.FS.readBinFile fp).toBaseIO with
      | .error e =>
        return .temperRefused (mkRefusal "temper: " s!"cannot read '{relPath}': {e}"
          (NonEmptyText.ofLiteral "ensure all target module files are readable"))
      | .ok origBytes =>
        let sb ←
          match SourceBytes.parse origBytes with
          | .ok s => pure s
          | .error e =>
            return .temperRefused (mkRefusal "temper: " s!"invalid source buffer '{relPath}': {e}"
              (NonEmptyText.ofLiteral "ensure target modules are valid UTF-8 and within maxFileBytes"))
        let imports ←
          match ← AspergillusV2Shell.TemperOps.parseModuleImports relPath sb with
          | .ok imps => pure imps
          | .error e =>
            return .temperRefused (mkRefusal "temper: " s!"cannot parse header of '{relPath}': {e}"
              (NonEmptyText.ofLiteral "fix syntax errors before running `aspergillus temper`"))
        if AspergillusV2.Temper.BundleShrinkSupport.moduleNeedsTemperPass
            preLoaded.env m.raw sb deadPrivMods hoistMods bundleMods roots then
          activeMods := activeMods.insert m.raw
        let localDeps := (imports.toList.map (·.module.toString)).filter targetSet.contains
        snapshots := (fp, origBytes) :: snapshots
        rawEntries := (m.raw, localDeps) :: rawEntries
        metaMap := metaMap.insert m.raw (relPath, fp, imports, origBytes)
  let orderedNames := topoSortModuleNames rawEntries.reverse
  -- Repo-level cross-module pass BEFORE per-module workers (only when `modSel == .allModules`).
  let (curLoaded, curMetaMap, curDeadPrivMods, curHoistMods, curBundleMods, curBloatHotspots) ←
    match modSel with
    | .single _ =>
      pure (preLoaded, metaMap, deadPrivMods, hoistMods, bundleMods, bloatHotspotNames)
    | .allModules =>
      let hasCrossWork :=
        !dedupeRep.exactTheoremClones.isEmpty ||
        !dedupeRep.exactDefClones.isEmpty ||
        !dedupeRep.nearMissClusters.isEmpty ||
        !dedupeRep.stitchAbstractions.isEmpty
      if !hasCrossWork then
        pure (preLoaded, metaMap, deadPrivMods, hoistMods, bundleMods, bloatHotspotNames)
      else
        let importDag : Std.HashMap String (List String) :=
          rawEntries.foldl (init := {}) fun m (k, ds) => m.insert k ds
        let crossWrites ←
          AspergillusV2Shell.TemperLocalHoistOps.applyCrossModuleDedupeAndHoistPass
            preLoaded.searchPath preLoaded.env preLoaded.disc.checkedModules
            importDag metaMap roots protectedClosureNames dedupeRep
        if crossWrites.isEmpty then
          pure (preLoaded, metaMap, deadPrivMods, hoistMods, bundleMods, bloatHotspotNames)
        else
          let mut writeOk := true
          for (fp, newBytes) in crossWrites do
            match ← (IO.FS.writeBinFile fp newBytes).toBaseIO with
            | .ok () => pure ()
            | .error _ => writeOk := false
          let mut verifiedLoaded? : Option LoadedRepoEnv := none
          if writeOk then
            match ← AspergillusV2Shell.ExternalTool.runTool .lake #["build"] .probeExitStatus (some repoRoot) with
            | .ok (.exitedZero _ _) =>
              match ← (loadRepoLeanEnv repoRoot preLoaded.disc).run with
              | .ok postCross =>
                let cv := verifyProtectedClosure preLoaded.env postCross.env preClosure
                match cv with
                | .unchangedExact | .entailedByBridge _ =>
                  verifiedLoaded? := some postCross
                | .refused _ => pure ()
              | .error _ => pure ()
            | _ => pure ()
          match verifiedLoaded? with
          | none =>
            -- Roll back cross-module edits cleanly so per-module workers still proceed.
            rollbackFileSnapshots snapshots
            pure (preLoaded, metaMap, deadPrivMods, hoistMods, bundleMods, bloatHotspotNames)
          | some postCross =>
            -- Refresh per-module metadata & candidate sets against the verified post-cross-module env.
            let mut updatedMeta := metaMap
            for m in selectedMods do
              match updatedMeta[m.raw]? with
              | none => pure ()
              | some (relPath, fp, imports, _) =>
                match ← (IO.FS.readBinFile fp).toBaseIO with
                | .ok newRaw => updatedMeta := updatedMeta.insert m.raw (relPath, fp, imports, newRaw)
                | .error _   => pure ()
            let newDead := findDeadPrivateDeclEntries postCross.env selectedMods postCross.disc.checkedModules
            let newDeadMods : Std.HashSet String := newDead.foldl (fun s e => s.insert e.moduleName.raw) {}
            let newHoistMods :=
              AspergillusV2.Temper.BundleShrinkSupport.detectHoistCandidateModules postCross.env selectedMods
            let newStructBundleMods :=
              AspergillusV2.Temper.Bundle.detectBundleCandidateModules postCross.env selectedMods protectedClosureNames
            let newPremiseBundleMods :=
              AspergillusV2.Temper.Bundle.detectPremiseBundleCandidateModules postCross.env selectedMods protectedClosureNames
            let newBundleMods : Std.HashSet String :=
              newPremiseBundleMods.fold (init := newStructBundleMods) fun s m => s.insert m
            let newDedupe := analyzeDedupe postCross.env selectedMods
            let newBloat : Std.HashSet String :=
              newDedupe.proofBloatHotspots.foldl (init := {}) fun s h => s.insert h.declName.raw
            pure (postCross, updatedMeta, newDeadMods, newHoistMods, newBundleMods, newBloat)
  let mut activeMods2 : Std.HashSet String := {}
  for m in selectedMods do
    match curMetaMap[m.raw]? with
    | none => pure ()
    | some (_, _, _, curBytes) =>
      match SourceBytes.parse curBytes with
      | .error _ => pure ()
      | .ok sb =>
        if AspergillusV2.Temper.BundleShrinkSupport.moduleNeedsTemperPass
            curLoaded.env m.raw sb curDeadPrivMods curHoistMods curBundleMods roots then
          activeMods2 := activeMods2.insert m.raw
  let _ := activeMods
  let activeOrdered := orderedNames.filter activeMods2.contains
  -- Execute pass:
  -- - 0 active modules: zero `preloadEnvWithParsers` calls, zero worker spawns.
  -- - 1 active module (or explicit `--module`): single in-process pass (<= 1 compacted region).
  -- - >1 active modules: bounded parallel isolated child `.aspergillusSelf` workers writing to
  --   disjoint staging files under `<buildDir>/aspergillus-temper-stage/` so zero `.lean` files
  --   or `.trace` hashes are mutated concurrently, and 100% of compacted `.olean` memory is
  --   reclaimed by the OS on every worker exit.
  let stageDir := workerStageDir curLoaded.disc.buildDir
  let mut pendingWrites : List (System.FilePath × ByteArray) := []
  match activeOrdered with
  | [] => pure ()
  | [singleMod] =>
    match curMetaMap[singleMod]? with
    | none => pure ()
    | some (relPath, fp, imports, origBytes) =>
      match ← temperSingleFilePass curLoaded.searchPath curLoaded.env roots protectedClosureNames
          curBloatHotspots glossaryText singleMod relPath imports
          (curHoistMods.contains singleMod) (curBundleMods.contains singleMod) origBytes with
      | .error e =>
        return .temperRefused (mkRefusal "temper: " e
          (NonEmptyText.ofLiteral "inspect the failing module and rerun `aspergillus temper --check`"))
      | .ok newBytes =>
        if newBytes != origBytes then
          pendingWrites := (fp, newBytes) :: pendingWrites
  | manyMods =>
    let _ ← (IO.FS.removeDirAll stageDir).toBaseIO
    match ← (IO.FS.createDirAll stageDir).toBaseIO with
    | .error e =>
      return .temperRefused (mkRefusal "temper: " s!"failed creating stage directory '{stageDir}': {e}"
        (NonEmptyText.ofLiteral "check filesystem permissions and rerun"))
    | .ok () => pure ()
    -- Bounded dynamic work pool (zero lock-step batch stalls on slow modules).
    let modsArr := manyMods.toArray
    let nextIdx ← Std.Mutex.new (0 : Nat)
    let resultsArr ← Std.Mutex.new (Array.replicate modsArr.size (none : Option String))
    let workerLoop : IO Unit := do
      let rec loop : Nat → IO Unit
        | 0 => pure ()
        | rem + 1 => do
          let idx ← nextIdx.atomically do
            let i ← get
            set (i + 1)
            pure i
          if h : idx < modsArr.size then
            let modName := modsArr[idx]
            let res ← runWorkerTemperModule repoRoot modName
            match res with
            | .ok () => pure ()
            | .error msg =>
              resultsArr.atomically do
                let arr ← get
                set (arr.setIfInBounds idx (some msg))
            loop rem
          else
            pure ()
      loop modsArr.size
    let numWorkers := Nat.min maxParallelTemperWorkers modsArr.size
    let mut tasks : Array (Task (Except IO.Error Unit)) := #[]
    for _ in List.range numWorkers do
      let task ← IO.asTask (prio := .dedicated) workerLoop
      tasks := tasks.push task
    let mut firstErr : Option String := none
    for task in tasks do
      match ← IO.wait task with
      | .error ioErr =>
        if firstErr.isNone then
          firstErr := some s!"worker task failed: {ioErr}"
      | .ok () => pure ()
    if firstErr.isNone then
      let errs ← resultsArr.atomically get
      for e? in errs do
        match e? with
        | some msg =>
          if firstErr.isNone then
            firstErr := some msg
        | none => pure ()
    match firstErr with
    | some e =>
      let _ ← (IO.FS.removeDirAll stageDir).toBaseIO
      return .temperRefused (mkRefusal "temper: " e
        (NonEmptyText.ofLiteral "inspect the failing module and rerun `aspergillus temper --check`"))
    | none =>
      for modName in manyMods do
        match curMetaMap[modName]? with
        | none => pure ()
        | some (_, fp, _, origBytes) =>
          let sf := workerStageFile curLoaded.disc.buildDir modName
          match ← (IO.FS.readBinFile sf).toBaseIO with
          | .error _ => pure ()
          | .ok afterBytes =>
            if afterBytes != origBytes then
              pendingWrites := (fp, afterBytes) :: pendingWrites
      let _ ← (IO.FS.removeDirAll stageDir).toBaseIO
  -- Worker mode (`--module <Mod> --no-rebuild`) writes strictly to its disjoint stage file
  -- instead of mutating `<Mod>.lean` in place, keeping concurrent workers 100% race-free.
  match rebuild, modSel with
  | .skipRebuild, .single modNe =>
    match pendingWrites with
    | [] => pure ()
    | (_, newBytes) :: _ =>
      let _ ← (IO.FS.createDirAll stageDir).toBaseIO
      let sf := workerStageFile curLoaded.disc.buildDir modNe.raw
      match ← (IO.FS.writeBinFile sf newBytes).toBaseIO with
      | .ok () => pure ()
      | .error e =>
        return .temperRefused (mkRefusal "temper: " s!"failed writing worker stage '{sf}': {e}"
          (NonEmptyText.ofLiteral "check filesystem permissions and rerun"))
    return .temperClean { TemperSummary.empty curLoaded.disc.snapshot.packageName with
      protectedRoots := FiniteCount.saturate roots.length }
  | _, _ =>
    if pendingWrites.isEmpty then
      match rebuild with
      | .skipRebuild =>
        return .temperClean { TemperSummary.empty curLoaded.disc.snapshot.packageName with
          protectedRoots := FiniteCount.saturate roots.length }
      | .rebuildAndVerify =>
        let certVerdict := verifyProtectedClosure preLoaded.env curLoaded.env preClosure
        return ← buildTemperAuditEvent repoRoot curLoaded targetMods roots.length certVerdict
    -- Atomically write all modified buffers to disk, tracking `snapshots` for full rollback on error.
    for (fp, newBytes) in pendingWrites do
      match ← (IO.FS.writeBinFile fp newBytes).toBaseIO with
      | .ok () => pure ()
      | .error e =>
        rollbackFileSnapshots snapshots
        return .temperRefused (mkRefusal "temper: " s!"failed writing '{fp}': {e}"
          (NonEmptyText.ofLiteral "check filesystem permissions and rerun"))
    -- Worker mode skips repo-wide `lake build` and `Certificate`; the parent runs both once.
    match rebuild with
    | .skipRebuild =>
      return .temperClean { TemperSummary.empty preLoaded.disc.snapshot.packageName with
        protectedRoots := FiniteCount.saturate roots.length }
    | .rebuildAndVerify =>
      -- Run one real `lake build` and roll back atomically on failure.
      match ← AspergillusV2Shell.ExternalTool.runTool .lake #["build"] .probeExitStatus (some repoRoot) with
      | .error e =>
        rollbackFileSnapshots snapshots
        return .temperRefused (mkRefusal "temper: " s!"post-temper `lake build` failed to execute: {e}"
          (NonEmptyText.ofLiteral "all edits were rolled back; check lake toolchain configuration"))
      | .ok (.exitedNonZero code stdout stderr) =>
        rollbackFileSnapshots snapshots
        let detail := (stderr ++ "\n" ++ stdout).trimAscii.toString
        return .temperRefused (mkRefusal "temper: "
          s!"post-temper `lake build` failed (exit {code}); rolled back all edits: {detail}"
          (NonEmptyText.ofLiteral "inspect the temper pass refusal and run `aspergillus temper --check`"))
      | .ok (.exitedZero _ _) =>
        -- Reload post-temper environment and verify `Certificate` against pre-temper protected closure.
        match ← (loadRepoLeanEnv repoRoot preLoaded.disc).run with
        | .error r =>
          rollbackFileSnapshots snapshots
          return .temperRefused (mkRefusal "temper: "
            s!"failed reloading post-temper environment; rolled back all edits: {r.reason.raw}"
            r.remedy)
        | .ok postLoaded =>
          let certVerdict := verifyProtectedClosure preLoaded.env postLoaded.env preClosure
          match certVerdict with
          | .refused fs =>
            rollbackFileSnapshots snapshots
            let detail := "; ".intercalate (fs.toList.map fun f => s!"{f.rootName}: {f.detail.raw}")
            return .temperRefused (mkRefusal "temper: "
              s!"post-temper Certificate refused protected closure; rolled back all edits: {detail}"
              (NonEmptyText.ofLiteral "protected roots must remain unchanged or carry a verified bridge"))
          | .unchangedExact | .entailedByBridge _ =>
            buildTemperAuditEvent repoRoot postLoaded targetMods roots.length certVerdict

private def runTemperAudit (tMode : TemperMode) (modSel : ModuleSelection)
    (rebuild : RebuildPolicy) (repo : TargetRepo) : IO Event := do
  let repoRoot := System.FilePath.mk repo.path.raw
  match ← (checkBuildGraph repoRoot).run with
  | .error r => pure (.temperRefused r)
  | .ok (.noLeanProject pkgName) =>
    pure (.temperClean (TemperSummary.empty pkgName))
  | .ok (.violations vs) =>
    let detail := "; ".intercalate (vs.map fun v => s!"{v.tag.code}: {v.target.raw}")
    pure (.temperRefused (mkRefusal "temper: "
      s!"build-graph check failed before temper: {detail}"
      (NonEmptyText.ofLiteral "run `aspergillus check` and fix build-graph violations first")))
  | .ok (.readyForEnv disc) =>
    match ← (loadRepoLeanEnv repoRoot disc).run with
    | .error r => pure (.temperRefused r)
    | .ok loaded =>
      match tMode with
      | .apply =>
        runTemperApply repoRoot loaded modSel rebuild
      | .checkOnly =>
        let targetMods :=
          match modSel with
          | .allModules => selectTemperTargetModules loaded.disc.snapshot loaded.disc.checkedModules
          | .single modNe =>
            (selectTemperTargetModules loaded.disc.snapshot loaded.disc.checkedModules).filter
              (fun m => m.raw == modNe.raw)
        let enforcesNames ← readEnforcesNames repoRoot loaded
        let roots := collectProtectedRoots loaded.env enforcesNames
        let closure := computeProtectedClosure loaded.env roots
        let certVerdict := verifyProtectedClosure loaded.env loaded.env closure
        buildTemperAuditEvent repoRoot loaded targetMods roots.length certVerdict

private def executeEffect : Effect → IO Event
  | .resolveRepoPath selection            => resolveRepoPath selection
  | .runDoctrineCheck repo                => runDoctrine repo
  | .runTemperCheck tMode modSel rb repo  => runTemperAudit tMode modSel rb repo

/-- Drive the machine to a terminal outcome; terminates by `State.rank`. The executor is a
    parameter so the recursion's equation lemmas never reach the Lake-backed effect handlers. -/
def drive (exec : Effect → IO Event) (s : State) (ev : Event) : IO (OutputMode × TerminalOutcome) :=
  match _h : step s ev with
  | .halt mode out => pure (mode, out)
  | .emit next eff => do
    let ev' ← exec eff
    drive exec next ev'
termination_by s.rank
decreasing_by exact step_emit_rank_lt (by assumption)

private def violationJson (v : ViolationKind) : Json :=
  Json.mkObj [
    ("tag", Json.str v.tag.code),
    ("target", Json.str v.target.raw),
    ("detail", Json.str v.detail.raw)
  ]

private def temperFindingJson (f : TemperFinding) : Json :=
  Json.mkObj [
    ("kind", Json.str f.kind.code),
    ("target", Json.str f.target.raw),
    ("detail", Json.str f.detail.raw)
  ]

private def tagsJson (items : NonEmpty ViolationKind) : Json :=
  Json.arr ((dedupViolationTagCodes items).map Json.str).toArray

private def temperSummaryFields (summary : TemperSummary) : List (String × Json) := [
  ("command", Json.str "temper"),
  ("packageName", Json.str summary.packageName.rawOrEmpty),
  ("dedupeDefClones", Json.num summary.dedupeDefClones.val),
  ("dedupeTheoremClones", Json.num summary.dedupeTheoremClones.val),
  ("stitchAbstractions", Json.num summary.stitchAbstractions.val),
  ("cstCloneGroups", Json.num summary.cstCloneGroups.val),
  ("proofBloatHotspots", Json.num summary.proofBloatHotspots.val),
  ("contractionCandidates", Json.num summary.contractionCandidates.val),
  ("protectedRoots", Json.num summary.protectedRoots.val),
  ("certVerdict", Json.str summary.certVerdict.code)
]

/-- JSON payload per `TerminalOutcome` (`INV-CONTRACT-03`). -/
private def outcomeJson : TerminalOutcome → Json
  | .help => Json.mkObj [("ok", Json.bool true), ("help", Json.str helpText)]
  | .parseError e =>
    Json.mkObj [("ok", Json.bool false), ("violationTags", Json.arr #[]), ("error", Json.str e.render)]
  | .checkClean report =>
    Json.mkObj [
      ("ok", Json.bool true),
      ("packageName", Json.str report.packageName.rawOrEmpty),
      ("checkedDecls", Json.num report.checkedDecls.val),
      ("checkedTheorems", Json.num report.checkedTheorems.val),
      ("violationTags", Json.arr #[]),
      ("violations", Json.arr #[])
    ]
  | .checkViolations items =>
    Json.mkObj [
      ("ok", Json.bool false),
      ("violationTags", tagsJson items),
      ("violations", Json.arr (items.toList.map violationJson).toArray)
    ]
  | .temperClean summary =>
    Json.mkObj (
      ("ok", Json.bool true) ::
      temperSummaryFields summary ++
      [("violationTags", Json.arr #[]), ("findings", Json.arr #[])])
  | .temperFindings summary items =>
    Json.mkObj (
      ("ok", Json.bool false) ::
      temperSummaryFields summary ++
      [("violationTags", Json.arr #[]),
       ("findings", Json.arr (items.toList.map temperFindingJson).toArray)])
  | .refused r =>
    Json.mkObj [
      ("ok", Json.bool false),
      ("violationTags", Json.arr #[]),
      ("error", Json.str r.reason.raw),
      ("remedy", Json.str r.remedy.raw)
    ]

private def renderText : TerminalOutcome → IO Unit
  | .help => IO.println helpText
  | .parseError e => IO.eprintln s!"error: {e.render}\n{helpText}"
  | .checkClean report =>
    IO.println s!"clean: {report.packageName.rawOrEmpty} ({report.checkedDecls.val} decls, {report.checkedTheorems.val} theorems)"
  | .checkViolations items => do
    IO.eprintln s!"TypeDoctrine found {items.length} violation(s):"
    for v in items.toList do
      IO.eprintln s!"  - {v.render}"
  | .temperClean summary =>
    IO.println s!"temper clean: {summary.packageName.rawOrEmpty} (0 findings, {summary.stitchAbstractions.val} stitch abstraction(s), {summary.cstCloneGroups.val} CST clone group(s), {summary.proofBloatHotspots.val} proof-bloat hotspot(s), {summary.protectedRoots.val} protected root(s), cert={summary.certVerdict.code})"
  | .temperFindings summary items => do
    IO.eprintln s!"temper found {items.length} finding(s) in {summary.packageName.rawOrEmpty} (defs={summary.dedupeDefClones.val}, thms={summary.dedupeTheoremClones.val}, contraction={summary.contractionCandidates.val}, cert={summary.certVerdict.code}):"
    for f in items.toList do
      IO.eprintln s!"  - [{f.kind.code}] {f.target.raw}: {f.detail.raw}"
  | .refused r => IO.eprintln r.render

private def render (mode : OutputMode) (out : TerminalOutcome) : IO Unit :=
  match mode with
  | .text => renderText out
  | .json => IO.println (outcomeJson out).compress

/-- Run one CLI invocation end to end and return the process exit status. -/
def run (args : List String) : IO UInt32 := do
  let (mode, out) ← drive executeEffect .awaitingArgs (.argsReceived (args.map CliArg.ofString))
  render mode out
  pure out.exitCode.toUInt32

end AspergillusV2Shell.Trampoline
