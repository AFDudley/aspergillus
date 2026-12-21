import Lean.Data.Json
import AspergillusV2.Cli
import AspergillusV2.Certificate
import AspergillusV2.Dedupe
import AspergillusV2.Machine.Slice0
import AspergillusV2.ReachabilityAndLedger
import AspergillusV2.ShellSupport
import AspergillusV2.Temper.Bundle
import AspergillusV2.Temper.ShrinkProof
import AspergillusV2.Temper.CacheKey
import AspergillusV2.Types.NonEmpty
import AspergillusV2.Types.Values
import AspergillusV2.Types.Values.Count
import AspergillusV2.Types.Values.Digest
import AspergillusV2.Types.Domain
import AspergillusV2Shell.Store
import AspergillusV2Shell.Doctrine
import AspergillusV2Shell.ExternalTool
import AspergillusV2Shell.ContractionOps
import AspergillusV2Shell.TemperOps
import AspergillusV2Shell.TemperLocalHoistOps
import AspergillusV2Shell.TemperBundleShrinkOps
import AspergillusV2Shell.TemperCacheOps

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

private def computeProtectedClosureNames (loaded : LoadedRepoEnv)
    (targetMods : List NonEmptyText) (enforcesNames : List Lean.Name) : List Lean.Name :=
  let rs := collectProtectedRoots loaded.env enforcesNames
  let cl := computeProtectedClosure loaded.env rs
  let vc := collectProtectedLocalCone loaded.env rs loaded.disc.checkedModules
  let es := AspergillusV2.Temper.Bundle.collectExternallyDestructuredStructs
    loaded.env targetMods loaded.disc.checkedModules
  ((cl.members ++ vc).map AspergillusV2.KernelEnv.userName) ++ es

private def recordPostTemperStamps
    (cacheCtx? : Option (System.FilePath × ContentDigest × ContentDigest × ContentDigest))
    (postLoaded : LoadedRepoEnv)
    (selectedMods : List NonEmptyText)
    (targetMods : List NonEmptyText)
    (enforcesNames : List Lean.Name)
    (curMetaMap : Std.HashMap String (String × System.FilePath × Array Lean.Import × ByteArray))
    (processedMods : List String) : IO Unit := do
  if processedMods.isEmpty then
    return ()
  let some (cacheDir, binDig, tcDig, glossDig) := cacheCtx?
    | return ()
  let postProtNames := computeProtectedClosureNames postLoaded targetMods enforcesNames
  let postProtDigest := AspergillusV2.Temper.CacheKey.computeProtectedRootsDigest
    (postProtNames.map (·.toString))
  let postHoistMods :=
    AspergillusV2.Temper.BundleShrinkSupport.detectHoistCandidateModules postLoaded.env selectedMods
  let postStructBundleMods :=
    AspergillusV2.Temper.Bundle.detectBundleCandidateModules postLoaded.env selectedMods postProtNames
  let postPremiseBundleMods :=
    AspergillusV2.Temper.Bundle.detectPremiseBundleCandidateModules postLoaded.env selectedMods postProtNames
  let postBundleMods : Std.HashSet String :=
    postPremiseBundleMods.fold (init := postStructBundleMods) fun s m => s.insert m
  let postDedupe := analyzeDedupe postLoaded.env selectedMods
  let postBloat : Std.HashSet String :=
    postDedupe.proofBloatHotspots.foldl (init := {}) fun s h => s.insert h.declName.raw
  let postMemoRef ← IO.mkRef ({} : Std.HashMap String ContentDigest)
  for modName in processedMods do
    match curMetaMap[modName]? with
    | none => pure ()
    | some (relPath, fp, fallbackImports, _) =>
      match ← (IO.FS.readBinFile fp).toBaseIO with
      | .error _ => pure ()
      | .ok postBytes =>
        let imports ←
          match SourceBytes.parse postBytes with
          | .ok sb =>
            match ← AspergillusV2Shell.TemperOps.parseModuleImports relPath sb with
            | .ok imps => pure imps
            | .error _ => pure fallbackImports
          | .error _ => pure fallbackImports
        let depDigests ←
          AspergillusV2Shell.TemperCacheOps.computeImportsOleanDigestsMemo
            postMemoRef postLoaded.searchPath imports
        let rewDig := AspergillusV2.Temper.CacheKey.computeRewrittenOrBloatedDigest
          (postHoistMods.contains modName) (postBundleMods.contains modName) postBloat.toList
        let postModKey := AspergillusV2.Temper.CacheKey.computeModuleCacheKey {
          aspergillusBinDigest     := binDig
          leanToolchainDigest      := tcDig
          depDigests               := depDigests
          moduleSourceDigest       := AspergillusV2.Temper.CacheKey.sha256 postBytes
          protectedRootsDigest     := postProtDigest
          rewrittenOrBloatedDigest := rewDig
          glossaryDigest           := glossDig
        }
        AspergillusV2Shell.TemperCacheOps.recordModuleFixpointClean cacheDir postModKey

private def temperSingleFilePass (searchPath : Lean.SearchPath)
    (preEnv : Lean.Environment)
    (protectedRoots : List ProtectedRoot)
    (protectedClosureNames : List Lean.Name)
    (bloatHotspotNames : Std.HashSet String)
    (glossaryText : String)
    (modName relPath : String) (imports : Array Lean.Import)
    (runHoist runBundle : Bool)
    (preloadedBaseEnv? : Option Lean.Environment)
    (declCacheCtx? : Option (System.FilePath × ContentDigest))
    (curRaw : ByteArray) :
    IO (Except String (ByteArray × Lean.Environment × Option Lean.Environment)) := do
  let curSrc ←
    match SourceBytes.parse curRaw with
    | .ok sb => pure sb
    | .error e => return .error s!"invalid source buffer for '{relPath}': {e}"
  let baseEnv ←
    match preloadedBaseEnv? with
    | some e => pure e
    | none =>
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
  -- Pass 4: two-phase parallel per-command GoalProofClass-driven Temper.ShrinkProof + zero-oracle
  -- dead-private batch deletion (verified once by `Trampoline`'s final `lake build` + `Certificate`
  -- with atomic rollback) + isolated single-command `have`/`let` cleanup.
  let protectedNameSet : Std.HashSet String :=
    protectedClosureNames.foldl (fun s n => s.insert n.toString) {}
  let (afterShrink, validPostEnv?) ←
    match ← AspergillusV2Shell.TemperBundleShrinkOps.runShrinkProofPassWithEnv
        baseEnv relPath afterBundle 200000 true protectedNameSet rewrittenOrBloated false
        maxIntraFileProbeThreads declCacheCtx? with
    | .ok (rep, pEnv?) => pure (rep.afterSource, pEnv?)
    | .error _ => pure (afterBundle, none)
  return .ok (afterShrink.raw, baseEnv, validPostEnv?)

private def workerStageDir (buildDir : System.FilePath) : System.FilePath :=
  buildDir / "aspergillus-temper-stage"

private def workerStageFile (buildDir : System.FilePath) (modName : String) : System.FilePath :=
  workerStageDir buildDir / (modName ++ ".lean")

private def runWorkerTemperBatch (repoRoot : System.FilePath) (batch : List String) :
    IO (Except String Unit) := do
  let batchArg := String.intercalate "," batch
  let args := #["--json", "temper", "--module", batchArg, "--no-rebuild", repoRoot.toString]
  match ← AspergillusV2Shell.ExternalTool.runTool .aspergillusSelf args .probeExitStatus (some repoRoot) with
  | .error e =>
    return .error s!"failed spawning isolated temper worker for '{batchArg}': {e}"
  | .ok (.exitedZero _ _) =>
    return .ok ()
  | .ok (.exitedNonZero code stdout stderr) =>
    let detail := (stderr ++ "\n" ++ stdout).trimAscii.toString
    return .error s!"isolated temper worker for '{batchArg}' exited {code}: {detail}"

/-- Execute one shared-`.olean`-base batch in-process:
    - Sibling modules sharing the exact same normalized import tuple reuse ONE immutable `baseEnv`.
    - Linearly chained modules (`imports(B) == imports(A) ∪ {A}`) reuse `postEnv_A.setMainModule B`
      directly when `A` produced a verified matching `postEnv_A`.
    Returns `(modName, filePath, newBytes)` entries for modified modules. -/
private def runBatchInProcess
    (searchPath : Lean.SearchPath)
    (preEnv : Lean.Environment)
    (roots : List ProtectedRoot)
    (protectedClosureNames : List Lean.Name)
    (bloatHotspotNames : Std.HashSet String)
    (glossaryText : String)
    (metaMap : Std.HashMap String (String × System.FilePath × Array Lean.Import × ByteArray))
    (importKeysMap : Std.HashMap String (List (Lean.Name × Bool)))
    (localDepsMap : Std.HashMap String (List String))
    (hoistMods bundleMods : Std.HashSet String)
    (cacheDir? : Option System.FilePath)
    (envDigestMap : Std.HashMap String ContentDigest)
    (batch : List String) :
    IO (Except String (List (String × System.FilePath × ByteArray))) := do
  let mut sharedBase? : Option (List (Lean.Name × Bool) × Lean.Environment) := none
  let mut prevChain? : Option (String × Lean.Environment) := none
  let mut modifiedRev : List (String × System.FilePath × ByteArray) := []
  for modName in batch do
    match metaMap[modName]? with
    | none => pure ()
    | some (relPath, fp, imports, origBytes) =>
      let modKey :=
        match importKeysMap[modName]? with
        | some k => k
        | none   => importsKeyOf imports
      let preloadedBaseEnv? : Option Lean.Environment :=
        match prevChain? with
        | some (prevMod, prevPostEnv) =>
          if isLinearImportChild importKeysMap localDepsMap prevMod modName then
            some (prevPostEnv.setMainModule (AspergillusV2.Temper.BundleShrinkSupport.parseDottedName modName))
          else
            match sharedBase? with
            | some (baseKey, baseEnv) => if baseKey == modKey then some baseEnv else none
            | none => none
        | none =>
          match sharedBase? with
          | some (baseKey, baseEnv) => if baseKey == modKey then some baseEnv else none
          | none => none
      let usedChained :=
        match prevChain? with
        | some (prevMod, _) => isLinearImportChild importKeysMap localDepsMap prevMod modName
        | none => false
      let declCacheCtx? : Option (System.FilePath × ContentDigest) :=
        match cacheDir?, envDigestMap[modName]? with
        | some dir, some envDig => some (dir, envDig)
        | _, _ => none
      match ← temperSingleFilePass searchPath preEnv roots protectedClosureNames bloatHotspotNames
          glossaryText modName relPath imports
          (hoistMods.contains modName) (bundleMods.contains modName)
          preloadedBaseEnv? declCacheCtx? origBytes with
      | .error e => return .error e
      | .ok (newBytes, usedBaseEnv, validPostEnv?) =>
        if !usedChained && sharedBase?.isNone then
          sharedBase? := some (modKey, usedBaseEnv)
        prevChain? := validPostEnv?.map (fun e => (modName, e))
        if newBytes != origBytes then
          modifiedRev := (modName, fp, newBytes) :: modifiedRev
  return .ok modifiedRev.reverse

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
  -- Filter to single module or comma-separated batch when `--module` is supplied.
  let selectedMods ←
    match modSel with
    | .allModules => pure targetMods
    | .single _ | .batch _ =>
      let req := modSel.toList
      match req.find? (fun m => !targetMods.any (fun t => t.raw == m.raw)) with
      | some bad =>
        return .temperRefused (mkRefusal "temper: "
          s!"module '{bad.raw}' is not a temper target module"
          (NonEmptyText.ofLiteral "pass a module belonging to a pure library of this repository"))
      | none => pure req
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
  let mut importKeysMap : Std.HashMap String (List (Lean.Name × Bool)) := {}
  let mut localDepsMap : Std.HashMap String (List String) := {}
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
        importKeysMap := importKeysMap.insert m.raw (AspergillusV2.ShellSupport.importsKeyOf imports)
        localDepsMap := localDepsMap.insert m.raw localDeps
  let orderedNames := topoSortModuleNames rawEntries.reverse
  -- Repo-level cross-module pass BEFORE per-module workers (only when `modSel == .allModules`).
  let (curLoaded, curMetaMap, curDeadPrivMods, curHoistMods, curBundleMods, curBloatHotspots) ←
    match modSel with
    | .single _ | .batch _ =>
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
              | some (relPath, fp, imports, oldRaw) =>
                match ← (IO.FS.readBinFile fp).toBaseIO with
                | .ok newRaw =>
                  let newImports ←
                    if newRaw == oldRaw then pure imports
                    else
                      match SourceBytes.parse newRaw with
                      | .ok sb =>
                        match ← AspergillusV2Shell.TemperOps.parseModuleImports relPath sb with
                        | .ok imps => pure imps
                        | .error _ => pure imports
                      | .error _ => pure imports
                  updatedMeta := updatedMeta.insert m.raw (relPath, fp, newImports, newRaw)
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
  -- Content-addressed module-level fixpoint cache check strictly under Lake's decoded `buildDir`.
  let cacheDir := AspergillusV2Shell.TemperCacheOps.temperCacheDir curLoaded.disc.buildDir
  let binDig? ←
    match ← AspergillusV2Shell.TemperCacheOps.computeSelfBinaryDigest with
    | .ok d => pure (some d)
    | .error _ => pure none
  let tcDig? ←
    match ← AspergillusV2Shell.TemperCacheOps.computeLeanToolchainDigest repoRoot with
    | .ok d => pure (some d)
    | .error _ => pure none
  let glossaryDigest := AspergillusV2.Temper.CacheKey.sha256 glossaryText.toUTF8
  let cacheCtx? : Option (System.FilePath × ContentDigest × ContentDigest × ContentDigest) :=
    match binDig?, tcDig? with
    | some bd, some td => some (cacheDir, bd, td, glossaryDigest)
    | _, _ => none
  let isWorkerMode :=
    match rebuild, modSel with
    | .skipRebuild, .single _ | .skipRebuild, .batch _ => true
    | _, _ => false
  let preMemoRef ← IO.mkRef ({} : Std.HashMap String ContentDigest)
  let preProtDigest := AspergillusV2.Temper.CacheKey.computeProtectedRootsDigest
    (protectedClosureNames.map (·.toString))
  let mut uncachedRev : List String := []
  let mut preEnvDigestMap : Std.HashMap String ContentDigest := {}
  let mut preModKeyMap : Std.HashMap String ContentDigest := {}
  for modName in activeOrdered do
    match cacheCtx?, curMetaMap[modName]? with
    | some (cDir, binDig, tcDig, glossDig), some (_, _, imports, curBytes) =>
      let depDigests ←
        AspergillusV2Shell.TemperCacheOps.computeImportsOleanDigestsMemo
          preMemoRef curLoaded.searchPath imports
      let envDig := AspergillusV2.Temper.CacheKey.computeModuleEnvDigest
        binDig tcDig glossDig depDigests
      preEnvDigestMap := preEnvDigestMap.insert modName envDig
      if isWorkerMode then
        uncachedRev := modName :: uncachedRev
      else
        let rewDig := AspergillusV2.Temper.CacheKey.computeRewrittenOrBloatedDigest
          (curHoistMods.contains modName) (curBundleMods.contains modName) curBloatHotspots.toList
        let modKey := AspergillusV2.Temper.CacheKey.computeModuleCacheKey {
          aspergillusBinDigest     := binDig
          leanToolchainDigest      := tcDig
          depDigests               := depDigests
          moduleSourceDigest       := AspergillusV2.Temper.CacheKey.sha256 curBytes
          protectedRootsDigest     := preProtDigest
          rewrittenOrBloatedDigest := rewDig
          glossaryDigest           := glossDig
        }
        preModKeyMap := preModKeyMap.insert modName modKey
        if ← AspergillusV2Shell.TemperCacheOps.isModuleFixpointCached cDir modKey then
          pure ()
        else
          uncachedRev := modName :: uncachedRev
    | _, _ =>
      uncachedRev := modName :: uncachedRev
  let uncachedActiveOrdered := uncachedRev.reverse
  -- Plan shared-`.olean`-base batches:
  -- - Explicit `--module A[,B...]` always runs as a single in-process shared-base batch.
  -- - `--allModules` groups exact-import siblings and linearly chained `A → B` deps (≤ 6 mods)
  --   and runs independent batches across a bounded parallel pool (`4 × 4 = 16` active cores).
  let batches : List (List String) :=
    match modSel with
    | .single _ | .batch _ =>
      if uncachedActiveOrdered.isEmpty then [] else [uncachedActiveOrdered]
    | .allModules =>
      planSharedBaseBatches uncachedActiveOrdered importKeysMap localDepsMap 6
  let stageDir := workerStageDir curLoaded.disc.buildDir
  let mut pendingWrites : List (String × System.FilePath × ByteArray) := []
  match batches with
  | [] => pure ()
  | [singleBatch] =>
    match ← runBatchInProcess curLoaded.searchPath curLoaded.env roots protectedClosureNames
        curBloatHotspots glossaryText curMetaMap importKeysMap localDepsMap
        curHoistMods curBundleMods (cacheCtx?.map (·.1)) preEnvDigestMap singleBatch with
    | .error e =>
      return .temperRefused (mkRefusal "temper: " e
        (NonEmptyText.ofLiteral "inspect the failing module and rerun `aspergillus temper --check`"))
    | .ok writes =>
      pendingWrites := writes
  | manyBatches =>
    let _ ← (IO.FS.removeDirAll stageDir).toBaseIO
    match ← (IO.FS.createDirAll stageDir).toBaseIO with
    | .error e =>
      return .temperRefused (mkRefusal "temper: " s!"failed creating stage directory '{stageDir}': {e}"
        (NonEmptyText.ofLiteral "check filesystem permissions and rerun"))
    | .ok () => pure ()
    -- Bounded dynamic batch worker pool (zero lock-step stalls on slow batches).
    let batchesArr := manyBatches.toArray
    let nextIdx ← Std.Mutex.new (0 : Nat)
    let resultsArr ← Std.Mutex.new (Array.replicate batchesArr.size (none : Option String))
    let workerLoop : IO Unit := do
      let rec loop : Nat → IO Unit
        | 0 => pure ()
        | rem + 1 => do
          let idx ← nextIdx.atomically do
            let i ← get
            set (i + 1)
            pure i
          if h : idx < batchesArr.size then
            let batch := batchesArr[idx]
            let res ← runWorkerTemperBatch repoRoot batch
            match res with
            | .ok () => pure ()
            | .error msg =>
              resultsArr.atomically do
                let arr ← get
                set (arr.setIfInBounds idx (some msg))
            loop rem
          else
            pure ()
      loop batchesArr.size
    let numWorkers := Nat.min maxParallelTemperWorkers batchesArr.size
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
      for modName in uncachedActiveOrdered do
        match curMetaMap[modName]? with
        | none => pure ()
        | some (_, fp, _, origBytes) =>
          let sf := workerStageFile curLoaded.disc.buildDir modName
          match ← (IO.FS.readBinFile sf).toBaseIO with
          | .error _ => pure ()
          | .ok afterBytes =>
            if afterBytes != origBytes then
              pendingWrites := (modName, fp, afterBytes) :: pendingWrites
      pendingWrites := pendingWrites.reverse
      let _ ← (IO.FS.removeDirAll stageDir).toBaseIO
  -- Worker mode (`--module <Mod[,Mod...]> --no-rebuild`) writes strictly to disjoint stage files
  -- instead of mutating `<Mod>.lean` in place, keeping concurrent workers 100% race-free.
  match rebuild, modSel with
  | .skipRebuild, .single _ | .skipRebuild, .batch _ =>
    if !pendingWrites.isEmpty then
      let _ ← (IO.FS.createDirAll stageDir).toBaseIO
      for (modName, _, newBytes) in pendingWrites do
        let sf := workerStageFile curLoaded.disc.buildDir modName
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
        match certVerdict with
        | .unchangedExact | .entailedByBridge _ =>
          match cacheCtx? with
          | some (cDir, _, _, _) =>
            for modName in uncachedActiveOrdered do
              if let some modKey := preModKeyMap[modName]? then
                AspergillusV2Shell.TemperCacheOps.recordModuleFixpointClean cDir modKey
          | none => pure ()
        | .refused _ => pure ()
        return ← buildTemperAuditEvent repoRoot curLoaded targetMods roots.length certVerdict
    -- Atomically write all modified buffers to disk, tracking `snapshots` for full rollback on error.
    for (_, fp, newBytes) in pendingWrites do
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
            recordPostTemperStamps cacheCtx? postLoaded selectedMods targetMods enforcesNames
              curMetaMap uncachedActiveOrdered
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
          | .single _ | .batch _ =>
            let wanted := modSel.toList.map (·.raw)
            (selectTemperTargetModules loaded.disc.snapshot loaded.disc.checkedModules).filter
              (fun m => wanted.contains m.raw)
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
