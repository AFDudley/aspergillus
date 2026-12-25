import Lean.Data.Json
import AspergillusV2.Cli
import AspergillusV2.Certificate
import AspergillusV2.CstBudget
import AspergillusV2.Dedupe
import AspergillusV2.Machine.Slice0
import AspergillusV2.ReachabilityAndLedger
import AspergillusV2.ShellSupport
import AspergillusV2.Temper.Bundle
import AspergillusV2.Temper.BundleShrinkSupport
import AspergillusV2.Temper.ShrinkProof
import AspergillusV2.Temper.CacheKey
import AspergillusV2.Temper.GenericSop.RefinedPlan
import AspergillusV2.Types.NonEmpty
import AspergillusV2.Types.Values
import AspergillusV2.Types.Values.Count
import AspergillusV2.Types.Values.Digest
import AspergillusV2.Types.Domain
import AspergillusV2Shell.Store
import AspergillusV2Shell.Doctrine
import AspergillusV2Shell.ExternalTool
import AspergillusV2Shell.ContractionOps
import AspergillusV2Shell.CstBudgetOps
import AspergillusV2Shell.TemperOps
import AspergillusV2Shell.TemperLocalHoistOps
import AspergillusV2Shell.TemperBundleShrinkOps
import AspergillusV2Shell.TemperCstOps
import AspergillusV2Shell.TemperGenericSopOps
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
open AspergillusV2.CstBudget
open AspergillusV2.Dedupe
open AspergillusV2.Machine.Slice0
open AspergillusV2.ReachabilityAndLedger
open AspergillusV2.ShellSupport
open AspergillusV2.Temper.ShrinkProof
open AspergillusV2.Types
open AspergillusV2.Types.Values
open AspergillusV2.Types.Domain
open AspergillusV2.TypeDoctrine
open AspergillusV2.WorkspaceLayout
open AspergillusV2Shell.Store
open AspergillusV2Shell.Doctrine

private def resolveRepoPath (selection : RepoSelection) (pkgScope : PackageScope)
    (replayExternal : ExternalReplayPolicy) : IO Event := do
  let remedy := NonEmptyText.ofLiteral "pass an existing readable repository directory"
  match ← (IO.FS.realPath (System.FilePath.mk selection.rawPath)).toBaseIO with
  | .error e =>
    pure (.repoPathRefused (mkRefusal "repo path: " s!"cannot resolve repository path '{selection.rawPath}': {e}" remedy))
  | .ok abs =>
    match NonEmptyText.parse abs.toString with
    | .error e => pure (.repoPathRefused (mkRefusal "repo path: " e remedy))
    | .ok path => pure (.repoPathResolved { path, pkgScope, replayExternal })

private def runDoctrine (repo : TargetRepo) : IO Event := do
  let remedy := NonEmptyText.ofLiteral "inspect the repository build graph and rerun"
  match ← (runDoctrineCheck.run repo).run with
  | .error r => pure (.doctrineRefused r)
  | .ok (.violations []) =>
    pure (.doctrineRefused (mkRefusal "doctrine: " "violations outcome carried no violations" remedy))
  | .ok (.violations (v :: vs)) => pure (.doctrineViolations ⟨v, vs⟩)
  | .ok (.clean summary) => pure (.doctrineClean summary.toCleanReport)

private def cloneFindingsForMod {α : Type} (plannedSet : Std.HashSet String) (modName : String)
    (kind : TemperFindingKind) (toViol : α → ViolationKind)
    (membersOf : α → List CloneMember) (groups : List α) : List TemperFinding :=
  groups.filterMap fun g =>
    if ((membersOf g).find? fun m => plannedSet.contains m.moduleName.raw).map
        (·.moduleName.raw) == some modName then
      let v := toViol g
      some { kind := kind, target := v.target, detail := v.detail }
    else none

private def buildTemperPlan (loaded : LoadedRepoEnv)
    (targetMods : List NonEmptyText) (protectedRootCount : Nat) (certVerdict : CertVerdict)
    (protectedClosureNames : List Lean.Name)
    (plannedWrites : List (String × System.FilePath × ByteArray))
    (extraDiags : List NonEmptyText := [])
    (precomputedDedupe? : Option DedupeReport := none) : IO TemperPlan := do
  let snap := loaded.disc.snapshot
  let dedupeRep :=
    match precomputedDedupe? with
    | some r => r
    | none   => analyzeDedupe loaded.env targetMods
  let cstPaths : List System.FilePath :=
    ((loaded.disc.modToRelPath.toList.map (·.2)).mergeSort (· ≤ ·)).map fun rel =>
      loaded.disc.pkgRoot / System.FilePath.mk rel
  let (cstCloneCount, cstDiags) ←
    match ← AspergillusV2Shell.ContractionOps.analyzeCstClonesFiles cstPaths with
    | .ok rep => pure (rep.tacticClones.length + rep.fixtureClones.length, ([] : List NonEmptyText))
    | .error e => pure (0, [mkDiag "cstClones: " e])
  let deadEntries :=
    findDeadPrivateDeclEntries loaded.env targetMods loaded.disc.checkedModules
      (protectedNameSetOf protectedClosureNames)
  let plannedSet : Std.HashSet String :=
    plannedWrites.foldl (fun s (m, _, _) => s.insert m) {}
  let plannedEdits : List PlannedEdit :=
    plannedWrites.map fun (modName, _, _) =>
      let modNe := NonEmptyText.ofOr "<mod>" modName
      let relRaw := match loaded.disc.modToRelPath[modName]? with
        | some r => r
        | none   => modName
      let defFs := cloneFindingsForMod plannedSet modName .duplicateDef
        defCloneGroupToViolation (·.members) dedupeRep.exactDefClones
      let thmFs := cloneFindingsForMod plannedSet modName .duplicateTheorem
        thmCloneGroupToViolation (·.members) dedupeRep.exactTheoremClones
      let deadFs :=
        (deadEntries.filter fun e => e.moduleName.raw == modName).map DeadPrivateEntry.toFinding
      let findings : NonEmpty TemperFinding :=
        match defFs ++ thmFs ++ deadFs with
        | f :: fs => ⟨f, fs⟩
        | [] =>
          .singleton {
            kind   := .plannedEdit
            target := modNe
            detail := NonEmptyText.ofOr "temper: "
              s!"module '{modName}' has machine-applicable temper edits ({relRaw})"
          }
      { moduleName := modNe, relPath := NonEmptyText.ofOr "<rel>" relRaw, findings := findings }
  let summary : TemperSummary := {
    packageName             := snap.packageName
    dedupeDefClones         := FiniteCount.saturate dedupeRep.exactDefClones.length
    dedupeTheoremClones     := FiniteCount.saturate dedupeRep.exactTheoremClones.length
    stitchAbstractions      := FiniteCount.saturate dedupeRep.stitchAbstractions.length
    cstCloneGroups          := FiniteCount.saturate cstCloneCount
    proofBloatHotspots      := FiniteCount.saturate dedupeRep.proofBloatHotspots.length
    proofBloatHotspotsTotal := dedupeRep.proofBloatHotspotsTotal
    contractionCandidates   := FiniteCount.saturate deadEntries.length
    protectedRoots          := FiniteCount.saturate protectedRootCount
    certVerdict             := certVerdict
    diagnostics             := extraDiags ++ cstDiags
  }
  pure { summary := summary, plannedEdits := plannedEdits }

private def readEnforcesNames (loaded : LoadedRepoEnv) :
    IO (List Lean.Name × List NonEmptyText) := do
  let pkgInvPath := loaded.disc.pkgRoot / "docs" / "invariants.md"
  let (invariantsMdPath, probeRes) ← do
    match ← AspergillusV2Shell.ExternalTool.probePath pkgInvPath with
    | .ok .absent =>
      if loaded.disc.pkgRoot != loaded.disc.repoRoot then
        let repoInvPath := loaded.disc.repoRoot / "docs" / "invariants.md"
        pure (repoInvPath, ← AspergillusV2Shell.ExternalTool.probePath repoInvPath)
      else
        pure (pkgInvPath, .ok .absent)
    | res => pure (pkgInvPath, res)
  match probeRes with
  | .ok .absent => pure ([], [])
  | .ok .regularFile | .ok .symlink =>
    match ← (IO.FS.readFile invariantsMdPath).toBaseIO with
    | .ok _ => pure (extractEnforcesDeclNames loaded.env loaded.disc.checkedModules, [])
    | .error e => pure ([], [mkDiag "invariants.md: " s!"failed reading '{invariantsMdPath}': {e}"])
  | .ok .directory | .ok .other =>
    pure ([], [mkDiag "invariants.md: " s!"unexpected non-file at '{invariantsMdPath}'"])
  | .error e =>
    pure ([], [mkDiag "invariants.md: " s!"failed probing '{invariantsMdPath}': {e}"])

private def rollbackFileSnapshots (snaps : List (System.FilePath × ByteArray)) : IO Unit := do
  for (fp, origBytes) in snaps do
    let _ ← (IO.FS.writeBinFile fp origBytes).toBaseIO

private def readOptionalGlossary (pkgRoot repoRoot : System.FilePath) : IO (String × List NonEmptyText) := do
  let roots := if pkgRoot == repoRoot then [pkgRoot] else [pkgRoot, repoRoot]
  let mut diags : List NonEmptyText := []
  for base in roots do
    for rel in [System.FilePath.mk "glossary.md", System.FilePath.mk "docs" / "glossary.md"] do
      let p := base / rel
      match ← AspergillusV2Shell.ExternalTool.probePath p with
      | .ok .regularFile | .ok .symlink =>
        match ← (IO.FS.readFile p).toBaseIO with
        | .ok txt => return (txt, diags)
        | .error e =>
          diags := mkDiag "glossary: " s!"failed reading '{p}': {e}" :: diags
      | .ok .absent => pure ()
      | .ok .directory | .ok .other =>
        diags := mkDiag "glossary: " s!"unexpected non-file at '{p}'" :: diags
      | .error e =>
        diags := mkDiag "glossary: " s!"failed probing '{p}': {e}" :: diags
  return ("", diags.reverse)

private def runBundleSpecsByNamespace (baseEnv preEnv : Lean.Environment)
    (modName relPath : String) (modNe : NonEmptyText)
    (protectedClosureNames : List Lean.Name) (glossaryText : String)
    (synth : Lean.Environment → List Lean.Name → List ParsedCommand → SourceBytes → List Lean.Name →
      List AspergillusV2.Temper.Bundle.ConceptBundleSpec)
    (src : SourceBytes) : IO (SourceBytes × List Lean.Name × List NonEmptyText) := do
  let initCmds ←
    match ← AspergillusV2Shell.TemperOps.parseCommandsWithSpans baseEnv relPath src with
    | .ok (_, cs) => pure cs
    | .error e => return (src, [], [mkDiag "bundle-parse: " s!"'{relPath}': {e}"])
  let initSpecs := synth preEnv [modName.toName] initCmds src protectedClosureNames
  if initSpecs.isEmpty then
    return (src, [], [])
  let namespaces := (initSpecs.map (·.targetNamespace)).eraseDups
  let mut cur := src
  let mut rewritten : List Lean.Name := []
  let mut diags : List NonEmptyText := []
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
        | .error e =>
          diags := mkDiag "bundle-reparse: " s!"'{relPath}' ({ns}): {e}" :: diags
          pure []
    let nsSpecs := specs.filter fun s => s.targetNamespace == ns
    if !nsSpecs.isEmpty then
      match ← AspergillusV2Shell.TemperBundleShrinkOps.runBundlePass
          baseEnv relPath cur nsSpecs glossaryText ns [modNe] with
      | .ok rep =>
        if rep.afterSource.raw != cur.raw then
          cur := rep.afterSource
          rewritten := rewritten ++ rep.rewrittenDecls
        for r in rep.results do
          match r with
          | .planned _ => pure ()
          | .skipped idx nm detail =>
            let msg := s!"'{relPath}' ({ns}) concept {idx.val} '{nm}': skipped: {detail.raw}"
            diags := mkDiag "bundle: " msg :: diags
      | .error e =>
        -- Fail closed per bundle group while explicitly recording the diagnostic.
        diags := mkDiag "bundle: " s!"'{relPath}' ({ns}): {e}" :: diags
  return (cur, rewritten, diags.reverse)

private def runAutoBundlePass (baseEnv preEnv : Lean.Environment)
    (modName relPath : String) (modNe : NonEmptyText)
    (protectedClosureNames : List Lean.Name) (glossaryText : String)
    (src : SourceBytes) : IO (SourceBytes × List Lean.Name × List NonEmptyText) := do
  let (afterStruct, rwStruct, diagsStruct) ← runBundleSpecsByNamespace baseEnv preEnv modName relPath modNe
    protectedClosureNames glossaryText
    (fun e ms cs s ps => AspergillusV2.Temper.Bundle.synthesizeStructBundleSpecs e ms cs s ps) src
  let (afterPremise, rwPremise, diagsPremise) ← runBundleSpecsByNamespace baseEnv preEnv modName relPath modNe
    protectedClosureNames glossaryText
    (fun e ms cs s ps => AspergillusV2.Temper.Bundle.synthesizePremiseBundleSpecs e ms cs s ps) afterStruct
  return (afterPremise, rwStruct ++ rwPremise, diagsStruct ++ diagsPremise)

private def protectedClosureNamesOf (loaded : LoadedRepoEnv)
    (targetMods : List NonEmptyText) (roots : List ProtectedRoot)
    (closure : ProtectedClosure) : List Lean.Name :=
  let vc := collectProtectedLocalCone loaded.env roots loaded.disc.checkedModules
  let es := AspergillusV2.Temper.Bundle.collectExternallyDestructuredStructs
    loaded.env targetMods loaded.disc.checkedModules
  (AspergillusV2.Temper.BundleShrinkSupport.splitProtectedDefNames
    loaded.env (closure.members ++ vc) es).1

private def computeProtectedClosureNames (loaded : LoadedRepoEnv)
    (targetMods : List NonEmptyText) (enforcesNames : List Lean.Name) : List Lean.Name :=
  let rs := collectProtectedRoots loaded.env enforcesNames
  let cl := computeProtectedClosure loaded.env rs
  protectedClosureNamesOf loaded targetMods rs cl

private def recordPostTemperStamps
    (cacheCtx? : Option (System.FilePath × ContentDigest × ContentDigest × ContentDigest))
    (postLoaded : LoadedRepoEnv)
    (selectedMods : List NonEmptyText)
    (targetMods : List NonEmptyText)
    (postProtNames : List Lean.Name)
    (curMetaMap : Std.HashMap String (String × System.FilePath × Array Lean.Import × ByteArray))
    (processedMods : List String) : IO (List NonEmptyText × Option DedupeReport) := do
  if processedMods.isEmpty then
    return ([], none)
  let some (cacheDir, binDig, tcDig, glossDig) := cacheCtx?
    | return ([], none)
  let postProtDigest := AspergillusV2.Temper.CacheKey.computeProtectedRootsDigest
    (postProtNames.map (·.toString))
  let postDeadEntries := findDeadPrivateDeclEntries postLoaded.env selectedMods
    postLoaded.disc.checkedModules (protectedNameSetOf postProtNames)
  let postDeadMods : Std.HashSet String :=
    postDeadEntries.foldl (fun s e => s.insert e.moduleName.raw) {}
  let postDedupe := analyzeDedupe postLoaded.env selectedMods
  let postHoistMods :=
    AspergillusV2.Temper.BundleShrinkSupport.hoistCandidateModsFromDedupe postLoaded.env selectedMods postDedupe
  let postStructBundleMods :=
    AspergillusV2.Temper.Bundle.detectBundleCandidateModules postLoaded.env selectedMods postProtNames
  let postPremiseBundleMods :=
    AspergillusV2.Temper.Bundle.detectPremiseBundleCandidateModules postLoaded.env selectedMods postProtNames
  let postBundleMods : Std.HashSet String :=
    postPremiseBundleMods.fold (init := postStructBundleMods) fun s m => s.insert m
  let postBloat : Std.HashSet String :=
    postDedupe.proofBloatHotspots.foldl (init := {}) fun s h => s.insert h.declName.raw
  let postMemoRef ← IO.mkRef ({} : Std.HashMap String ContentDigest)
  let mut diags : List NonEmptyText := []
  for modName in processedMods do
    if postDeadMods.contains modName then
      continue
    match curMetaMap[modName]? with
    | none => pure ()
    | some (relPath, fp, fallbackImports, _) =>
      match ← (IO.FS.readBinFile fp).toBaseIO with
      | .error e =>
        diags := mkDiag "stamp-read: " s!"failed reading '{relPath}': {e}" :: diags
      | .ok postBytes =>
        let imports ←
          match SourceBytes.parse postBytes with
          | .ok sb =>
            match ← AspergillusV2Shell.TemperOps.parseModuleImports relPath sb with
            | .ok imps => pure imps
            | .error e =>
              diags := mkDiag "stamp-imports: " s!"'{relPath}': {e}" :: diags
              pure fallbackImports
          | .error e =>
            diags := mkDiag "stamp-source: " s!"'{relPath}': {e}" :: diags
            pure fallbackImports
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
  let reusableDedupe? :=
    if selectedMods.length == targetMods.length then some postDedupe else none
  return (diags.reverse, reusableDedupe?)

private def temperSingleFilePass (searchPath : Lean.SearchPath)
    (preEnv : Lean.Environment)
    (modUnfoldTargets : Std.HashMap String (Std.HashSet Lean.Name))
    (protectedRoots : List ProtectedRoot)
    (protectedClosureNames : List Lean.Name)
    (protectedDefNames : Std.HashSet String)
    (bloatHotspotNames : Std.HashSet String)
    (glossaryText : String)
    (modName relPath : String) (imports : Array Lean.Import)
    (runHoist runBundle : Bool)
    (preloadedBaseEnv? : Option Lean.Environment)
    (declCacheCtx? : Option (System.FilePath × ContentDigest))
    (curCmds? : Option (List ParsedCommand))
    (curRaw : ByteArray) :
    IO (Except String (ByteArray × Lean.Environment × Option Lean.Environment × List NonEmptyText)) := do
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
  let modConsts := AspergillusV2.Temper.GenericSop.moduleConstsFromEnv preEnv modName
  let (preBuiltElab, modProtectedRoots) :=
    AspergillusV2.Temper.BundleShrinkSupport.mkPrebuiltBaselineElab baseEnv preEnv modConsts protectedRoots
  let extUnfoldedDefs :=
    AspergillusV2.Temper.BundleShrinkSupport.collectExternallyUnfoldedDecls preEnv modName modUnfoldTargets
  let protectedNameSet : Std.HashSet String :=
    protectedClosureNames.foldl (fun s n => s.insert n.toString) {}
  -- Pass 0.5: `SopRefinedEquiv` factoring directly over `InductiveVal`/`ConstructorVal` (`numIndices = 0`).
  -- Runs first while `preEnv` and `curSrc` are 100% synchronized (`ConstantInfo` + `declRangeExt`),
  -- so unified `SopRefinedEquiv` combinators take priority over ad-hoc single-def hoisting.
  let (afterSop, sopRewritten, sopDiags) ←
    match ← AspergillusV2Shell.TemperGenericSopOps.applyGenericSopPass
        baseEnv preEnv modName relPath curSrc protectedNameSet protectedDefNames with
    | .ok (nextSrc, sopRep) =>
      let rwDecls := sopRep.accepted.flatMap fun p => p.edits.map (·.declName.raw)
      let diags := sopRep.skipped.map fun
        | .indexedInductive ty =>
          mkDiag "generic-sop-indexed: " s!"'{relPath}': refused indexed family '{ty.raw}'"
        | .recursiveInductive ty =>
          mkDiag "generic-sop: " s!"'{relPath}': skipped recursive inductive '{ty.raw}'"
        | .protectedDecl decl =>
          mkDiag "generic-sop: " s!"'{relPath}': skipped protected declaration '{decl.raw}'"
        | .insufficientGroupSize n =>
          mkDiag "generic-sop: " s!"'{relPath}': skipped insufficient group size ({n.val})"
        | .nonMatchingShape decl =>
          mkDiag "generic-sop: " s!"'{relPath}': skipped non-matching shape '{decl.raw}'"
        | .alreadyFactored ty =>
          mkDiag "generic-sop: " s!"'{relPath}': skipped already factored '{ty.raw}'"
        | .patchOverlap =>
          mkDiag "generic-sop: " s!"'{relPath}': skipped patch overlap"
        | .nonShrinking =>
          mkDiag "generic-sop: " s!"'{relPath}': skipped non-shrinking plan"
        | .elabRejected detail =>
          mkDiag "generic-sop: " s!"'{relPath}': {detail.raw}"
      pure (nextSrc, rwDecls, diags)
    | .error e =>
      pure (curSrc, [], [mkDiag "generic-sop: " s!"'{relPath}': {e}"])
  let needLocalOrHoist ←
    if runHoist then pure true
    else
      let afterSopCmds ←
        match (if afterSop.raw == curSrc.raw then curCmds? else none) with
        | some cmds => pure cmds
        | none =>
          match ← AspergillusV2Shell.TemperOps.parseCommandsWithSpans baseEnv relPath afterSop with
          | .ok (_, cmds) => pure cmds
          | .error e => return .error s!"cannot parse '{relPath}': {e}"
      pure (AspergillusV2.Temper.BundleShrinkSupport.moduleNeedsLocalPass
        preEnv modName afterSopCmds protectedRoots)
  -- Pass 1 & 2: skip Local/Hoist completely when the module has zero Local/Hoist candidates;
  -- reuse compiled `preEnv` as baseline when `afterSop` is unchanged (zero redundant elaboration).
  let localPreElab? :=
    if afterSop.raw == curSrc.raw then some preBuiltElab else none
  let (afterLocalHoist, localHoistRewritten, localHoistDiags) ←
    if needLocalOrHoist then
      match ← AspergillusV2Shell.TemperLocalHoistOps.applyLocalAndHoistFixpoint
          baseEnv modNe relPath afterSop modProtectedRoots [modNe] runHoist
          localPreElab? none extUnfoldedDefs with
      | .ok (nextSrc, _, _, _, rwNames, lhDiags) => pure (nextSrc, rwNames, lhDiags)
      | .error e => return .error s!"Local/Hoist failed on '{relPath}': {e}"
    else
      pure (afterSop, {}, [])
  -- Pass 3: automatic Fca -> ConceptBundleSpec structure & premise bundling.
  let (afterBundle, bundleRewritten, bundleDiags) ←
    if runBundle then
      runAutoBundlePass baseEnv preEnv modName relPath modNe
        protectedClosureNames glossaryText afterLocalHoist
    else
      pure (afterLocalHoist, [], [])
  -- Pass 3.5: pure-Lean CstClones fixture contraction (zero extra full-file elaboration; tactic
  -- clones reuse Pass 4's already-collected InfoTree goal infos at Pass 4.5 below).
  let existingModDecls := AspergillusV2.Temper.Hoist.collectModuleDeclNames preEnv modName
  let cstPreConsts? :=
    if afterBundle.raw == curSrc.raw then some modConsts else none
  let cstSkipDiag :
      AspergillusV2.Temper.CstContract.CstContractSkippedReason → NonEmptyText := fun
    | .collision =>
      mkDiag "cst-contract: " s!"'{relPath}': skipped helper name collision"
    | .protectedSite =>
      mkDiag "cst-contract: " s!"'{relPath}': skipped protected clone site"
    | .noParameterizableDiff =>
      mkDiag "cst-contract: " s!"'{relPath}': skipped group with no parameterizable diff"
    | .singleModuleRequired =>
      mkDiag "cst-contract: " s!"'{relPath}': skipped cross-module clone group"
    | .elabRejected detail =>
      mkDiag "cst-contract: " s!"'{relPath}': {detail.raw}"
  let (afterCst, cstRewritten, cstDiags) ←
    match ← AspergillusV2Shell.TemperCstOps.applyCstCloneContractionPass
        baseEnv relPath afterBundle protectedNameSet existingModDecls
        AspergillusV2.Dedupe.CstClones.defaultMinTacticCstNodes
        AspergillusV2.Dedupe.CstClones.defaultMinFixtureCstNodes
        cstPreConsts? true false none with
    | .ok (nextSrc, cstRep) =>
      let rwSites := cstRep.accepted.flatMap fun p => p.sites.map (·.declName.raw)
      pure (nextSrc, rwSites, cstRep.skipped.map cstSkipDiag)
    | .error e =>
      pure (afterBundle, [], [mkDiag "cst-contract: " s!"'{relPath}': {e}"])
  let rewrittenOrBloated : Std.HashSet String :=
    let withLocal := localHoistRewritten.fold (init := bloatHotspotNames) fun s nm => s.insert nm
    let withBundle := bundleRewritten.foldl (init := withLocal) fun s nm => s.insert nm.toString
    let withCst := cstRewritten.foldl (init := withBundle) fun s nm => s.insert nm
    sopRewritten.foldl (init := withCst) fun s nm => s.insert nm
  -- Pass 4: two-phase parallel per-command GoalProofClass-driven Temper.ShrinkProof + zero-oracle
  -- dead-private batch deletion (verified once by `Trampoline`'s final `lake build` + `Certificate`
  -- with atomic rollback) + isolated single-command targeted contraction.
  -- Protected theorem proof bodies may shrink (preserving exact types & `afterAxioms ⊆ beforeAxioms`),
  -- while non-theorem `protectedDefNames` are never altered.
  let (afterShrink, validPostEnv?, shrinkConsts, shrinkGoalInfos, shrinkDiags) ←
    match ← AspergillusV2Shell.TemperBundleShrinkOps.runShrinkProofPassWithGoalInfos
        baseEnv relPath afterCst 200000 true protectedNameSet rewrittenOrBloated false
        maxIntraFileProbeThreads declCacheCtx? protectedDefNames 4 true with
    | .ok (rep, pEnv?, endConsts, gis) =>
      let diags := rep.rejected.map fun r =>
        let rs := String.intercalate "," (r.reasons.map fun
          | .nonStandardAxiom      => "nonStandardAxiom"
          | .cstNotStrictlySmaller => "cstNotStrictlySmaller"
          | .dagExploded           => "dagExploded"
          | .heartbeatExceeded     => "heartbeatExceeded")
        let spanStr := s!"[{r.span.startByte.val}..{r.span.endByte.val}]"
        mkDiag "shrink-proof: " s!"'{relPath}' {spanStr} '{r.tactic.render.raw}': rejected ({rs})"
      pure (rep.afterSource, pEnv?, endConsts, gis, diags)
    | .error e => return .error s!"ShrinkProof failed on '{relPath}': {e}"
  -- Pass 4.5: pure-Lean CstClones tactic contraction reusing Pass 4's InfoTree goal infos when
  -- `validPostEnv?` is available, or re-elaborating lazily on eligible tactic clones when Pass 4
  -- edited the file (`validPostEnv? = none`).
  let runTacticCst :=
    match validPostEnv? with
    | some _ => !shrinkGoalInfos.isEmpty
    | none   => true
  let preGoalInfos? :=
    validPostEnv?.map fun pEnv => (pEnv, shrinkConsts, shrinkGoalInfos)
  let (finalSrc, finalPostEnv?, tacticCstDiags) ←
    if !runTacticCst then
      pure (afterShrink, validPostEnv?, [])
    else
      match ← AspergillusV2Shell.TemperCstOps.applyCstCloneContractionPass
          baseEnv relPath afterShrink protectedNameSet existingModDecls
          AspergillusV2.Dedupe.CstClones.defaultMinTacticCstNodes
          AspergillusV2.Dedupe.CstClones.defaultMinFixtureCstNodes
          (some shrinkConsts) false true preGoalInfos? with
      | .ok (nextSrc, cstRep) =>
        let nextEnv? := if nextSrc.raw == afterShrink.raw then validPostEnv? else none
        pure (nextSrc, nextEnv?, cstRep.skipped.map cstSkipDiag)
      | .error e =>
        pure (afterShrink, validPostEnv?, [mkDiag "cst-contract: " s!"'{relPath}': {e}"])
  let allDiags :=
    sopDiags ++ localHoistDiags ++ bundleDiags ++ cstDiags ++ shrinkDiags ++ tacticCstDiags
  return .ok (finalSrc.raw, baseEnv, finalPostEnv?, allDiags)

private def workerStageDir (buildDir : System.FilePath) : System.FilePath :=
  buildDir / "aspergillus-temper-stage"

private def workerStageFile (buildDir : System.FilePath) (modName : String) : System.FilePath :=
  workerStageDir buildDir / (modName ++ ".lean")

private def runWorkerTemperBatch (repoRoot : System.FilePath) (pkgScope : PackageScope)
    (batch : List String) : IO (Except String (List NonEmptyText)) := do
  let batchArg := String.intercalate "," batch
  let pkgArgs : Array String :=
    match pkgScope with
    | .repoRoot => #[]
    | .subDir sub => #["--package", sub.raw]
  let args := #["--json", "temper", "--module", batchArg, "--no-rebuild"] ++ pkgArgs ++ #[repoRoot.toString]
  match ← AspergillusV2Shell.ExternalTool.runTool .aspergillusSelf args .probeExitStatus (some repoRoot) with
  | .error e =>
    return .error s!"failed spawning isolated temper worker for '{batchArg}': {e}"
  | .ok (.exitedZero stdout _) =>
    match Lean.Json.parse stdout.trimAscii.toString with
    | .error e =>
      return .error s!"isolated temper worker for '{batchArg}' emitted malformed JSON: {e}"
    | .ok j =>
      match j.getObjVal? "diagnostics" with
      | .error e =>
        return .error s!"isolated temper worker for '{batchArg}' JSON missing 'diagnostics': {e}"
      | .ok (.arr arr) =>
        match arr.toList.mapM (fun item => item.getStr? >>= NonEmptyText.parse) with
        | .error e =>
          return .error s!"isolated temper worker for '{batchArg}' invalid 'diagnostics' entry: {e}"
        | .ok workerDiags =>
          return .ok workerDiags
      | .ok _ =>
        return .error s!"isolated temper worker for '{batchArg}' JSON 'diagnostics' is not an array"
  | .ok (.exitedNonZero code stdout stderr) =>
    let detail := (stderr ++ "\n" ++ stdout).trimAscii.toString
    return .error s!"isolated temper worker for '{batchArg}' exited {code}: {detail}"

/-- Parse one module's commands, trying the cheapest parser environment first: the already-loaded
    repository env, then one shared `Init` parser env (`initEnvRef`), then the module's own imports.
    Each step runs only when the previous one reports a parse error. -/
private def parseModuleCommandsWithFallback (loaded : LoadedRepoEnv)
    (initEnvRef : IO.Ref (Option Lean.Environment)) (relPath : String) (sb : SourceBytes) :
    ExceptT String IO (List ParsedCommand) := do
  let preload (imports : Array Lean.Import) : ExceptT String IO Lean.Environment :=
    ExceptT.mk <| AspergillusV2Shell.TemperOps.preloadEnvWithParsers loaded.searchPath imports
  let parseWith (env : Lean.Environment) : ExceptT String IO (List ParsedCommand) := do
    let (_, cmds) ← ExceptT.mk <|
      AspergillusV2Shell.TemperOps.parseCommandsWithSpans env relPath sb
    return cmds
  try parseWith loaded.env
  catch _ : String =>
    let initEnv ←
      match ← initEnvRef.get with
      | some e => pure e
      | none =>
        let e ← preload #[{ module := `Init }]
        initEnvRef.set (some e)
        pure e
    try parseWith initEnv
    catch _ : String =>
      let imports ← ExceptT.mk <| AspergillusV2Shell.TemperOps.parseModuleImports relPath sb
      parseWith (← preload imports)

/-- `unfold`/`delta`/`simp`/`rw` targets of every checked module. Commands already in `parsedCmds`
    are reused; other modules are parsed here, with in-memory sources from `metaMap` taking
    priority over the files on disk. -/
private def collectModUnfoldTargets (loaded : LoadedRepoEnv)
    (initEnvRef : IO.Ref (Option Lean.Environment))
    (parsedCmds : Std.HashMap String (List ParsedCommand))
    (metaMap : Std.HashMap String (String × System.FilePath × Array Lean.Import × ByteArray)) :
    IO (Std.HashMap String (Std.HashSet Lean.Name) × List NonEmptyText) := do
  let mut targets : Std.HashMap String (Std.HashSet Lean.Name) := {}
  let mut diags : List NonEmptyText := []
  for (modName, relPath) in loaded.disc.modToRelPath.toList do
    let parsed ← ExceptT.run do
      if let some cmds := parsedCmds[modName]? then
        return cmds
      let bytes ←
        match metaMap[modName]? with
        | some (_, _, _, bs) => pure bs
        | none =>
          match ← (IO.FS.readBinFile (loaded.disc.pkgRoot / System.FilePath.mk relPath)).toBaseIO with
          | .ok bs => pure bs
          | .error e => throw s!"{e}"
      let sb ← ExceptT.mk <| pure (SourceBytes.parse bytes)
      parseModuleCommandsWithFallback loaded initEnvRef relPath sb
    match parsed with
    | .ok cmds =>
      targets := targets.insert modName
        (AspergillusV2.Temper.BundleShrinkSupport.collectTacticUnfoldTargets cmds)
    | .error e => diags := mkDiag "unfold-targets: " s!"'{relPath}': {e}" :: diags
  return (targets, diags.reverse)

/-- Execute one shared-`.olean`-base batch in-process:
    - Sibling modules sharing the exact same normalized import tuple reuse ONE immutable `baseEnv`.
    - Linearly chained modules (`imports(B) == imports(A) ∪ {A}`) reuse `postEnv_A.setMainModule B`
      directly when `A` produced a verified matching `postEnv_A`.
    Returns `(modName, filePath, newBytes)` entries for modified modules. -/
private def runBatchInProcess
    (searchPath : Lean.SearchPath)
    (preEnv : Lean.Environment)
    (modUnfoldTargets : Std.HashMap String (Std.HashSet Lean.Name))
    (roots : List ProtectedRoot)
    (protectedClosureNames : List Lean.Name)
    (protectedDefNames : Std.HashSet String)
    (bloatHotspotNames : Std.HashSet String)
    (glossaryText : String)
    (metaMap : Std.HashMap String (String × System.FilePath × Array Lean.Import × ByteArray))
    (importKeysMap : Std.HashMap String (List (Lean.Name × Bool)))
    (localDepsMap : Std.HashMap String (List String))
    (hoistMods bundleMods : Std.HashSet String)
    (cacheDir? : Option System.FilePath)
    (envDigestMap : Std.HashMap String ContentDigest)
    (parsedCmds : Std.HashMap String (List ParsedCommand))
    (batch : List String) :
    IO (Except String (List (String × System.FilePath × ByteArray) × List NonEmptyText)) := do
  let mut sharedBase? : Option (List (Lean.Name × Bool) × Lean.Environment) := none
  let mut prevChain? : Option (String × Lean.Environment) := none
  let mut modifiedRev : List (String × System.FilePath × ByteArray) := []
  let mut diags : List NonEmptyText := []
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
      match ← temperSingleFilePass searchPath preEnv modUnfoldTargets roots protectedClosureNames protectedDefNames
          bloatHotspotNames glossaryText modName relPath imports
          (hoistMods.contains modName) (bundleMods.contains modName)
          preloadedBaseEnv? declCacheCtx? parsedCmds[modName]? origBytes with
      | .error e => return .error e
      | .ok (newBytes, usedBaseEnv, validPostEnv?, modDiags) =>
        diags := modDiags.reverse ++ diags
        if !usedChained && sharedBase?.isNone then
          sharedBase? := some (modKey, usedBaseEnv)
        prevChain? := validPostEnv?.map (fun e => (modName, e))
        if newBytes != origBytes then
          modifiedRev := (modName, fp, newBytes) :: modifiedRev
  return .ok (modifiedRev.reverse, diags.reverse)

private structure PlannedTemperRun where
  plan            : TemperPlan
  curLoaded       : LoadedRepoEnv
  enforcesNames   : List Lean.Name
  preClosure      : ProtectedClosure
  snapshots       : List (System.FilePath × ByteArray)
  curMetaMap      : Std.HashMap String (String × System.FilePath × Array Lean.Import × ByteArray)
  curDeadPrivMods : Std.HashSet String
  uncachedActive  : List String
  cacheCtx?       : Option (System.FilePath × ContentDigest × ContentDigest × ContentDigest)
  preModKeyMap    : Std.HashMap String ContentDigest
  pendingWrites   : List (String × System.FilePath × ByteArray)
  diags           : List NonEmptyText

private def modNameForFilePath
    (metaMap : Std.HashMap String (String × System.FilePath × Array Lean.Import × ByteArray))
    (fp : System.FilePath) : Option String :=
  (metaMap.toList.find? fun (_, (_, p, _, _)) => p == fp).map (·.1)

private def planTemper (repoRoot : System.FilePath) (preLoaded : LoadedRepoEnv)
    (tMode : TemperMode) (modSel : ModuleSelection) (rebuild : RebuildPolicy) :
    IO (Except Refusal PlannedTemperRun) := do
  let pkgRoot := preLoaded.disc.pkgRoot
  let pkgScope := preLoaded.disc.pkgScope
  let isCheckOnly := tMode == .checkOnly
  let mut diags : List NonEmptyText := []
  let targetMods := selectTemperTargetModules preLoaded.disc.snapshot preLoaded.disc.checkedModules
  let (enforcesNames, enforcesDiags) ← readEnforcesNames preLoaded
  diags := diags ++ enforcesDiags
  let roots := collectProtectedRoots preLoaded.env enforcesNames
  let preClosure := computeProtectedClosure preLoaded.env roots
  let valueCone := collectProtectedLocalCone preLoaded.env roots preLoaded.disc.checkedModules
  let extStructs := AspergillusV2.Temper.Bundle.collectExternallyDestructuredStructs
    preLoaded.env targetMods preLoaded.disc.checkedModules
  let (protectedClosureNames, protectedDefNames) :=
    AspergillusV2.Temper.BundleShrinkSupport.splitProtectedDefNames preLoaded.env (preClosure.members ++ valueCone) extStructs
  let (glossaryText, glossaryDiags) ← readOptionalGlossary pkgRoot repoRoot
  diags := diags ++ glossaryDiags
  let targetSet : Std.HashSet String := targetMods.foldl (fun s m => s.insert m.raw) {}
  -- Filter to single module or comma-separated batch when `--module` is supplied.
  let selectedMods ←
    match modSel with
    | .allModules => pure targetMods
    | .single _ | .batch _ =>
      let req := modSel.toList
      match req.find? (fun m => !targetMods.any (fun t => t.raw == m.raw)) with
      | some bad =>
        return .error (mkRefusal "temper: "
          s!"module '{bad.raw}' is not a temper target module"
          (NonEmptyText.ofLiteral "pass a module belonging to a pure library of this repository"))
      | none => pure req
  -- Single authoritative static analysis from `preLoaded.env` (zero extra `importModules` calls).
  let protectedNameSet := protectedNameSetOf protectedClosureNames
  let deadEntries := findDeadPrivateDeclEntries preLoaded.env selectedMods
    preLoaded.disc.checkedModules protectedNameSet
  let deadPrivMods : Std.HashSet String :=
    deadEntries.foldl (fun s e => s.insert e.moduleName.raw) {}
  let dedupeRep := analyzeDedupe preLoaded.env selectedMods
  let hoistMods :=
    AspergillusV2.Temper.BundleShrinkSupport.hoistCandidateModsFromDedupe preLoaded.env selectedMods dedupeRep
  let structBundleMods :=
    AspergillusV2.Temper.Bundle.detectBundleCandidateModules preLoaded.env selectedMods protectedClosureNames
  let premiseBundleMods :=
    AspergillusV2.Temper.Bundle.detectPremiseBundleCandidateModules preLoaded.env selectedMods protectedClosureNames
  let bundleMods : Std.HashSet String :=
    premiseBundleMods.fold (init := structBundleMods) fun s m => s.insert m
  let bloatHotspotNames : Std.HashSet String :=
    dedupeRep.proofBloatHotspots.foldl (init := {}) fun s h => s.insert h.declName.raw
  -- Read original bytes and parse headers only (`parseModuleImports` <0.1ms/file).
  let mut snapshots : List (System.FilePath × ByteArray) := []
  let mut rawEntries : List (String × List String) := []
  let mut metaMap : Std.HashMap String (String × System.FilePath × Array Lean.Import × ByteArray) := {}
  let mut importKeysMap : Std.HashMap String (List (Lean.Name × Bool)) := {}
  let mut localDepsMap : Std.HashMap String (List String) := {}
  for m in selectedMods do
    match preLoaded.disc.modToRelPath[m.raw]? with
    | none => pure ()
    | some relPath =>
      let fp := pkgRoot / System.FilePath.mk relPath
      match ← (IO.FS.readBinFile fp).toBaseIO with
      | .error e =>
        return .error (mkRefusal "temper: " s!"cannot read '{relPath}': {e}"
          (NonEmptyText.ofLiteral "ensure all target module files are readable"))
      | .ok origBytes =>
        let sb ←
          match SourceBytes.parse origBytes with
          | .ok s => pure s
          | .error e =>
            return .error (mkRefusal "temper: " s!"invalid source buffer '{relPath}': {e}"
              (NonEmptyText.ofLiteral "ensure target modules are valid UTF-8 and within maxFileBytes"))
        let imports ←
          match ← AspergillusV2Shell.TemperOps.parseModuleImports relPath sb with
          | .ok imps => pure imps
          | .error e =>
            return .error (mkRefusal "temper: " s!"cannot parse header of '{relPath}': {e}"
              (NonEmptyText.ofLiteral "fix syntax errors before running `aspergillus temper`"))
        let localDeps := (imports.toList.map (·.module.toString)).filter targetSet.contains
        snapshots := (fp, origBytes) :: snapshots
        rawEntries := (m.raw, localDeps) :: rawEntries
        metaMap := metaMap.insert m.raw (relPath, fp, imports, origBytes)
        importKeysMap := importKeysMap.insert m.raw (AspergillusV2.ShellSupport.importsKeyOf imports)
        localDepsMap := localDepsMap.insert m.raw localDeps
  let orderedNames := topoSortModuleNames rawEntries.reverse
  let cacheDir := AspergillusV2Shell.TemperCacheOps.temperCacheDir preLoaded.disc.buildDir
  let binDig? ←
    match ← AspergillusV2Shell.TemperCacheOps.computeSelfBinaryDigest with
    | .ok d => pure (some d)
    | .error e =>
      diags := diags ++ [mkDiag "cache-bin-digest: " e]
      pure none
  let tcDig? ←
    match ← AspergillusV2Shell.TemperCacheOps.computeLeanToolchainDigest pkgRoot with
    | .ok d => pure (some d)
    | .error e =>
      diags := diags ++ [mkDiag "cache-toolchain-digest: " e]
      pure none
  let glossaryDigest := AspergillusV2.Temper.CacheKey.sha256 glossaryText.toUTF8
  let cacheCtx? : Option (System.FilePath × ContentDigest × ContentDigest × ContentDigest) :=
    match binDig?, tcDig? with
    | some bd, some td => some (cacheDir, bd, td, glossaryDigest)
    | _, _ => none
  let isWorkerMode :=
    match tMode, rebuild, modSel with
    | .apply, .skipRebuild, .single _ | .apply, .skipRebuild, .batch _ => true
    | _, _, _ => false
  let preProtDigest := AspergillusV2.Temper.CacheKey.computeProtectedRootsDigest
    (protectedClosureNames.map (·.toString))
  -- Repo-level cross-module pass BEFORE per-module workers (only when `modSel == .allModules`
  -- and `dedupeRep` reports exact clones, near-miss clusters, or Stitch abstractions).
  let mut crossPlanned : List (String × System.FilePath × ByteArray) := []
  let (curLoaded, curMetaMap, curDeadPrivMods, curHoistMods, curBundleMods, curBloatHotspots,
      curDedupeRep) ←
    match modSel with
    | .single _ | .batch _ =>
      pure (preLoaded, metaMap, deadPrivMods, hoistMods, bundleMods, bloatHotspotNames, dedupeRep)
    | .allModules =>
      if dedupeRep.exactTheoremClones.isEmpty && dedupeRep.exactDefClones.isEmpty &&
          dedupeRep.nearMissClusters.isEmpty && dedupeRep.stitchAbstractions.isEmpty then
        pure (preLoaded, metaMap, deadPrivMods, hoistMods, bundleMods, bloatHotspotNames, dedupeRep)
      else
        let importDag : Std.HashMap String (List String) :=
          rawEntries.foldl (init := {}) fun m (k, ds) => m.insert k ds
        let (crossWrites, crossDiags) ←
          AspergillusV2Shell.TemperLocalHoistOps.applyCrossModuleDedupeAndHoistPass
            preLoaded.searchPath preLoaded.env preLoaded.disc.checkedModules
            importDag metaMap roots protectedClosureNames dedupeRep
        diags := diags ++ crossDiags
        if crossWrites.isEmpty then
          pure (preLoaded, metaMap, deadPrivMods, hoistMods, bundleMods, bloatHotspotNames, dedupeRep)
        else if isCheckOnly then
          crossPlanned := crossWrites.filterMap fun (fp, bs) =>
            (modNameForFilePath metaMap fp).map fun mn => (mn, fp, bs)
          pure (preLoaded, metaMap, deadPrivMods, hoistMods, bundleMods,
            bloatHotspotNames, dedupeRep)
        else
          let mut writeOk := true
          let mut crossFailReason : Option String := none
          for (fp, newBytes) in crossWrites do
            match ← (IO.FS.writeBinFile fp newBytes).toBaseIO with
            | .ok () => pure ()
            | .error e =>
              writeOk := false
              if crossFailReason.isNone then
                crossFailReason := some s!"failed writing '{fp}': {e}"
          let mut verifiedLoaded? : Option LoadedRepoEnv := none
          if writeOk then
            match ← AspergillusV2Shell.ExternalTool.runTool .lake #["build"] .probeExitStatus (some pkgRoot) with
            | .ok (.exitedZero _ _) =>
              match ← (loadRepoLeanEnv repoRoot preLoaded.disc).run with
              | .ok postCross =>
                let cv := verifyProtectedClosure preLoaded.env postCross.env preClosure
                match cv with
                | .unchangedExact | .entailedByBridge _ =>
                  verifiedLoaded? := some postCross
                | .refused fs =>
                  let detail := "; ".intercalate (fs.toList.map fun f => s!"{f.rootName}: {f.detail.raw}")
                  crossFailReason := some s!"Certificate refused cross-module edits: {detail}"
              | .error r =>
                crossFailReason := some s!"failed reloading post-cross-module env: {r.reason.raw}"
            | .ok (.exitedNonZero code stdout stderr) =>
              let detail := (stderr ++ "\n" ++ stdout).trimAscii.toString
              crossFailReason := some s!"cross-module `lake build` exited {code}: {detail}"
            | .error e =>
              crossFailReason := some s!"cross-module `lake build` failed to execute: {e}"
          match verifiedLoaded? with
          | none =>
            -- Roll back cross-module edits cleanly AND rebuild `.olean`s Lake may have deleted
            -- before proceeding to per-module workers.
            let reasonStr :=
              match crossFailReason with
              | some s => s
              | none   => "unknown cross-module verification failure"
            diags := diags ++ [mkDiag "cross-module-rollback: " reasonStr]
            rollbackFileSnapshots snapshots
            match ← AspergillusV2Shell.ExternalTool.runTool .lake #["build"] .probeExitStatus (some pkgRoot) with
            | .ok (.exitedZero _ _) => pure ()
            | .ok (.exitedNonZero code stdout stderr) =>
              let detail := (stderr ++ "\n" ++ stdout).trimAscii.toString
              return .error (mkRefusal "temper: "
                s!"cross-module rollback `lake build` failed (exit {code}): {detail}"
                (NonEmptyText.ofLiteral "inspect repository state and rerun `lake build`"))
            | .error e =>
              return .error (mkRefusal "temper: "
                s!"cross-module rollback `lake build` failed to execute: {e}"
                (NonEmptyText.ofLiteral "inspect lake toolchain configuration and rerun `lake build`"))
            pure (preLoaded, metaMap, deadPrivMods, hoistMods, bundleMods, bloatHotspotNames, dedupeRep)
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
                        | .error e =>
                          diags := diags ++ [mkDiag "cross-refresh-imports: " s!"'{relPath}': {e}"]
                          pure imports
                      | .error e =>
                        diags := diags ++ [mkDiag "cross-refresh-source: " s!"'{relPath}': {e}"]
                        pure imports
                  updatedMeta := updatedMeta.insert m.raw (relPath, fp, newImports, newRaw)
                | .error e =>
                  diags := diags ++ [mkDiag "cross-refresh-read: " s!"'{relPath}': {e}"]
            let newDead := findDeadPrivateDeclEntries postCross.env selectedMods
              postCross.disc.checkedModules protectedNameSet
            let newDeadMods : Std.HashSet String := newDead.foldl (fun s e => s.insert e.moduleName.raw) {}
            let newDedupe := analyzeDedupe postCross.env selectedMods
            let newHoistMods :=
              AspergillusV2.Temper.BundleShrinkSupport.hoistCandidateModsFromDedupe postCross.env selectedMods newDedupe
            let newStructBundleMods :=
              AspergillusV2.Temper.Bundle.detectBundleCandidateModules postCross.env selectedMods protectedClosureNames
            let newPremiseBundleMods :=
              AspergillusV2.Temper.Bundle.detectPremiseBundleCandidateModules postCross.env selectedMods protectedClosureNames
            let newBundleMods : Std.HashSet String :=
              newPremiseBundleMods.fold (init := newStructBundleMods) fun s m => s.insert m
            let newBloat : Std.HashSet String :=
              newDedupe.proofBloatHotspots.foldl (init := {}) fun s h => s.insert h.declName.raw
            pure (postCross, updatedMeta, newDeadMods, newHoistMods, newBundleMods, newBloat, newDedupe)
  -- Parse each selected module once; `parsedCmds` is reused by every later pass that reads the same
  -- source. An unparsable module is reported and judged on its environment candidates alone.
  let initEnvRef ← IO.mkRef (none : Option Lean.Environment)
  let mut parsedCmds : Std.HashMap String (List ParsedCommand) := {}
  let mut activeMods2 : Std.HashSet String := {}
  for m in selectedMods do
    match curMetaMap[m.raw]? with
    | none => pure ()
    | some (relPath, _, _, curBytes) =>
      match SourceBytes.parse curBytes with
      | .error e =>
        diags := diags ++ [mkDiag "source-parse: " s!"'{relPath}': {e}"]
      | .ok sb =>
        let cmds ←
          match ← (parseModuleCommandsWithFallback curLoaded initEnvRef relPath sb).run with
          | .ok cmds =>
            parsedCmds := parsedCmds.insert m.raw cmds
            pure cmds
          | .error e =>
            diags := diags ++ [mkDiag "command-parse: " s!"'{relPath}': {e}"]
            pure []
        if AspergillusV2.Temper.BundleShrinkSupport.moduleNeedsTemperPass
              curLoaded.env m.raw cmds curDeadPrivMods curHoistMods curBundleMods roots
              relPath sb ||
           AspergillusV2.Temper.GenericSop.moduleHasGenericSopCandidates
              curLoaded.env m.raw then
          activeMods2 := activeMods2.insert m.raw
  let crossModSet : Std.HashSet String :=
    crossPlanned.foldl (fun s (m, _, _) => s.insert m) {}
  let activeOrdered := orderedNames.filter fun mn =>
    activeMods2.contains mn && !crossModSet.contains mn
  let preMemoRef ← IO.mkRef ({} : Std.HashMap String ContentDigest)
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
  -- - `--allModules` groups exact-import siblings and linearly chained `A → B` deps (≤ 4 mods)
  --   and runs independent batches across a bounded parallel pool (in-process when `--check`).
  let sizeMap : Std.HashMap String Nat :=
    curMetaMap.fold (init := {}) fun m k (_, _, _, bs) => m.insert k bs.size
  let batches : List (List String) :=
    match modSel with
    | .single _ | .batch _ =>
      if uncachedActiveOrdered.isEmpty then [] else [uncachedActiveOrdered]
    | .allModules =>
      AspergillusV2.Temper.BundleShrinkSupport.planLptSharedBaseBatches
        uncachedActiveOrdered sizeMap importKeysMap localDepsMap 4
  let stageDir := workerStageDir curLoaded.disc.buildDir
  let declCacheDir? := if isCheckOnly then none else cacheCtx?.map (·.1)
  let mut pendingWrites : List (String × System.FilePath × ByteArray) := []
  if batches.isEmpty then
    pure ()
  else if isCheckOnly || batches.length == 1 then
    let (modUnfoldTargets, unfoldDiags) ←
      if uncachedActiveOrdered.any curHoistMods.contains then
        collectModUnfoldTargets curLoaded initEnvRef parsedCmds curMetaMap
      else
        pure ({}, [])
    diags := diags ++ unfoldDiags
    for batch in batches do
      match ← runBatchInProcess curLoaded.searchPath curLoaded.env modUnfoldTargets roots
          protectedClosureNames protectedDefNames curBloatHotspots glossaryText curMetaMap
          importKeysMap localDepsMap curHoistMods curBundleMods declCacheDir? preEnvDigestMap
          parsedCmds batch with
      | .error e =>
        return .error (mkRefusal "temper: " e
          (NonEmptyText.ofLiteral
            "inspect the failing module and rerun `aspergillus temper --check`"))
      | .ok (writes, batchDiags) =>
        pendingWrites := pendingWrites ++ writes
        diags := diags ++ batchDiags
  else
    let _ ← (IO.FS.removeDirAll stageDir).toBaseIO
    match ← (IO.FS.createDirAll stageDir).toBaseIO with
    | .error e =>
      return .error (mkRefusal "temper: " s!"failed creating stage directory '{stageDir}': {e}"
        (NonEmptyText.ofLiteral "check filesystem permissions and rerun"))
    | .ok () => pure ()
    -- Bounded dynamic batch worker pool (zero lock-step stalls on slow batches).
    let batchesArr := batches.toArray
    let nextIdx ← Std.Mutex.new (0 : Nat)
    let resultsArr ← Std.Mutex.new (Array.replicate batchesArr.size (none : Option String))
    let diagsArr ← Std.Mutex.new (Array.replicate batchesArr.size ([] : List NonEmptyText))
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
            let res ← runWorkerTemperBatch repoRoot pkgScope batch
            match res with
            | .ok batchDiags =>
              diagsArr.atomically do
                let arr ← get
                set (arr.setIfInBounds idx batchDiags)
            | .error msg =>
              resultsArr.atomically do
                let arr ← get
                set (arr.setIfInBounds idx (some msg))
            loop rem
          else
            pure ()
      loop batchesArr.size
    let numWorkers := Nat.min (Nat.max maxParallelTemperWorkers 16) batchesArr.size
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
      return .error (mkRefusal "temper: " e
        (NonEmptyText.ofLiteral
          "inspect the failing module and rerun `aspergillus temper --check`"))
    | none =>
      let batchDiagsAll ← diagsArr.atomically get
      for batchDiags in batchDiagsAll do
        diags := diags ++ batchDiags
      for modName in uncachedActiveOrdered do
        match curMetaMap[modName]? with
        | none => pure ()
        | some (_, fp, _, origBytes) =>
          let sf := workerStageFile curLoaded.disc.buildDir modName
          match ← AspergillusV2Shell.ExternalTool.probePath sf with
          | .ok .absent => pure ()
          | .ok .regularFile | .ok .symlink =>
            match ← (IO.FS.readBinFile sf).toBaseIO with
            | .error e =>
              diags := diags ++ [mkDiag "worker-stage-read: " s!"'{sf}': {e}"]
            | .ok afterBytes =>
              if afterBytes != origBytes then
                pendingWrites := (modName, fp, afterBytes) :: pendingWrites
          | .ok .directory | .ok .other =>
            diags := diags ++ [mkDiag "worker-stage: " s!"unexpected non-file at '{sf}'"]
          | .error e =>
            diags := diags ++ [mkDiag "worker-stage-probe: " s!"'{sf}': {e}"]
      pendingWrites := pendingWrites.reverse
      let _ ← (IO.FS.removeDirAll stageDir).toBaseIO
  let allPlannedWrites := crossPlanned ++ pendingWrites
  let plan ←
    if isWorkerMode then
      pure {
        summary := { TemperSummary.empty curLoaded.disc.snapshot.packageName with
          protectedRoots := FiniteCount.saturate roots.length
          diagnostics := diags }
        plannedEdits := []
      }
    else
      let certVerdict := verifyProtectedClosure preLoaded.env curLoaded.env preClosure
      let reuseDedupe? :=
        if selectedMods.length == targetMods.length then some curDedupeRep else none
      buildTemperPlan curLoaded selectedMods roots.length certVerdict
        protectedClosureNames allPlannedWrites diags reuseDedupe?
  return .ok {
    plan            := plan
    curLoaded       := curLoaded
    enforcesNames   := enforcesNames
    preClosure      := preClosure
    snapshots       := snapshots
    curMetaMap      := curMetaMap
    curDeadPrivMods := curDeadPrivMods
    uncachedActive  := uncachedActiveOrdered
    cacheCtx?       := cacheCtx?
    preModKeyMap    := preModKeyMap
    pendingWrites   := allPlannedWrites
    diags           := diags
  }

private def cacheRepoCleanIfFull (repoRoot buildDir : System.FilePath) (pkgScope : PackageScope)
    (modSel : ModuleSelection) (ev : Event) : IO Unit := do
  match pkgScope, modSel, ev with
  | .repoRoot, .allModules, .temperClean summary =>
    if summary.certVerdict matches .unchangedExact then
      if let .ok repoKey ← AspergillusV2Shell.TemperCacheOps.computeRepoFixpointKey repoRoot then
        AspergillusV2Shell.TemperCacheOps.writeRepoFixpointSummary buildDir repoKey summary
  | _, _, _ => pure ()

private def applyTemperPlan (repoRoot : System.FilePath) (preLoaded : LoadedRepoEnv)
    (modSel : ModuleSelection) (rebuild : RebuildPolicy) (run : PlannedTemperRun) : IO Event := do
  let { plan, curLoaded, enforcesNames, preClosure, snapshots, curMetaMap, curDeadPrivMods,
        uncachedActive := uncachedActiveOrdered, cacheCtx?, preModKeyMap, pendingWrites,
        diags } := run
  let pkgRoot := preLoaded.disc.pkgRoot
  let pkgScope := preLoaded.disc.pkgScope
  let targetMods := selectTemperTargetModules preLoaded.disc.snapshot preLoaded.disc.checkedModules
  let selectedMods := match modSel with | .allModules => targetMods | _ => modSel.toList
  let roots := preClosure.roots
  let stageDir := workerStageDir curLoaded.disc.buildDir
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
    return plan.toCheckEvent
  | _, _ =>
    if pendingWrites.isEmpty then
      match rebuild with
      | .skipRebuild =>
        return .temperClean { TemperSummary.empty curLoaded.disc.snapshot.packageName with
          protectedRoots := FiniteCount.saturate roots.length
          diagnostics := diags }
      | .rebuildAndVerify =>
        if plan.summary.certVerdict.isAccepted then
          if let some (cDir, _, _, _) := cacheCtx? then
            for modName in uncachedActiveOrdered do
              if !curDeadPrivMods.contains modName then
                if let some modKey := preModKeyMap[modName]? then
                  AspergillusV2Shell.TemperCacheOps.recordModuleFixpointClean cDir modKey
        let ev := plan.toCheckEvent
        cacheRepoCleanIfFull repoRoot curLoaded.disc.buildDir pkgScope modSel ev
        return ev
    -- Atomically write all modified buffers to disk, tracking `snapshots` for full rollback.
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
        protectedRoots := FiniteCount.saturate roots.length
        diagnostics := diags }
    | .rebuildAndVerify =>
      -- Run one real `lake build` and roll back atomically on failure.
      match ← AspergillusV2Shell.ExternalTool.runTool .lake #["build"] .probeExitStatus (some pkgRoot) with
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
        -- Reload post-temper env and verify `Certificate` against pre-temper protected closure.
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
            let postProtNames :=
              computeProtectedClosureNames postLoaded targetMods enforcesNames
            let (stampDiags, postDedupe?) ← recordPostTemperStamps cacheCtx? postLoaded
              selectedMods targetMods postProtNames curMetaMap uncachedActiveOrdered
            let postPlan ← buildTemperPlan postLoaded selectedMods roots.length certVerdict
              postProtNames [] (diags ++ stampDiags) postDedupe?
            let ev := postPlan.toCheckEvent
            cacheRepoCleanIfFull repoRoot postLoaded.disc.buildDir pkgScope modSel ev
            return ev

private def runTemperAudit (tMode : TemperMode) (modSel : ModuleSelection)
    (rebuild : RebuildPolicy) (repo : TargetRepo) : IO Event := do
  let repoRoot := System.FilePath.mk repo.path.raw
  -- Fast read-only content-addressed repo-fixpoint cache check (< 50 ms) shared by both
  -- `--check` and `apply` at `.repoRoot` / `.allModules` before invoking Lake or `.olean`s.
  match repo.pkgScope, modSel, rebuild with
  | .repoRoot, .allModules, .rebuildAndVerify =>
    match ← AspergillusV2Shell.TemperCacheOps.computeRepoFixpointKey repoRoot with
    | .ok repoKey =>
      let defaultBuildDir := repoRoot / ".lake" / "build"
      if let some cachedSummary ←
          AspergillusV2Shell.TemperCacheOps.readRepoFixpointSummary defaultBuildDir repoKey then
        return .temperClean cachedSummary
    | .error _ => pure ()
  | _, _, _ => pure ()
  match ← (checkBuildGraph repoRoot repo.pkgScope).run with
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
      match ← planTemper repoRoot loaded tMode modSel rebuild with
      | .error r => pure (.temperRefused r)
      | .ok run =>
        match tMode with
        | .checkOnly => pure run.plan.toCheckEvent
        | .apply     => applyTemperPlan repoRoot loaded modSel rebuild run

private def runCstBudget (baseDir targetDir : NonEmptyText) (cap : FiniteCount) : IO Event := do
  let remedy := NonEmptyText.ofLiteral
    "verify --base-dir and --target-dir are readable directories with valid Lean 4 syntax"
  let sysroot ←
    match ← AspergillusV2Shell.ExternalTool.resolveLeanParserSysroot with
    | .ok sr   => pure sr
    | .error e => return .budgetRefused (mkRefusal "budget: " e remedy)
  let parserEnv ←
    match ← AspergillusV2Shell.TemperOps.preloadEnvWithParsers
        [sysroot / "lib" / "lean"] #[{ module := `Lean }] with
    | .ok env  => pure env
    | .error e => return .budgetRefused (mkRefusal "budget: " e remedy)
  match ← AspergillusV2Shell.CstBudgetOps.measureCstBudgetDirs
      parserEnv (System.FilePath.mk baseDir.raw) (System.FilePath.mk targetDir.raw) cap with
  | .error e                  => pure (.budgetRefused (mkRefusal "budget: " e remedy))
  | .ok (.withinCap summary)  => pure (.budgetWithin summary)
  | .ok (.exceeded violation) => pure (.budgetExceeded violation)

private def executeEffect : Effect → IO Event
  | .resolveRepoPath selection pkgScope replayExternal => resolveRepoPath selection pkgScope replayExternal
  | .runDoctrineCheck repo                             => runDoctrine repo
  | .runTemperCheck tMode modSel rb repo               => runTemperAudit tMode modSel rb repo
  | .runCstBudget baseDir targetDir cap                => runCstBudget baseDir targetDir cap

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

private def cstFileAddedJson (f : CstFileAddedNodes) : Json :=
  Json.mkObj [
    ("path", Json.str f.path.raw),
    ("addedCstNodes", Json.num f.addedNodes.val)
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
  ("proofBloatHotspotsTotal", Json.num summary.proofBloatHotspotsTotal.val),
  ("contractionCandidates", Json.num summary.contractionCandidates.val),
  ("protectedRoots", Json.num summary.protectedRoots.val),
  ("certVerdict", Json.str summary.certVerdict.code),
  ("diagnostics", Json.arr (summary.diagnostics.map (fun d => Json.str d.raw)).toArray)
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
  | .budgetClean summary =>
    Json.mkObj [
      ("ok", Json.bool true),
      ("command", Json.str "budget"),
      ("totalAddedCstNodes", Json.num summary.totalAddedNodes.val),
      ("cap", Json.num summary.cap.val),
      ("files", Json.arr (summary.files.map cstFileAddedJson).toArray),
      ("violationTags", Json.arr #[])
    ]
  | .budgetExceeded violation =>
    Json.mkObj [
      ("ok", Json.bool false),
      ("command", Json.str "budget"),
      ("totalAddedCstNodes", Json.num violation.totalAddedNodes.val),
      ("cap", Json.num violation.cap.val),
      ("files", Json.arr (violation.files.toList.map cstFileAddedJson).toArray),
      ("violationTags", Json.arr #[]),
      ("error", Json.str violation.describe)
    ]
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
  | .temperClean summary => do
    IO.println s!"temper clean: {summary.packageName.rawOrEmpty} (0 findings, {summary.stitchAbstractions.val} stitch abstraction(s), {summary.cstCloneGroups.val} CST clone group(s), {summary.proofBloatHotspots.val}/{summary.proofBloatHotspotsTotal.val} proof-bloat hotspot(s), {summary.protectedRoots.val} protected root(s), cert={summary.certVerdict.code})"
    for d in summary.diagnostics do
      IO.eprintln s!"  [diag] {d.raw}"
  | .temperFindings summary items => do
    IO.eprintln s!"temper found {items.length} finding(s) in {summary.packageName.rawOrEmpty} (defs={summary.dedupeDefClones.val}, thms={summary.dedupeTheoremClones.val}, contraction={summary.contractionCandidates.val}, cert={summary.certVerdict.code}):"
    for f in items.toList do
      IO.eprintln s!"  - [{f.kind.code}] {f.target.raw}: {f.detail.raw}"
    for d in summary.diagnostics do
      IO.eprintln s!"  [diag] {d.raw}"
  | .budgetClean summary => IO.println summary.describe
  | .budgetExceeded violation => IO.eprintln violation.describe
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
