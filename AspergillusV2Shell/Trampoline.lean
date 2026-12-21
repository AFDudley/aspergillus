import Lean.Data.Json
import AspergillusV2.Cli
import AspergillusV2.Certificate
import AspergillusV2.Dedupe
import AspergillusV2.Machine.Slice0
import AspergillusV2.ReachabilityAndLedger
import AspergillusV2.ShellSupport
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

private def temperSingleFilePass (searchPath : Lean.SearchPath)
    (preEnv : Lean.Environment)
    (protectedRoots : List ProtectedRoot)
    (modName relPath : String) (imports : Array Lean.Import)
    (runHoist : Bool)
    (lastEnvCache : Option (List (Lean.Name × Bool) × Lean.Environment))
    (curRaw : ByteArray) :
    IO (Except String (ByteArray × Nat × Nat × Option (List (Lean.Name × Bool) × Lean.Environment))) := do
  let curSrc ←
    match SourceBytes.parse curRaw with
    | .ok sb => pure sb
    | .error e => return .error s!"invalid source buffer for '{relPath}': {e}"
  let impKey := importsKeyOf imports
  let (baseEnv, nextCache) ←
    match lastEnvCache with
    | some (k, cachedEnv) =>
      if k == impKey then
        pure (cachedEnv, lastEnvCache)
      else
        match ← AspergillusV2Shell.TemperOps.preloadEnvWithParsers searchPath imports with
        | .ok e => pure (e, some (impKey, e))
        | .error e => return .error s!"preloadEnvWithParsers failed for '{relPath}': {e}"
    | none =>
      match ← AspergillusV2Shell.TemperOps.preloadEnvWithParsers searchPath imports with
      | .ok e => pure (e, some (impKey, e))
      | .error e => return .error s!"preloadEnvWithParsers failed for '{relPath}': {e}"
  let modNe := NonEmptyText.ofOr "<mod>" modName
  let needLocal :=
    AspergillusV2.Temper.BundleShrinkSupport.moduleNeedsLocalPass preEnv modName curSrc protectedRoots
  -- Pass 1 & 2: skip Local/Hoist completely when the module has zero Local/Hoist candidates.
  let afterLocalHoist ←
    if needLocal || runHoist then
      match ← AspergillusV2Shell.TemperLocalHoistOps.applyLocalAndHoistFixpoint
          baseEnv modNe relPath curSrc protectedRoots [modNe] runHoist with
      | .ok (nextSrc, _, _, _) => pure nextSrc
      | .error e => return .error s!"Local/Hoist failed on '{relPath}': {e}"
    else
      pure curSrc
  -- Pass 3: incremental per-command Temper.ShrinkProof + targeted in-memory ContractionOps cleanup.
  let (afterShrink, initCst, afterCst) ←
    match ← AspergillusV2Shell.TemperBundleShrinkOps.runShrinkProofPass
        baseEnv relPath afterLocalHoist 200000 true with
    | .ok rep => pure (rep.afterSource, rep.beforeMetrics.cstNodes.val, rep.afterMetrics.cstNodes.val)
    | .error _ => pure (afterLocalHoist, 0, 0)
  return .ok (afterShrink.raw, initCst, afterCst, nextCache)

private def runTemperOuterLoop (searchPath : Lean.SearchPath)
    (preEnv : Lean.Environment)
    (protectedRoots : List ProtectedRoot)
    (hoistMods : Std.HashSet String)
    (targets : List (String × String × System.FilePath × Array Lean.Import × List String))
    (activeMods : Std.HashSet String)
    (bufs : Std.HashMap String ByteArray)
    (curRank : TemperFixpointRank) : IO (Except String (Std.HashMap String ByteArray × Bool)) := do
  let mut curBufs := bufs
  let mut lastEnvCache : Option (List (Lean.Name × Bool) × Lean.Environment) := none
  let mut changedMods : Std.HashSet String := {}
  let mut changedAny := false
  let mut beforeCstDirty : Nat := 0
  let mut afterCstDirty : Nat := 0
  let mut nextBytesTotal : Nat := 0
  for (modName, relPath, _, imports, localDeps) in targets do
    match curBufs[modName]? with
    | none => pure ()
    | some bs =>
      let depChanged := localDeps.any changedMods.contains
      if !activeMods.contains modName && !depChanged then
        nextBytesTotal := nextBytesTotal + bs.size
      else
        match ← temperSingleFilePass searchPath preEnv protectedRoots modName relPath imports
            (hoistMods.contains modName) lastEnvCache bs with
        | .error e => return .error e
        | .ok (nextBs, bCst, aCst, nextCache) =>
          lastEnvCache := nextCache
          beforeCstDirty := beforeCstDirty + bCst
          afterCstDirty := afterCstDirty + aCst
          nextBytesTotal := nextBytesTotal + nextBs.size
          if nextBs != bs then
            curBufs := curBufs.insert modName nextBs
            changedMods := changedMods.insert modName
            changedAny := true
  if !changedAny then
    return .ok (curBufs, false)
  let nextCst :=
    if afterCstDirty < beforeCstDirty then
      curRank.totalCstNodes.val - (Nat.min curRank.totalCstNodes.val (beforeCstDirty - afterCstDirty))
    else
      curRank.totalCstNodes.val
  let nextRank : TemperFixpointRank := {
    openFindingsAndClusters := curRank.openFindingsAndClusters
    totalCstNodes           := FiniteCount.saturate (if afterCstDirty < beforeCstDirty && curRank.totalCstNodes.val == 0 then afterCstDirty else nextCst)
    totalSourceBytes        := FiniteCount.saturate nextBytesTotal
  }
  -- Only re-visit modules that changed in this iteration or depend on one that did.
  let nextActive : Std.HashSet String :=
    targets.foldl (init := changedMods) fun s (mn, _, _, _, deps) =>
      if deps.any changedMods.contains then s.insert mn else s
  if _hDec : TemperRankLt nextRank curRank then
    match ← runTemperOuterLoop searchPath preEnv protectedRoots hoistMods targets nextActive curBufs nextRank with
    | .error e => return .error e
    | .ok (finalBufs, _) => return .ok (finalBufs, true)
  else
    return .ok (curBufs, true)
termination_by rankTriple curRank
decreasing_by
  exact _hDec

private def runTemperApply (repoRoot : System.FilePath) (preLoaded : LoadedRepoEnv) : IO Event := do
  let targetMods := selectTemperTargetModules preLoaded.disc.snapshot preLoaded.disc.checkedModules
  let enforcesNames ← readEnforcesNames repoRoot preLoaded
  let roots := collectProtectedRoots preLoaded.env enforcesNames
  let preClosure := computeProtectedClosure preLoaded.env roots
  let targetSet : Std.HashSet String := targetMods.foldl (fun s m => s.insert m.raw) {}
  -- Single authoritative static analysis from `preLoaded.env` (zero extra `importModules` calls).
  let deadEntries := findDeadPrivateDeclEntries preLoaded.env targetMods preLoaded.disc.checkedModules
  let deadPrivMods : Std.HashSet String :=
    deadEntries.foldl (fun s e => s.insert e.moduleName.raw) {}
  let hoistMods :=
    AspergillusV2.Temper.BundleShrinkSupport.detectHoistCandidateModules preLoaded.env targetMods
  -- Read original bytes and parse headers only (`parseModuleImports` <0.1ms/file); skip clean
  -- modules without ever calling `preloadEnvWithParsers` or `elaborateCandidate`.
  let mut snapshots : List (System.FilePath × ByteArray) := []
  let mut rawEntries : List (String × List String) := []
  let mut metaMap : Std.HashMap String (String × System.FilePath × Array Lean.Import × List String) := {}
  let mut initBufs : Std.HashMap String ByteArray := {}
  let mut activeMods : Std.HashSet String := {}
  let mut initBytes : Nat := 0
  for m in targetMods do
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
            preLoaded.env m.raw sb deadPrivMods hoistMods roots then
          activeMods := activeMods.insert m.raw
        let localDeps := (imports.toList.map (·.module.toString)).filter targetSet.contains
        snapshots := (fp, origBytes) :: snapshots
        rawEntries := (m.raw, localDeps) :: rawEntries
        metaMap := metaMap.insert m.raw (relPath, fp, imports, localDeps)
        initBufs := initBufs.insert m.raw origBytes
        initBytes := initBytes + origBytes.size
  let orderedNames := topoSortModuleNames rawEntries.reverse
  let orderedTargets : List (String × String × System.FilePath × Array Lean.Import × List String) :=
    orderedNames.filterMap fun nm =>
      metaMap[nm]?.map fun (rel, fp, imps, deps) => (nm, rel, fp, imps, deps)
  let initRank : TemperFixpointRank := {
    openFindingsAndClusters := FiniteCount.saturate deadEntries.length
    totalCstNodes           := FiniteCount.saturate initBytes
    totalSourceBytes        := FiniteCount.saturate initBytes
  }
  -- Run deterministic pass pipeline to fixpoint (governed by `TemperFixpointRank`).
  let (finalBufs, changedAny) ←
    match ← runTemperOuterLoop preLoaded.searchPath preLoaded.env roots hoistMods orderedTargets activeMods initBufs initRank with
    | .ok r => pure r
    | .error e =>
      rollbackFileSnapshots snapshots
      return .temperRefused (mkRefusal "temper: " e
        (NonEmptyText.ofLiteral "inspect the failing module and rerun `aspergillus temper --check`"))
  if !changedAny then
    let certVerdict := verifyProtectedClosure preLoaded.env preLoaded.env preClosure
    return ← buildTemperAuditEvent repoRoot preLoaded targetMods roots.length certVerdict
  -- Atomically write modified buffers to disk, tracking snapshots for full rollback on any failure.
  let mut wroteAny := false
  for (fp, origBytes) in snapshots do
    match orderedTargets.find? (fun (_, _, tFp, _, _) => tFp == fp) with
    | none => pure ()
    | some (modName, _, _, _, _) =>
      match finalBufs[modName]? with
      | none => pure ()
      | some newBytes =>
        if newBytes != origBytes then
          match ← (IO.FS.writeBinFile fp newBytes).toBaseIO with
          | .ok () => wroteAny := true
          | .error e =>
            rollbackFileSnapshots snapshots
            return .temperRefused (mkRefusal "temper: " s!"failed writing '{fp}': {e}"
              (NonEmptyText.ofLiteral "check filesystem permissions and rerun"))
  if !wroteAny then
    let certVerdict := verifyProtectedClosure preLoaded.env preLoaded.env preClosure
    return ← buildTemperAuditEvent repoRoot preLoaded targetMods roots.length certVerdict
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

private def runTemperAudit (tMode : TemperMode) (repo : TargetRepo) : IO Event := do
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
        runTemperApply repoRoot loaded
      | .checkOnly =>
        let targetMods := selectTemperTargetModules loaded.disc.snapshot loaded.disc.checkedModules
        let enforcesNames ← readEnforcesNames repoRoot loaded
        let roots := collectProtectedRoots loaded.env enforcesNames
        let closure := computeProtectedClosure loaded.env roots
        let certVerdict := verifyProtectedClosure loaded.env loaded.env closure
        buildTemperAuditEvent repoRoot loaded targetMods roots.length certVerdict

private def executeEffect : Effect → IO Event
  | .resolveRepoPath selection  => resolveRepoPath selection
  | .runDoctrineCheck repo      => runDoctrine repo
  | .runTemperCheck tMode repo  => runTemperAudit tMode repo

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
