import Lean.Data.Json
import AspergillusV2.Cli
import AspergillusV2.Certificate
import AspergillusV2.Dedupe
import AspergillusV2.Machine.Slice0
import AspergillusV2.ReachabilityAndLedger
import AspergillusV2.Types.NonEmpty
import AspergillusV2.Types.Values
import AspergillusV2.Types.Values.Count
import AspergillusV2.Types.Domain
import AspergillusV2Shell.Store
import AspergillusV2Shell.Doctrine
import AspergillusV2Shell.ContractionOps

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

private def runTemperAudit (tMode : TemperMode) (repo : TargetRepo) : IO Event := do
  match tMode with
  | .apply =>
    pure (.temperRefused (mkRefusal "temper: "
      "mutating `temper` rewrite passes land in Slices 5-6"
      (NonEmptyText.ofLiteral "run `aspergillus temper --check` for the read-only audit")))
  | .checkOnly =>
    let repoRoot := System.FilePath.mk repo.path.raw
    match ← (checkBuildGraph repoRoot).run with
    | .error r => pure (.temperRefused r)
    | .ok (.noLeanProject pkgName) =>
      pure (.temperClean (TemperSummary.empty pkgName))
    | .ok (.violations vs) =>
      let detail := "; ".intercalate (vs.map fun v => s!"{v.tag.code}: {v.target.raw}")
      pure (.temperRefused (mkRefusal "temper: "
        s!"build-graph check failed before temper audit: {detail}"
        (NonEmptyText.ofLiteral "run `aspergillus check` and fix build-graph violations first")))
    | .ok (.readyForEnv disc) =>
      match ← (loadRepoLeanEnv repoRoot disc).run with
      | .error r => pure (.temperRefused r)
      | .ok loaded =>
        let snap := loaded.disc.snapshot
        let testLibName? : Option String :=
          match snap.exophial.testLib with
          | .named n => some n.raw
          | .unnamed => none
        let shellLibName? : Option String :=
          match snap.exophial.shellLib with
          | .named n => some n.raw
          | .unnamed => none
        let pureMods : List NonEmptyText :=
          (snap.libs.filter fun l =>
            testLibName? != some l.name.raw && shellLibName? != some l.name.raw).flatMap (·.modules)
        let targetMods := if pureMods.isEmpty then loaded.disc.checkedModules else pureMods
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
        -- Self-Certificate sanity check over ledger-anchored protected roots.
        let prodLedgerMods := loaded.disc.checkedModules
        let invariantsMdPath := repoRoot / "docs" / "invariants.md"
        let enforcesNames ←
          match ← (IO.FS.readFile invariantsMdPath).toBaseIO with
          | .ok _ => pure (extractEnforcesDeclNames loaded.env prodLedgerMods)
          | .error _ => pure []
        let roots := collectProtectedRoots loaded.env enforcesNames
        let closure := computeProtectedClosure loaded.env roots
        let certVerdict := verifyProtectedClosure loaded.env loaded.env closure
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
          protectedRoots        := FiniteCount.saturate roots.length
          certVerdict           := certVerdict
        }
        let allFindings := defFindings ++ thmFindings ++ contractionFindings ++ certFindings
        match allFindings with
        | []      => pure (.temperClean summary)
        | f :: fs => pure (.temperFindings summary ⟨f, fs⟩)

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
