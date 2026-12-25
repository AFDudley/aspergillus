import Lean.Data.Json
import AspergillusV2.Cli
import AspergillusV2.CstBudget
import AspergillusV2.Dedupe
import AspergillusV2.Dedupe.ThemeExtract
import AspergillusV2.Machine.Slice0
import AspergillusV2.Types.NonEmpty
import AspergillusV2.Types.Values
import AspergillusV2.Types.Values.Count
import AspergillusV2.Types.Domain
import AspergillusV2Shell.Doctrine
import AspergillusV2Shell.ExternalTool
import AspergillusV2Shell.CstBudgetOps

/-!
  Thin Topology-2 effect trampoline (`AspergillusV2Shell.Trampoline`).
  - Strictly read-only: executes `check`, `budget`, and `themes` effects; zero source-file
    mutation on target repositories.
  - Zero domain control flow: argument parsing, routing, refusal and outcome classification live
    in the pure `AspergillusV2.Machine.Slice0.step`.
  - Executes one `Effect` at a time, feeds the resulting closed `Event` back to `step`; the loop
    terminates by `State.rank` (`step_emit_rank_lt`), with no fuel.
  - Renders `TerminalOutcome` for `--json` and text, and maps `ExitCode` to the process status.
-/

namespace AspergillusV2Shell.Trampoline

open Lean (Json)
open AspergillusV2.Cli
open AspergillusV2.CstBudget
open AspergillusV2.Dedupe
open AspergillusV2.Dedupe.ThemeExtract
open AspergillusV2.Machine.Slice0
open AspergillusV2.Types
open AspergillusV2.Types.Values
open AspergillusV2.Types.Domain
open AspergillusV2.TypeDoctrine
open AspergillusV2.WorkspaceLayout
open AspergillusV2Shell.Doctrine

private def resolveRepoPath (selection : RepoSelection) (pkgScope : PackageScope)
    (replayExternal : ExternalReplayPolicy) : IO Event := do
  let remedy := NonEmptyText.ofLiteral "pass an existing readable repository directory"
  match ← (IO.FS.realPath (System.FilePath.mk selection.rawPath)).toBaseIO with
  | .error e =>
    pure (.repoPathRefused (mkRefusal "repo path: "
      s!"cannot resolve repository path '{selection.rawPath}': {e}" remedy))
  | .ok abs =>
    match NonEmptyText.parse abs.toString with
    | .error e => pure (.repoPathRefused (mkRefusal "repo path: " e remedy))
    | .ok path => pure (.repoPathResolved { path, pkgScope, replayExternal })

private def runDoctrine (repo : TargetRepo) : IO Event := do
  let remedy := NonEmptyText.ofLiteral "inspect the repository build graph and rerun"
  match ← (runDoctrineCheck.run repo).run with
  | .error r => pure (.doctrineRefused r)
  | .ok (.violations []) =>
    pure (.doctrineRefused (mkRefusal "doctrine: "
      "violations outcome carried no violations" remedy))
  | .ok (.violations (v :: vs)) => pure (.doctrineViolations ⟨v, vs⟩)
  | .ok (.clean summary) => pure (.doctrineClean summary.toCleanReport)

private def preloadEnvWithParsers (searchPath : Lean.SearchPath) (imports : Array Lean.Import) :
    IO (Except String Lean.Environment) := do
  let prevSearchPath ← Lean.searchPathRef.get
  try
    if !searchPath.isEmpty then
      Lean.searchPathRef.set searchPath
    let effImports := if imports.isEmpty then #[{ module := `Init }] else imports
    AspergillusV2Shell.ExternalTool.enableLeanFrontendInitializers
    match ← (Lean.importModules effImports {} (loadExts := true)).toBaseIO with
    | .error err =>
      return .error s!"preloadEnvWithParsers: Lean.importModules failed: {err}"
    | .ok env =>
      return .ok env
  finally
    Lean.searchPathRef.set prevSearchPath

private def runCstBudget (baseDir targetDir : NonEmptyText) (cap : FiniteCount) : IO Event := do
  let remedy := NonEmptyText.ofLiteral
    "verify --base-dir and --target-dir are readable directories with valid Lean 4 syntax"
  let sysroot ←
    match ← AspergillusV2Shell.ExternalTool.resolveLeanParserSysroot with
    | .ok sr   => pure sr
    | .error e => return .budgetRefused (mkRefusal "budget: " e remedy)
  let parserEnv ←
    match ← preloadEnvWithParsers [sysroot / "lib" / "lean"] #[{ module := `Lean }] with
    | .ok env  => pure env
    | .error e => return .budgetRefused (mkRefusal "budget: " e remedy)
  match ← AspergillusV2Shell.CstBudgetOps.measureCstBudgetDirs
      parserEnv (System.FilePath.mk baseDir.raw) (System.FilePath.mk targetDir.raw) cap with
  | .error e                  => pure (.budgetRefused (mkRefusal "budget: " e remedy))
  | .ok (.withinCap summary)  => pure (.budgetWithin summary)
  | .ok (.exceeded violation) => pure (.budgetExceeded violation)

private def runThemeExtract (repo : TargetRepo) : IO Event := do
  let repoRoot := System.FilePath.mk repo.path.raw
  match ← (checkBuildGraph repoRoot repo.pkgScope).run with
  | .error r => pure (.themesRefused r)
  | .ok (.noLeanProject pkgName) =>
    pure (.themesExtracted { packageName := pkgName, report := ThemeExtractReport.empty })
  | .ok (.violations vs) =>
    let detail := "; ".intercalate (vs.map fun v => s!"{v.tag.code}: {v.target.raw}")
    pure (.themesRefused (mkRefusal "themes: "
      s!"build-graph check failed before theme extraction: {detail}"
      (NonEmptyText.ofLiteral "run `aspergillus check` and fix build-graph violations first")))
  | .ok (.readyForEnv disc) =>
    match ← (loadRepoLeanEnv repoRoot disc).run with
    | .error r => pure (.themesRefused r)
    | .ok loaded =>
      let report := extractThemes (loaded.env.setExporting false) disc.checkedModules
      pure (.themesExtracted { packageName := disc.snapshot.packageName, report := report })

private def executeEffect : Effect → IO Event
  | .resolveRepoPath selection pkgScope replayExternal =>
    resolveRepoPath selection pkgScope replayExternal
  | .runDoctrineCheck repo              => runDoctrine repo
  | .runCstBudget baseDir targetDir cap => runCstBudget baseDir targetDir cap
  | .runThemeExtract repo               => runThemeExtract repo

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

private def cstFileAddedJson (f : CstFileAddedNodes) : Json :=
  Json.mkObj [
    ("path", Json.str f.path.raw),
    ("addedCstNodes", Json.num f.addedNodes.val)
  ]

private def cloneMemberJson (m : CloneMember) : Json :=
  Json.mkObj [
    ("module", Json.str m.moduleName.raw),
    ("decl", Json.str m.declName.raw)
  ]

private def coupledTheoremRefJson (r : CoupledTheoremRef) : Json :=
  Json.mkObj [
    ("module", Json.str r.thmMember.moduleName.raw),
    ("decl", Json.str r.thmMember.declName.raw),
    ("thmDagNodes", Json.num r.thmDagNodes.val),
    ("matchedDefCount", Json.num r.matchedDefCount.val)
  ]

private def coupledMotifThemeJson (t : CoupledMotifTheme) : Json :=
  let scopeFields : List (String × Json) :=
    match t.scope with
    | .intraModule m => [("scope", Json.str "intraModule"), ("module", Json.str m.raw)]
    | .crossModule n => [("scope", Json.str "crossModule"), ("moduleCount", Json.num n.val)]
  Json.mkObj (scopeFields ++ [
    ("semanticHead", Json.str t.semanticWitness.code),
    ("holeArity", Json.num t.abstraction.skeleton.holes.length),
    ("defMembers", Json.arr (t.distinctMembers.map cloneMemberJson).toArray),
    ("defDagNodes", Json.num t.defDagNodes.val),
    ("coupledTheorems", Json.arr (t.coupledTheorems.map coupledTheoremRefJson).toArray),
    ("coupledThmDagNodes", Json.num t.coupledThmDagNodes.val),
    ("totalCoupledDagNodes", Json.num t.totalCoupledDagNodes.val)
  ])

private def haveFragmentSiteJson (s : HaveFragmentSite) : Json :=
  Json.mkObj [
    ("module", Json.str s.owner.moduleName.raw),
    ("decl", Json.str s.owner.declName.raw),
    ("binderName", Json.str s.binderName.raw)
  ]

private def repeatedHaveThemeJson (h : RepeatedHaveTheme) : Json :=
  Json.mkObj [
    ("binderName", Json.str h.first.binderName.raw),
    ("propKey", Json.str h.propKey.raw),
    ("propDagNodes", Json.num h.propDagNodes.val),
    ("siteCount", Json.num h.sites.length),
    ("distinctOwners", Json.num h.distinctOwnerCount),
    ("sites", Json.arr (h.sites.map haveFragmentSiteJson).toArray)
  ]

private def tagsJson (items : NonEmpty ViolationKind) : Json :=
  Json.arr ((dedupViolationTagCodes items).map Json.str).toArray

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
  | .themesReady tr =>
    let r := tr.report
    Json.mkObj [
      ("ok", Json.bool true),
      ("command", Json.str "themes"),
      ("packageName", Json.str tr.packageName.rawOrEmpty),
      ("scannedModules", Json.num r.scannedModules.val),
      ("scannedCompDefs", Json.num r.scannedCompDefs.val),
      ("scannedTheorems", Json.num r.scannedTheorems.val),
      ("intraModuleThemes", Json.arr (r.intraModuleThemes.map coupledMotifThemeJson).toArray),
      ("crossModuleThemes", Json.arr (r.crossModuleThemes.map coupledMotifThemeJson).toArray),
      ("repeatedHaveThemes", Json.arr (r.repeatedHaveThemes.map repeatedHaveThemeJson).toArray),
      ("violationTags", Json.arr #[])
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
  | .budgetClean summary => IO.println summary.describe
  | .budgetExceeded violation => IO.eprintln violation.describe
  | .themesReady tr => do
    let r := tr.report
    IO.println s!"themes: {tr.packageName.rawOrEmpty} ({r.scannedModules.val} modules, {r.scannedCompDefs.val} defs, {r.scannedTheorems.val} thms; {r.intraModuleThemes.length} intra, {r.crossModuleThemes.length} cross, {r.repeatedHaveThemes.length} repeated-have)"
    for t in r.intraModuleThemes do
      let modLabel := match t.scope with | .intraModule m => m.raw | .crossModule n => s!"{n.val} mods"
      IO.println s!"  [intra] {modLabel} ({t.semanticWitness.code}): {t.distinctMembers.length} defs, {t.coupledTheorems.length} coupled thms, totalDag={t.totalCoupledDagNodes.val}"
    for t in r.crossModuleThemes do
      let modLabel := match t.scope with | .intraModule m => m.raw | .crossModule n => s!"{n.val} mods"
      IO.println s!"  [cross] {modLabel} ({t.semanticWitness.code}): {t.distinctMembers.length} defs, {t.coupledTheorems.length} coupled thms, totalDag={t.totalCoupledDagNodes.val}"
    for h in r.repeatedHaveThemes do
      IO.println s!"  [have] {h.first.binderName.raw} x{h.sites.length} ({h.distinctOwnerCount} owners, propDag={h.propDagNodes.val})"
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
