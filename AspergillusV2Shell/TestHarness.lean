import Std.Sync.Mutex
import Std.Data.HashMap
import Std.Data.HashSet
import AspergillusV2.Types.Values
import AspergillusV2.Types.Values.Count
import AspergillusV2.TestHarnessSpec
import AspergillusV2.CounterexampleGen

/-!
  Standalone parallel, template-caching E2E test harness (`AspergillusV2Shell.TestHarness`).

  - **100% `IO.Process`-free (`INV-ARCH-10`)**: imports ZERO `AspergillusV2Shell.ExternalTool` /
    `AspergillusV2Shell.Store` / `Lean` modules and invokes ZERO subprocess or dynamic-library
    primitives. All command execution is injected via the `HarnessOps` capability bundle so both
    `aspergillus` and downstream repositories (e.g. `exophial5`) can import this module directly
    without tripping `[unauthorizedSubprocess]`.
  - **Shared template pre-builder & hardlink workspace seeder**: builds each `TemplateRepoSpec`
    once under `<scratch>/templates/<id>` via `ops.runCmd`, then clones it into `<scratch>/cases/<idx>`
    by copying source/config/trace files and hardlinking (with byte-copy fallback) read-only
    compiled artifacts (`.olean`, `.olean.server`, `.olean.private`, `.ilean`, `.o`,
    `.c.o.export`, `.c.o.noexport`) inside `.lake/build`. Mutable Lake metadata (`.trace`, `.hash`,
    `.setup.json`, `.rsp`) is copied so concurrent case rebuilds never mutate shared template inodes.
  - **Bounded parallel worker pool (`runJobsBounded` / `runE2EPlan`)**: dispatches jobs across
    `max 1 maxWorkers` dedicated `IO.asTask` workers backed by a `Std.Mutex` work cursor, preserving
    deterministic input ordering and measuring per-case wall-clock duration via `IO.monoMsNow`.
  - **Total & escape-hatch free**: zero `partial`, zero `unsafe`, zero `pathExists`/`isDir`,
    zero `!`/`getD`/`panic*` escape hatches.
-/

namespace AspergillusV2Shell.TestHarness

open AspergillusV2.Types.Values
open AspergillusV2.TestHarnessSpec
open AspergillusV2.CounterexampleGen

export AspergillusV2.TestHarnessSpec
  (E2ECaseKind CaseResult CaseOutcome PlanSummary TemplateFile TemplateRepoSpec)

/-! ### Section 1: Shell-Boundary Capability & Plan Structures -/

/-- Result of an external command executed through `HarnessOps.runCmd`. -/
structure CmdResult where
  exitCode : UInt32
  stdout   : String
  stderr   : String
  deriving Repr, BEq

/-- Capability bundle injected by the test driver so `TestHarness` remains 100% `IO.Process`-free.
    Arguments to `runCmd`: `(cmd, args, cwd, extraEnv)`. -/
structure HarnessOps where
  runCmd : System.FilePath → Array String → System.FilePath → Array (String × Option String) → IO CmdResult

/-- One isolated end-to-end test case seeded from `templateId` with file overlays/removals. -/
structure E2ECase where
  name         : String
  kind         : E2ECaseKind
  templateId   : String
  overlayFiles : List (String × String)
  removedFiles : List String := []
  action       : HarnessOps → System.FilePath → IO (Except String Unit)

/-- Complete end-to-end test plan with shared templates, cases, and bounded concurrency limit. -/
structure E2EPlan where
  templates  : List TemplateRepoSpec
  cases      : List E2ECase
  maxWorkers : Nat := 4

/-! ### Section 2: Safe Filesystem & Template Cloning Helpers -/

/-- Classify a filesystem path via `lstat` (`symlinkMetadata.toBaseIO`) without `pathExists`/`isDir`.
    Returns `.ok none` strictly on `ENOENT` and fails closed on permission/I/O errors. -/
private def probePathType (p : System.FilePath) : IO (Except String (Option IO.FS.FileType)) := do
  match ← p.symlinkMetadata.toBaseIO with
  | .error (.noFileOrDirectory ..) => return .ok none
  | .error e => return .error s!"cannot stat '{p}': {e}"
  | .ok md => return .ok (some md.type)

/-- Remove a file, symlink, or directory if present; fail closed on unexpected I/O errors. -/
private def removePathIfPresent (p : System.FilePath) : IO (Except String Unit) := do
  match ← probePathType p with
  | .error e => return .error e
  | .ok none => return .ok ()
  | .ok (some .dir) =>
    match ← (IO.FS.removeDirAll p).toBaseIO with
    | .ok () => return .ok ()
    | .error e => return .error s!"failed removing directory '{p}': {e}"
  | .ok (some _) =>
    match ← (IO.FS.removeFile p).toBaseIO with
    | .ok () => return .ok ()
    | .error (.noFileOrDirectory ..) => return .ok ()
    | .error e => return .error s!"failed removing file '{p}': {e}"

/-- Write a text file safely (unlinking any existing hardlink first so template inodes are never
    mutated in place, and creating parent directories as needed). -/
private def writeFixtureFile (root : System.FilePath) (relPath content : String) :
    IO (Except String Unit) := do
  match validateRelPath relPath with
  | .error e => return .error e
  | .ok () =>
    let dst := root / relPath
    match ← removePathIfPresent dst with
    | .error e => return .error e
    | .ok () =>
      match dst.parent with
      | some parent =>
        match ← (IO.FS.createDirAll parent).toBaseIO with
        | .ok () => pure ()
        | .error e => return .error s!"failed creating parent directory '{parent}': {e}"
      | none => pure ()
      match ← (IO.FS.writeFile dst content).toBaseIO with
      | .ok () => return .ok ()
      | .error e => return .error s!"failed writing '{dst}': {e}"

/-- Write a binary file safely (unlinking any existing hardlink first and creating parent dirs). -/
private def writeFixtureBytes (root : System.FilePath) (relPath : String) (content : ByteArray) :
    IO (Except String Unit) := do
  match validateRelPath relPath with
  | .error e => return .error e
  | .ok () =>
    let dst := root / relPath
    match ← removePathIfPresent dst with
    | .error e => return .error e
    | .ok () =>
      match dst.parent with
      | some parent =>
        match ← (IO.FS.createDirAll parent).toBaseIO with
        | .ok () => pure ()
        | .error e => return .error s!"failed creating parent directory '{parent}': {e}"
      | none => pure ()
      match ← (IO.FS.writeBinFile dst content).toBaseIO with
      | .ok () => return .ok ()
      | .error e => return .error s!"failed writing '{dst}': {e}"

/-- Copy raw bytes from `src` to `dst`. -/
private def copyFileBytes (src dst : System.FilePath) : IO (Except String Unit) := do
  match ← (IO.FS.readBinFile src).toBaseIO with
  | .error e => return .error s!"failed reading '{src}': {e}"
  | .ok bytes =>
    match ← (IO.FS.writeBinFile dst bytes).toBaseIO with
    | .error e => return .error s!"failed writing '{dst}': {e}"
    | .ok () => return .ok ()

/-- Hardlink `src` to `dst`, falling back to a byte copy strictly on unsupported-operation
    (`EXDEV`, `ENOSYS`, `EOPNOTSUPP`, ...) or link-limit (`EMLINK`) errors, and failing closed on
    unexpected filesystem errors. -/
private def hardLinkOrCopy (src dst : System.FilePath) : IO (Except String Unit) := do
  match ← (IO.FS.hardLink src dst).toBaseIO with
  | .ok () => return .ok ()
  | .error (.unsupportedOperation ..) | .error (.resourceExhausted ..) => copyFileBytes src dst
  | .error e => return .error s!"failed hardlinking '{src}' to '{dst}': {e}"

/-- Structural depth-bounded recursive directory cloner (zero `partial`). -/
private def cloneDirRec (rem : Nat) (parentWasLake inLakeBuild : Bool)
    (src dst : System.FilePath) : IO (Except String Unit) := do
  match rem with
  | 0 =>
    return .error s!"template clone exceeded maximum directory depth ({maxCloneDepth}) at '{src}'"
  | rem' + 1 =>
    match ← (IO.FS.createDirAll dst).toBaseIO with
    | .error e => return .error s!"failed creating directory '{dst}': {e}"
    | .ok () => pure ()
    let entries ←
      match ← src.readDir.toBaseIO with
      | .ok es => pure es
      | .error e => return .error s!"failed reading directory '{src}': {e}"
    for entry in entries do
      let name := entry.fileName
      let srcChild := src / name
      let dstChild := dst / name
      match ← probePathType srcChild with
      | .error e => return .error e
      | .ok none => pure ()
      | .ok (some .dir) =>
        let nextParentWasLake := !inLakeBuild && !parentWasLake && name == ".lake"
        let nextInLakeBuild := inLakeBuild || (parentWasLake && name == "build")
        match ← cloneDirRec rem' nextParentWasLake nextInLakeBuild srcChild dstChild with
        | .ok () => pure ()
        | .error e => return .error e
      | .ok (some .file) =>
        let stepRes ←
          if inLakeBuild && isHardlinkableBuildArtifact name then
            hardLinkOrCopy srcChild dstChild
          else
            copyFileBytes srcChild dstChild
        match stepRes with
        | .ok () => pure ()
        | .error e => return .error e
      | .ok (some .symlink) =>
        match ← srcChild.metadata.toBaseIO with
        | .ok md =>
          if md.type == .file then
            match ← copyFileBytes srcChild dstChild with
            | .ok () => pure ()
            | .error e => return .error e
          else
            return .error s!"refusing to clone non-file symlink '{srcChild}' in template"
        | .error e =>
          return .error s!"cannot resolve symlink '{srcChild}' in template: {e}"
      | .ok (some .other) =>
        return .error s!"refusing to clone special file '{srcChild}' in template"
    return .ok ()

/-- Clone a prebuilt template directory into a fresh `caseDir`, copying source/config/trace files
    and hardlinking (with copy fallback) read-only `.olean`/`.ilean`/`.o` artifacts inside
    `.lake/build`. -/
def cloneTemplateDir (templateDir caseDir : System.FilePath) : IO (Except String Unit) := do
  match ← removePathIfPresent caseDir with
  | .error e => return .error e
  | .ok () => cloneDirRec maxCloneDepth false false templateDir caseDir

/-- Apply `removedFiles` (first) and `overlayFiles` (second, copy-on-write safe) inside `caseDir`. -/
def applyCaseEdits (caseDir : System.FilePath) (removedFiles : List String)
    (overlayFiles : List (String × String)) : IO (Except String Unit) := do
  for rel in removedFiles do
    match validateRelPath rel with
    | .error e => return .error e
    | .ok () =>
      match ← removePathIfPresent (caseDir / rel) with
      | .ok () => pure ()
      | .error e => return .error e
  for (rel, content) in overlayFiles do
    match ← writeFixtureFile caseDir rel content with
    | .ok () => pure ()
    | .error e => return .error e
  return .ok ()

/-- Apply every edit in a pure `CounterexamplePlan` inside `caseDir` using `lstat` probing
    (`probePathType`, zero `pathExists`) and copy-on-write unlinking (`writeFixtureFile`) so
    hardlinked template inodes are never mutated in place. -/
def runCounterexamplePlan (caseDir : System.FilePath) (plan : CounterexamplePlan) :
    IO (Except String Unit) := do
  for edit in plan.edits do
    let rel := edit.relPath.raw
    match validateRelPath rel with
    | .error e => return .error e
    | .ok () =>
      let dst := caseDir / rel
      match edit.kind with
      | .deleteFile =>
        match ← removePathIfPresent dst with
        | .ok () => pure ()
        | .error e => return .error e
      | .writeFile =>
        match ← writeFixtureFile caseDir rel edit.content.raw with
        | .ok () => pure ()
        | .error e => return .error e
      | .appendFile =>
        match ← probePathType dst with
        | .error e => return .error e
        | .ok none =>
          return .error s!"cannot append to missing counterexample target '{dst}'"
        | .ok (some .dir) =>
          return .error s!"cannot append to directory '{dst}'"
        | .ok (some .other) =>
          return .error s!"cannot append to special file '{dst}'"
        | .ok (some .file) | .ok (some .symlink) =>
          match ← (IO.FS.readFile dst).toBaseIO with
          | .error e => return .error s!"failed reading '{dst}' for append: {e}"
          | .ok old =>
            match ← writeFixtureFile caseDir rel (old ++ edit.content.raw) with
            | .ok () => pure ()
            | .error e => return .error e
      | .prependFile =>
        match ← probePathType dst with
        | .error e => return .error e
        | .ok none =>
          return .error s!"cannot prepend to missing counterexample target '{dst}'"
        | .ok (some .dir) =>
          return .error s!"cannot prepend to directory '{dst}'"
        | .ok (some .other) =>
          return .error s!"cannot prepend to special file '{dst}'"
        | .ok (some .file) | .ok (some .symlink) =>
          match ← (IO.FS.readFile dst).toBaseIO with
          | .error e => return .error s!"failed reading '{dst}' for prepend: {e}"
          | .ok old =>
            match ← writeFixtureFile caseDir rel (edit.content.raw ++ old) with
            | .ok () => pure ()
            | .error e => return .error e
  return .ok ()

/-- Materialize and build a single `TemplateRepoSpec` into `templateDir` via `ops.runCmd`. -/
private def buildTemplateRepo (ops : HarnessOps) (templateDir : System.FilePath)
    (spec : TemplateRepoSpec) : IO (Except String Unit) := do
  match validateTemplateId spec.id.raw with
  | .error e => return .error e
  | .ok () => pure ()
  match ← removePathIfPresent templateDir with
  | .error e => return .error e
  | .ok () => pure ()
  match ← (IO.FS.createDirAll templateDir).toBaseIO with
  | .error e => return .error s!"failed creating template directory '{templateDir}': {e}"
  | .ok () => pure ()
  for f in spec.files do
    match ← writeFixtureBytes templateDir f.relPath.raw f.content.raw with
    | .ok () => pure ()
    | .error e => return .error e
  if !spec.buildArgs.isEmpty then
    let cmdRes ←
      try
        let r ← ops.runCmd (System.FilePath.mk "lake") (spec.buildArgs.map (·.raw)).toArray templateDir #[]
        pure (Except.ok r)
      catch e =>
        pure (Except.error s!"template '{spec.id.raw}' build threw IO error: {e}")
    match cmdRes with
    | .error e => return .error e
    | .ok r =>
      if r.exitCode != 0 then
        let combined := (r.stderr ++ "\n" ++ r.stdout).trimAscii.toString
        return .error s!"template '{spec.id.raw}' build failed (exit {r.exitCode}): {combined}"
  return .ok ()

/-! ### Section 3: Bounded Parallel Task Pool & Plan Runner -/

/-- Run a single job catching any unhandled `IO.Error` and measuring monotonic wall-clock ms. -/
private def executeSingleJob (name : String) (kind : E2ECaseKind)
    (act : IO (Except String Unit)) : IO CaseOutcome := do
  let t0 ← IO.monoMsNow
  let res ←
    try
      act
    catch e =>
      pure (Except.error s!"unhandled IO error: {e}")
  let t1 ← IO.monoMsNow
  let durationMs := t1 - t0
  match res with
  | .ok () =>
    return CaseOutcome.mkPassed name kind durationMs
  | .error err =>
    return CaseOutcome.mkFailed name kind durationMs err

/-- Execute typed jobs concurrently across a bounded worker pool of size `max 1 maxWorkers`
    using `IO.asTask (prio := .dedicated)` + `IO.wait`, preserving exact input ordering. -/
def runTypedJobsBounded (maxWorkers : Nat)
    (jobs : List (String × E2ECaseKind × IO (Except String Unit))) :
    IO (Nat × Nat × List CaseOutcome) := do
  let jobArr := jobs.toArray
  let total := jobArr.size
  if total == 0 then
    return (0, 0, [])
  let workerCount := Nat.min (Nat.max 1 maxWorkers) total
  let nextIdxMutex ← Std.Mutex.new (0 : Nat)
  let workerLoop : IO (Array (Nat × CaseOutcome)) := do
    let mut collected : Array (Nat × CaseOutcome) := #[]
    for _ in [:total] do
      let idx? ← nextIdxMutex.atomically do
        let cur ← get
        if cur < total then
          set (cur + 1)
          pure (some cur)
        else
          pure none
      match idx? with
      | none => break
      | some idx =>
        match jobArr[idx]? with
        | none => break
        | some (name, kind, act) =>
          let outcome ← executeSingleJob name kind act
          collected := collected.push (idx, outcome)
    return collected
  let mut tasks : Array (Task (Except IO.Error (Array (Nat × CaseOutcome)))) := #[]
  for _ in [:workerCount] do
    let task ← IO.asTask (prio := .dedicated) workerLoop
    tasks := tasks.push task
  let mut slots : Array (Option CaseOutcome) := Array.replicate total none
  let mut workerErrors : List String := []
  for task in tasks do
    match ← IO.wait task with
    | .ok pairs =>
      for (idx, outcome) in pairs do
        if h : idx < slots.size then
          slots := slots.set idx (some outcome) h
    | .error ioErr =>
      workerErrors := s!"{ioErr}" :: workerErrors
  let workerErrDetail :=
    match workerErrors.reverse with
    | [] => "worker exited without producing a case outcome"
    | errs => "worker task failed: " ++ "; ".intercalate errs
  let mut ordered : List CaseOutcome := []
  let mut passed : Nat := 0
  let mut failed : Nat := 0
  for h : i in [:total] do
    let (fallbackName, fallbackKind, _) := jobArr[i]
    let outcome : CaseOutcome :=
      match slots[i]? with
      | some (some o) => o
      | _ => CaseOutcome.mkFailed fallbackName fallbackKind 0 workerErrDetail
    if outcome.passed then
      passed := passed + 1
    else
      failed := failed + 1
    ordered := outcome :: ordered
  return (passed, failed, ordered.reverse)

/-- Execute named jobs concurrently in a bounded worker pool of size `max 1 maxWorkers`
    using `IO.asTask (prio := .dedicated)` + `IO.wait`, preserving deterministic input ordering
    and measuring per-job wall-clock duration (`IO.monoMsNow`). -/
def runJobsBounded (maxWorkers : Nat)
    (jobs : List (String × IO (Except String Unit))) :
    IO (Nat × Nat × List CaseOutcome) :=
  runTypedJobsBounded maxWorkers (jobs.map fun (name, act) => (name, .externalBoundary, act))

/-- Execute an entire `E2EPlan`:
    1. Builds all unique `TemplateRepoSpec`s once under `<scratchRoot>/templates/<id>` in bounded
       parallel via `ops.runCmd`.
    2. Clones each case's template into `<scratchRoot>/cases/<idx>` (hardlinking read-only
       `.olean`/`.ilean`/`.o` artifacts inside `.lake/build`), applies `removedFiles` and
       `overlayFiles`, and executes `action ops caseDir` across a bounded worker pool.
    3. Prints deterministic `PASS:` / `FAIL:` lines in exact `plan.cases` order followed by a
       slowest-5 timing summary and aggregate counts. -/
def runE2EPlan (ops : HarnessOps) (scratchRoot : System.FilePath) (plan : E2EPlan) :
    IO PlanSummary := do
  let planStart ← IO.monoMsNow
  let templatesRoot := scratchRoot / "templates"
  let casesRoot := scratchRoot / "cases"
  IO.FS.createDirAll templatesRoot
  IO.FS.createDirAll casesRoot

  -- Validate template IDs and detect duplicates before spawning parallel template builds.
  let mut seenIds : Std.HashSet String := {}
  let mut dupIds : Std.HashSet String := {}
  for spec in plan.templates do
    if seenIds.contains spec.id.raw then
      dupIds := dupIds.insert spec.id.raw
    else
      seenIds := seenIds.insert spec.id.raw

  let mut uniqueTemplatesRev : List TemplateRepoSpec := []
  let mut emittedIds : Std.HashSet String := {}
  for spec in plan.templates do
    if !emittedIds.contains spec.id.raw then
      emittedIds := emittedIds.insert spec.id.raw
      uniqueTemplatesRev := spec :: uniqueTemplatesRev
  let uniqueTemplates := uniqueTemplatesRev.reverse

  let templateJobs : List (String × IO (Except String Unit)) :=
    uniqueTemplates.map fun spec =>
      let act : IO (Except String Unit) :=
        if dupIds.contains spec.id.raw then
          pure (.error s!"duplicate template id '{spec.id.raw}' in E2EPlan")
        else
          buildTemplateRepo ops (templatesRoot / spec.id.raw) spec
      (spec.id.raw, act)

  let (_, _, templateOutcomes) ← runJobsBounded plan.maxWorkers templateJobs

  let mut templateMap : Std.HashMap String (Except String System.FilePath) := {}
  for outcome in templateOutcomes do
    if outcome.passed then
      templateMap := templateMap.insert outcome.name.raw (.ok (templatesRoot / outcome.name.raw))
      IO.println s!"TEMPLATE PASS: {outcome.name} ({outcome.durationMs}ms)"
    else
      let errMsg :=
        match outcome.error with
        | some e => e
        | none => "template build failed"
      templateMap := templateMap.insert outcome.name.raw (.error errMsg)
      IO.println s!"TEMPLATE FAIL: {outcome.name} ({outcome.durationMs}ms): {errMsg}"

  let indexedCases := plan.cases.zipIdx
  let caseJobs : List (String × E2ECaseKind × IO (Except String Unit)) :=
    indexedCases.map fun (c, idx) =>
      let act : IO (Except String Unit) := do
        match templateMap[c.templateId]? with
        | none =>
          return .error s!"unknown templateId '{c.templateId}' for case '{c.name}'"
        | some (.error terr) =>
          return .error s!"template '{c.templateId}' unavailable: {terr}"
        | some (.ok templateDir) =>
          let caseDir := casesRoot / toString idx
          match ← cloneTemplateDir templateDir caseDir with
          | .error e => return .error e
          | .ok () =>
            match ← applyCaseEdits caseDir c.removedFiles c.overlayFiles with
            | .error e => return .error e
            | .ok () => c.action ops caseDir
      (c.name, c.kind, act)

  let (passed, failed, outcomes) ← runTypedJobsBounded plan.maxWorkers caseJobs

  for o in outcomes do
    if o.passed then
      IO.println s!"PASS: {o.name} ({o.durationMs}ms)"
    else
      let errMsg :=
        match o.error with
        | some e => e
        | none => "unknown error"
      IO.println s!"FAIL: {o.name} ({o.durationMs}ms): {errMsg}"

  let slowest := topSlowest 5 outcomes
  if !slowest.isEmpty then
    IO.println "Slowest 5 cases:"
    for (o, idx) in slowest.zipIdx do
      let status := if o.passed then "PASS" else "FAIL"
      IO.println s!"  {idx + 1}. {o.name} [{o.kind.label}] ({o.durationMs}ms) [{status}]"

  let planEnd ← IO.monoMsNow
  let totalMs := planEnd - planStart
  IO.println s!"Summary: {passed} passed, {failed} failed ({totalMs}ms total)"
  return {
    passed   := FiniteCount.saturate passed
    failed   := FiniteCount.saturate failed
    totalMs  := FiniteCount.saturate totalMs
    outcomes := outcomes
  }

end AspergillusV2Shell.TestHarness
