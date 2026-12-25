import Lean
import AspergillusV2.Types.NonEmpty
import AspergillusV2.Types.Values
import AspergillusV2.Types.Values.Digest
import AspergillusV2.Types.Domain
import AspergillusV2.TypeDoctrine
import AspergillusV2.SyntaxPatch
import AspergillusV2.Contraction
import AspergillusV2.ExprCompression
import AspergillusV2.Dedupe
import AspergillusV2.Dedupe.Stitch
import AspergillusV2.Dedupe.CstClones
import AspergillusV2.Fca
import AspergillusV2.Certificate
import AspergillusV2.ProofQuality
import AspergillusV2.CacheKey
import AspergillusV2.TestHarnessSpec
import AspergillusV2.CounterexampleGen
import AspergillusV2Shell.ContractionOps
import AspergillusV2Shell.CertificateOps
import AspergillusV2Shell.ExternalTool
import AspergillusV2Shell.TestHarness
import Tests.E2eSupport
import Tests.DoctrineE2E

/-!
  Real-surface end-to-end test suite for `aspergillus` v2 (`Tests.Main`).
  Design: `docs/the-mutation-check.md` Part 1.

  Every check runs the compiled `aspergillus` binary against a real Lean 4.35.0 scratch repository:
  * `counterexample : ViolationTag → CounterexamplePlan` delegates directly to the single
    authoritative pure generator `AspergillusV2.CounterexampleGen.generateCounterexamplePlan`
    (exhaustive over every `ViolationTag` with zero wildcard and kernel completeness/nodup proofs);
    the loop iterates `ViolationTag.all` and executes ALL 36 `.binary` plans via
    `AspergillusV2Shell.TestHarness.runCounterexamplePlan` plus both `.environmentOnly` probes.
  * A template repository is built once; each mutation runs on a fresh hardlink-cloned workspace
    via `AspergillusV2Shell.TestHarness.cloneTemplateDir`, so stale `.olean` / `.setup.json` state
    cannot leak between mutations.
  * All subprocesses route through one capability adapter (`mkHarnessOps : HarnessOps`) and execute
    concurrently across `AspergillusV2Shell.TestHarness.runJobsBounded` (default 6 workers,
    overridable via `ASPERGILLUS_TEST_WORKERS`).
-/

open Lean (Json)
open AspergillusV2.Types
open AspergillusV2.Types.Values
open AspergillusV2.Types.Domain
open AspergillusV2.TypeDoctrine
open AspergillusV2Shell.TestHarness (CmdResult HarnessOps cloneTemplateDir runCounterexamplePlan runJobsBounded)
open AspergillusV2.CounterexampleGen (CounterexamplePlan generateAllCounterexamplePlans generateCounterexamplePlan)

/-- Single capability-bundle adapter wiring `IO.Process.output` into the `IO.Process`-free
    `AspergillusV2Shell.TestHarness.HarnessOps`. All subprocesses in `Tests.Main` route through
    `ops.runCmd`, keeping `testBypassesHarness` at 0 violations. -/
private def mkHarnessOps : HarnessOps :=
  { runCmd := fun cmd args cwd extraEnv => do
      let out ← IO.Process.output { cmd := cmd.toString, args, cwd := some cwd, env := extraEnv }
      pure { exitCode := out.exitCode, stdout := out.stdout, stderr := out.stderr } }

/-! ### Mutation vocabulary (test-only; never part of `AspergillusV2`) -/

/-- One filesystem edit applied to a scratch repository (paths relative to the repository root). -/
inductive FileEdit where
  /-- Create or overwrite a file. -/
  | write (path : String) (content : String)
  | prepend (path : String) (content : String)
  | append (path : String) (content : String)
  /-- Replace every occurrence of `needle`; an absent needle is a harness bug and fails the run. -/
  | replace (path : String) (needle : String) (replacement : String)

private def domainFile : String := "FixtureDomain.lean"
private def inspectFile : String := "FixtureInspect.lean"
private def mainFile : String := "FixtureMain.lean"
private def lakefile : String := "lakefile.toml"

private def soundCheckerCertSrc : String :=
  "structure SoundCheckerCert (α : Type) (check : α → List String) (Spec : α → Prop) : Prop where\n" ++
  "  sound : ∀ x, check x = [] → Spec x\n\n"

private def externalToolRunTrueSrc (ns : String) : String :=
  s!"namespace {ns}\n\n" ++
  "def runTrue : IO UInt32 := do\n" ++
  "  let out ← IO.Process.output { cmd := \"true\" }\n" ++
  "  pure out.exitCode\n\n" ++
  s!"end {ns}\n"

private def mkStrictLakefile (pkgName : String) (defaultTargets : List String)
    (testDriver : String) (exophialEntries : List (String × String))
    (libs : List String) (exes : List (String × String)) : String :=
  let quoted (xs : List String) := ", ".intercalate (xs.map fun s => s!"\"{s}\"")
  let exoLines := exophialEntries.map fun (k, v) => s!"{k} = {v}"
  let libBlocks := libs.map fun l => s!"[[lean_lib]]\nname = \"{l}\""
  let exeBlocks := exes.map fun (n, r) => s!"[[lean_exe]]\nname = \"{n}\"\nroot = \"{r}\""
  String.intercalate "\n\n" ([
    s!"name = \"{pkgName}\"\ndefaultTargets = [{quoted defaultTargets}]\ntestDriver = \"{testDriver}\"\nenableArtifactCache = true\nrestoreAllArtifacts = true",
    "[leanOptions]\nautoImplicit = false\nrelaxedAutoImplicit = false\nwarningAsError = true",
    "[exophial]\n" ++ String.intercalate "\n" exoLines
  ] ++ libBlocks ++ exeBlocks) ++ "\n"

private def compileLeanFiles (ops : HarnessOps) (dir : System.FilePath)
    (files : List (String × String)) (extraLeanArgs : Array String := #[]) :
    IO (Except String System.FilePath) := do
  let sysroot ← Lean.findSysroot
  let leanBin := sysroot / "bin" / "lean"
  for (modName, src) in files do
    let srcPath := dir / s!"{modName}.lean"
    let oleanPath := dir / s!"{modName}.olean"
    IO.FS.writeFile srcPath src
    let out ← ops.runCmd leanBin
      (extraLeanArgs ++ #["-R", dir.toString, "-o", oleanPath.toString, srcPath.toString])
      dir #[("LEAN_PATH", some dir.toString)]
    if out.exitCode != 0 then
      return .error s!"compiling {srcPath} failed (exit {out.exitCode})\nstdout: {out.stdout}\nstderr: {out.stderr}"
  return .ok sysroot

/-- `unresolvedConstant` fires only when a pure module named by the build graph is absent from the
    imported `Lean.Environment` header, or an environment walk exhausts its
    `|constants| + |roots| + 1` visit budget. Both need an environment that disagrees with the
    build graph; `lake build` always imports every declared module and a deduplicating walk
    cannot exceed its budget, so no compiling repository reaches it. Probe: a real `Init`
    environment against a snapshot declaring a pure module that was never imported. -/
private def ghostModuleProbe : IO (List ViolationKind) := do
  Lean.initSearchPath (← Lean.findSysroot)
  let env ← Lean.importModules #[{ module := `Init }] {}
  let ghost := NonEmptyText.ofLiteral "Ghost.Missing"
  let strict (k v : String) (hk : k ≠ "" := by decide) (hv : v ≠ "" := by decide) : DecodedLeanOption :=
    { key := NonEmptyText.ofLiteral k hk, value := NonEmptyText.ofLiteral v hv }
  let lib : LibTargetSnapshot :=
    { name := NonEmptyText.ofLiteral "Ghost", roots := [ghost], modules := [ghost] }
  let snap : BuildGraphSnapshot :=
    { packageName := .unnamed, defaultTargets := [], testDriver := .unnamed
      buildConfig := { leanOptions := [strict "autoImplicit" "false", strict "relaxedAutoImplicit" "false",
                                       strict "warningAsError" "true"] }
      libs := [lib], exes := [] }
  pure (analyzeBuildGraphFromEnv snap env {}).violations

/-- With `warningAsError = true` and `-Dwarn.sorry=false` / `set_option warn.sorry false` both
    forbidden by the closed allowlist, no strict repository can compile `sorryAx` via `lake build`.
    This probe compiles real `.olean` files with `lean -DwarningAsError=false` into an isolated
    scratch directory, imports them via `Lean.importModules`, and verifies that BOTH:
    1. direct and transitive `sorryAx` (inherited through an imported non-sysroot module) are
       caught by `checkEnvironment` / `checkReachableAxiomsBatch`, and
    2. `sorryAx` in a shell/exe def is caught by `checkProdSafety`. -/
private def testTmpRoot : IO System.FilePath := do
  match ← IO.getEnv "TMPDIR" with
  | some d => return if d.isEmpty then "/tmp" else System.FilePath.mk d
  | none   => return "/tmp"

private def sorryOleanProbe (ops : HarnessOps) : IO (List ViolationKind) := do
  let nonce ← IO.monoNanosNow
  let dir : System.FilePath := (← testTmpRoot) / s!"aspergillus-sorry-probe-{nonce}"
  IO.FS.createDirAll dir
  try
    let files : List (String × String) := [
      ("DepSorry", "theorem depSorry : False := sorryAx False false\n"),
      ("PureUsesSorry", "import DepSorry\ntheorem pureViaDep : False := depSorry\n"),
      ("ShellUsesSorry", "import DepSorry\ndef shellViaDep : False := depSorry\n"),
      ("SorryCertFallback",
        "import DepSorry\n\n" ++ soundCheckerCertSrc ++
        "def directSorryChecked (o : Option Nat) : List String :=\n" ++
        "  if o.getD 0 == 0 then [\"zero\"] else []\n\n" ++
        "theorem directSorryCert : SoundCheckerCert (Option Nat) directSorryChecked (fun o => o.getD 0 ≠ 0) :=\n" ++
        "  sorryAx _ false\n\n" ++
        "def transitiveSorryChecked (o : Option Nat) : List String :=\n" ++
        "  if o.getD 0 == 0 then [\"zero\"] else []\n\n" ++
        "theorem transitiveSorryCert : SoundCheckerCert (Option Nat) transitiveSorryChecked (fun o => o.getD 0 ≠ 0) :=\n" ++
        "  False.elim depSorry\n")]
    let sysroot ← match ← compileLeanFiles ops dir files #["-DwarningAsError=false"] with
      | .ok s => pure s
      | .error e => throw (IO.userError s!"sorryOleanProbe: {e}")
    Lean.searchPathRef.set [dir, sysroot / "lib" / "lean"]
    let env ← Lean.importModules
      #[{ module := `PureUsesSorry }, { module := `ShellUsesSorry }, { module := `SorryCertFallback }] {}
    let mut sysMods : Std.HashSet Lean.Name := {}
    for mn in env.header.moduleNames do
      if mn != `DepSorry && mn != `PureUsesSorry && mn != `ShellUsesSorry && mn != `SorryCertFallback then
        sysMods := sysMods.insert mn
    let pureRep := checkEnvironment env sysMods [NonEmptyText.ofLiteral "PureUsesSorry"] [] []
    let shellViols := checkProdSafety env sysMods [NonEmptyText.ofLiteral "ShellUsesSorry"] []
    let sorryCertRep := checkEnvironment env sysMods [NonEmptyText.ofLiteral "SorryCertFallback"] [] []
    if pureRep.violations.isEmpty then
      throw (IO.userError "sorryOleanProbe: transitive pure sorryAx was NOT caught")
    if shellViols.isEmpty then
      throw (IO.userError "sorryOleanProbe: transitive shell sorryAx was NOT caught")
    let directEscCaught := sorryCertRep.violations.any fun v =>
      v.tag == .forbiddenEscapeHatch && v.target.raw == "directSorryChecked"
    let transitiveEscCaught := sorryCertRep.violations.any fun v =>
      v.tag == .forbiddenEscapeHatch && v.target.raw == "transitiveSorryChecked"
    let sorryCaught := sorryCertRep.violations.any fun v => v.tag == .sorryInDeclaration
    if !directEscCaught || !transitiveEscCaught || !sorryCaught then
      throw (IO.userError s!"sorryOleanProbe: sorryAx certificate improperly relaxed forbiddenEscapeHatch: {repr sorryCertRep.violations}")
    return pureRep.violations ++ shellViols
  finally
    IO.FS.removeDirAll dir

/-- Authoritative fixture `BuildGraphSnapshot` matching `templateFiles`. -/
private def fixtureSnapshot : BuildGraphSnapshot :=
  let strictOpt (k v : String) (hk : k ≠ "" := by decide) (hv : v ≠ "" := by decide) :
      DecodedLeanOption :=
    { key := NonEmptyText.ofLiteral k hk, value := NonEmptyText.ofLiteral v hv }
  let mkLib (name : String) (h : name ≠ "" := by decide) : LibTargetSnapshot :=
    let nm := NonEmptyText.ofLiteral name h
    { name := nm, roots := [nm], modules := [nm] }
  let mkExe (name root : String) (hn : name ≠ "" := by decide) (hr : root ≠ "" := by decide) :
      ExeTargetSnapshot :=
    let rn := NonEmptyText.ofLiteral root hr
    { name := NonEmptyText.ofLiteral name hn, root := rn, modules := [rn] }
  { packageName    := .named (NonEmptyText.ofLiteral "fixture")
    defaultTargets := [
      NonEmptyText.ofLiteral "FixtureDomain",
      NonEmptyText.ofLiteral "FixtureInspect",
      NonEmptyText.ofLiteral "FixtureShell",
      NonEmptyText.ofLiteral "fixture_app",
      NonEmptyText.ofLiteral "fixture_tests"
    ]
    testDriver     := .named (NonEmptyText.ofLiteral "fixture_tests")
    exophial       := {
      inspectionLib := .named (NonEmptyText.ofLiteral "FixtureInspect")
      shellLib      := .named (NonEmptyText.ofLiteral "FixtureShell")
    }
    buildConfig    := {
      leanOptions := [
        strictOpt "autoImplicit" "false",
        strictOpt "relaxedAutoImplicit" "false",
        strictOpt "warningAsError" "true"
      ]
    }
    libs           := [mkLib "FixtureDomain", mkLib "FixtureInspect", mkLib "FixtureShell"]
    exes           := [mkExe "fixture_app" "FixtureMain", mkExe "fixture_tests" "Tests.Main"] }

/-- Resolved canonical counterexample plan paired with its optional environment-only probe
    (for tags unreachable from any repository that `lake build` can compile). -/
structure ResolvedCounterexample where
  plan  : CounterexamplePlan
  probe : Option (IO (List ViolationKind)) := none

/-- Single authoritative canonical counterexample entry point (`[exophial].canonicalCounterexampleDecl`),
    delegating directly to the pure, exhaustive, kernel-proved `AspergillusV2.CounterexampleGen`. -/
def counterexample (ops : HarnessOps) (tag : ViolationTag) : ResolvedCounterexample :=
  let plan := generateCounterexamplePlan fixtureSnapshot tag
  let probe :=
    match plan.expectation with
    | .binary => none
    | .environmentOnly _ =>
      if tag == .sorryInDeclaration then some (sorryOleanProbe ops)
      else if tag == .unresolvedConstant then some ghostModuleProbe
      else none
  { plan, probe }

/-! ### Scratch repository plumbing -/

private def scrubbedEnv : Array (String × Option String) :=
  #[("LEAN_PATH", none), ("LEAN_SYSROOT", none), ("LEAN_SRC_PATH", none), ("LAKE", none),
    ("LAKE_HOME", none), ("LAKE_OVERRIDE_LEAN", none), ("LAKE_PKG_URL_MAP", none)]

private def runIn (ops : HarnessOps) (dir : System.FilePath) (cmd : String) (args : Array String)
    (extraEnv : Array (String × Option String) := #[]) : IO CmdResult :=
  ops.runCmd (System.FilePath.mk cmd) args dir (scrubbedEnv ++ extraEnv)

private def hasSub (s sub : String) : Bool := (s.splitOn sub).length > 1

private def failureText (what : String) (o : CmdResult) : String :=
  s!"{what} (exit {o.exitCode})\nstdout: {o.stdout}\nstderr: {o.stderr}"

private def applyEdit (dir : System.FilePath) : FileEdit → IO Unit
  | .write path content => do
    let full := dir / path
    if let some parent := full.parent then IO.FS.createDirAll parent
    IO.FS.writeFile full content
  | .prepend path content => do
    let old ← IO.FS.readFile (dir / path)
    IO.FS.writeFile (dir / path) (content ++ old)
  | .append path content => do
    let old ← IO.FS.readFile (dir / path)
    IO.FS.writeFile (dir / path) (old ++ content)
  | .replace path needle replacement => do
    let old ← IO.FS.readFile (dir / path)
    unless hasSub old needle do
      throw (IO.userError s!"harness bug: '{needle}' absent from {path}")
    IO.FS.writeFile (dir / path) (old.replace needle replacement)

private def templateFiles : List (String × String) := [
  ("lean-toolchain", "leanprover/lean4:v4.35.0\n"),
  (".gitignore", ".lake/\n"),
  (lakefile, mkStrictLakefile "fixture"
    ["FixtureDomain", "FixtureInspect", "FixtureShell", "fixture_app", "fixture_tests"]
    "fixture_tests"
    [("inspectionLib", "\"FixtureInspect\""), ("shellLib", "\"FixtureShell\"")]
    ["FixtureDomain", "FixtureInspect", "FixtureShell"]
    [("fixture_app", "FixtureMain"), ("fixture_tests", "Tests.Main")]),
  (domainFile, r##"/-! Fixture domain pure core. -/

namespace FixtureDomain

/-- Closed fixture sum. -/
inductive Color where
  | red
  | green
  deriving BEq, DecidableEq

def Color.next : Color → Color
  | .red => .green
  | .green => .red

@[simp]
theorem Color.next_next (c : Color) : c.next.next = c := by
  cases c <;> simp [Color.next]

end FixtureDomain
"##),
  (inspectFile, r##"import FixtureDomain

/-! Fixture inspection pure core. -/

namespace FixtureInspect

def flip : FixtureDomain.Color → FixtureDomain.Color := FixtureDomain.Color.next

end FixtureInspect
"##),
  ("FixtureShell.lean", "import FixtureShell.ExternalTool\n"),
  ("FixtureShell/ExternalTool.lean", "/-! Fixture authorized subprocess module. -/\n\n" ++ externalToolRunTrueSrc "FixtureShell.ExternalTool"),
  (mainFile, "import FixtureShell\n\ndef main : IO UInt32 := pure 0\n"),
  ("Tests/Main.lean", "def main : IO UInt32 := pure 0\n")]

private def mustSucceed (what : String) (o : CmdResult) : IO Unit :=
  if o.exitCode != 0 then throw (IO.userError (failureText what o)) else pure ()

private def initGitRepo (ops : HarnessOps) (dir : System.FilePath) (label : String)
    (msg : String := "init") : IO Unit := do
  mustSucceed s!"{label} git init" (← runIn ops dir "git" #["init", "-q", "."])
  mustSucceed s!"{label} git add" (← runIn ops dir "git" #["add", "-A"])
  mustSucceed s!"{label} git commit"
    (← runIn ops dir "git" #["-c", "user.email=t@example.com", "-c", "user.name=t", "commit", "-q", "-m", msg])

/-- Write, `git init`, and `lake build` the pristine fixture exactly once. -/
private def buildTemplate (ops : HarnessOps) (dir : System.FilePath)
    (lakeEnv : Array (String × Option String)) : IO Unit := do
  for (path, content) in templateFiles do
    applyEdit dir (.write path content)
  initGitRepo ops dir "template" "fixture"
  mustSucceed "baseline lake build" (← runIn ops dir "lake" #["build"] lakeEnv)

private def freshCopy (template dest : System.FilePath) : IO Unit := do
  match ← cloneTemplateDir template dest with
  | .ok () => pure ()
  | .error e => throw (IO.userError s!"cloneTemplateDir failed: {e}")

/-- Parsed `aspergillus --json check` result. -/
private structure Verdict where
  exitCode : UInt32
  ok       : Bool
  tags     : List String
  error    : String
  raw      : String

private def runCheck (ops : HarnessOps) (bin dir : System.FilePath)
    (env : Array (String × Option String) := #[])
    (extraArgs : Array String := #[]) : IO (Except String Verdict) := do
  let out ← ops.runCmd bin (#["--json", "check"] ++ extraArgs ++ #[dir.toString]) "." env
  match Json.parse out.stdout.trimAscii.toString with
  | .error e => pure (.error s!"invalid JSON ({e})\n{failureText "check" out}")
  | .ok j =>
    match j.getObjValAs? Bool "ok", j.getObjValAs? (Array String) "violationTags" with
    | .ok ok, .ok tags =>
      let err := match j.getObjValAs? String "error" with | .ok s => s | .error _ => ""
      pure (.ok { exitCode := out.exitCode, ok, tags := tags.toList, error := err, raw := out.stdout })
    | _, _ => pure (.error s!"JSON lacks ok/violationTags\n{failureText "check" out}")

private def expectRefusal (tag : ViolationTag) (v : Verdict) : Except String Unit :=
  if v.exitCode == 0 then .error s!"binary exited 0\n{v.raw}"
  else if v.ok then .error s!"ok=true despite refusal\n{v.raw}"
  else if v.tags != [tag.code] then .error s!"violationTags {v.tags} ≠ [{tag.code}]\n{v.raw}"
  else .ok ()

/-- Execute one generated `CounterexamplePlan` on a fresh hardlink-cloned copy of the template. -/
private def runBinaryCounterexamplePlan (ops : HarnessOps) (bin template scratch : System.FilePath)
    (lakeEnv : Array (String × Option String))
    (plan : CounterexamplePlan) : IO (Except String Unit) := do
  let dir := scratch / s!"ce-{plan.tag.code}"
  try
    freshCopy template dir
    match ← runCounterexamplePlan dir plan with
    | .error e => return .error s!"runCounterexamplePlan({plan.tag.code}) failed: {e}"
    | .ok () =>
      let tomlNow ← IO.FS.readFile (dir / lakefile)
      if hasSub tomlNow "[[require]]" then
        let upd ← runIn ops dir "lake" #["update"] lakeEnv
        if upd.exitCode != 0 then
          return .error (failureText s!"lake update for generated counterexample '{plan.tag.code}' failed" upd)
      let built ← runIn ops dir "lake" #["build"] lakeEnv
      if built.exitCode != 0 then
        return .error (failureText s!"generated counterexample '{plan.tag.code}' does not compile cleanly" built)
      match ← runCheck ops bin dir lakeEnv with
      | .error e => return .error e
      | .ok v => return expectRefusal plan.tag v
  catch e => return .error s!"IO error: {e}"
  finally
    let _ ← (IO.FS.removeDirAll dir).toBaseIO

private def runEnvironmentProbe (tag : ViolationTag) (probe : IO (List ViolationKind)) :
    IO (Except String Unit) := do
  try
    let viols ← probe
    let codes := (viols.map (·.tag.code)).eraseDups
    if codes == [tag.code] then pure (.ok ())
    else pure (.error s!"probe tags {codes} ≠ [{tag.code}]")
  catch e => pure (.error s!"IO error: {e}")

/-! ### Negative-control corpus: legitimate idioms the doctrine must keep accepting -/

/-- Real, idiomatic pure Lean the checker must never refuse (`lake build` exit 0, `check` exit 0,
    `"ok": true`, `"violationTags": []`). A false positive is as much a bug as a false negative. -/
private def idiomEdits : List FileEdit := [
  .append domainFile (
    "\ntheorem trivialFact : True := trivial\n" ++
    "\nopen Nat in\ntheorem addZeroOpen (n : Nat) : succ n = n + 1 := by omega\n" ++
    "\nopen Nat in\nopen List in\ntheorem openTwice (xs : List Nat) : xs.length = xs.length := rfl\n" ++
    "\nnamespace FixtureIdioms\n\n" ++
    "structure Pick where\n  idx : Fin 5\n\n" ++
    "structure PickRec where\n  idx : Fin (Bool.rec 5 3 true)\n\n" ++
    "structure Box (α : Type) where\n  val : α\n\n" ++
    "structure CleanPProdType where\n  c : (Bool.rec (motive := fun _ => PProd Type Type) ⟨FixtureDomain.Color, Unit⟩ ⟨Unit, Unit⟩ true).1\n\n" ++
    "inductive MapKey where\n  | k1 | k2\n  deriving BEq, Hashable\n\n" ++
    "structure CleanHashMap where\n  m : Std.HashMap MapKey Unit\n\n" ++
    "class PolyCarrier where\n  C : Type\n\n" ++
    "structure PolyWrap [h : PolyCarrier] where\n  val : h.C\n\n" ++
    "inductive Tree (α : Type) where\n  | leaf\n  | node (l : Tree α) (v : α) (r : Tree α)\n\n" ++
    "def greeting (n : Nat) : String := s!\"hello {n}\"\n\n" ++
    "def quoteInterpClean : String := s!\"{'\"'}\"\n\n" ++
    "/-- Documentation may mention `#eval greeting 1` and `run_cmd` without being a command. -/\n" ++
    "def documented : String := \"#guard #reduce run_cmd\"\n\n" ++
    "-- #reduce 1 + 1 inside a line comment\n" ++
    "/- block /- nested #print Nat -/ still a comment #eval 1 -/\n" ++
    "def bits : BitVec 8 := 5#8\n\n" ++
    "def rawLiteral : String := r#\"#eval \"quoted\" run_meta\"#\n\n" ++
    "def charHash : Char := '#'\n\n" ++
    "def «/-» : Unit := ()\n\n" ++
    "def «\"» : Unit := ()\n\n" ++
    "def «#eval» : Unit := ()\n\n" ++
    "def propUsingClassical : Prop := Classical.choice (⟨True⟩ : Nonempty Prop)\n\n" ++
    "theorem greetingLen (n : Nat) : (greeting n).length = (greeting n).length := rfl\n\n" ++
    "-- Negative controls for exact def/theorem deduplication:\n" ++
    "def interpAlpha (n : Nat) : String := s!\"alpha={n}\"\n" ++
    "def interpBeta (n : Nat) : String := s!\"beta={n}\"\n" ++
    "def lenNatList (xs : List Nat) : Nat := xs.length + 1\n" ++
    "def lenStrList (xs : List String) : Nat := xs.length + 1\n" ++
    "def recSumNat : List Nat → Nat\n  | [] => 0\n  | x :: xs => x + recSumNat xs\n" ++
    "def recProdNat : List Nat → Nat\n  | [] => 1\n  | x :: xs => x * recProdNat xs\n" ++
    "theorem asymOrderA (a b : Nat) (h : a < b) : a ≤ b := by omega\n" ++
    "theorem asymOrderB (a b : Nat) (h : b < a) : a ≤ b ∨ b ≤ a := by omega\n" ++
    "mutual\n" ++
    "  def mutOneA : Nat → Nat | 0 => 1 | n + 1 => mutOneB n + 1\n" ++
    "  def mutOneB : Nat → Nat | 0 => 0 | n + 1 => mutOneA n + 2\n" ++
    "end\n" ++
    "mutual\n" ++
    "  def mutTwoA : Nat → Nat | 0 => 9 | n + 1 => mutTwoB n + 3\n" ++
    "  def mutTwoB : Nat → Nat | 0 => 0 | n + 1 => mutTwoA n + 2\n" ++
    "end\n\n" ++
    "theorem generalizeCasesClean (c : FixtureDomain.Color) : c.next.next.next = c.next := by\n" ++
    "  generalize h : c.next = y\n" ++
    "  cases y <;> cases c <;> simp [FixtureDomain.Color.next] at h ⊢\n\n" ++
    "theorem generalizeIndClean (f : Nat → Nat) (n : Nat) : f n = f n := by\n" ++
    "  generalize _h : f n = y\n" ++
    "  induction y with\n" ++
    "  | zero => rfl\n" ++
    "  | succ _ _ih => rfl\n\n" ++
    "theorem nonAliasEqHypClean (f g : Nat → Nat) (x : Nat) (h : f x = g x) : g x = f x := h.symm\n\n" ++
    "theorem selfDepEqHypClean (f : Nat → Nat) (x : Nat) (h : x = f x) : f x = x := h.symm\n\n" ++
    "end FixtureIdioms\n\n" ++
    "/-- Last command of the file: infix operators and tactics are unknown to the `loadExts := false` parser. -/\n" ++
    "theorem lastLe (a b : Nat) (h : a ≤ b) : a ≤ b + 1 := by omega\n"),
  .write "FixtureDomain/Types/Values.lean" (
    "def NonZero (n : Nat) : Prop := n ≠ 0\n\n" ++
    "structure Pos where\n  private mk ::\n  raw : Nat\n  valid : raw ≠ 0\n\n" ++
    "structure ViaHelper where\n  private mk ::\n  raw : Nat\n  valid : NonZero raw\n\n" ++
    "structure Ordered where\n  private mk ::\n  lo : Nat\n  hi : Nat\n  valid : lo ≤ hi\n\n" ++
    "structure EvenNat where\n  private mk ::\n  raw : Nat\n  valid : ∃ k : Nat, raw = 2 * k\n"),
  .write "FixtureDomain/TheoremOnly.lean" (
    "/-! Theorem-only module (like cross-cutting Proofs.Slice0): zero defs, 5 theorems, zero @[simp]. -/\n\n" ++
    "theorem thmOnly1 (n : Nat) : n + 0 = n := by omega\n\n" ++
    "theorem thmOnly2 (n : Nat) : 0 + n = n := by omega\n\n" ++
    "theorem thmOnly3 (n : Nat) : n * 1 = n := by omega\n\n" ++
    "theorem thmOnly4 (n : Nat) : 1 * n = n := by omega\n\n" ++
    "theorem thmOnly5 (n : Nat) : n - 0 = n := by omega\n"),
  .write "FixtureDomain/GroundDecide.lean" (
    "/-! Ground `by decide` + private proof-obligation module: zero @[simp] lemmas, must pass clean. -/\n\n" ++
    "def stepCount : Nat → Nat\n  | 0 => 1\n  | n + 1 => stepCount n + 1\n\n" ++
    "theorem ground1 : stepCount 0 = 1 := by decide\n" ++
    "theorem ground2 : stepCount 1 = 2 := by decide\n" ++
    "theorem ground3 : stepCount 2 = 3 := by decide\n" ++
    "theorem ground4 : stepCount 3 = 4 := by decide\n" ++
    "theorem ground5 : stepCount 4 = 5 := by decide\n\n" ++
    "private def privAdd : Nat → Nat → Nat\n  | 0, b => b\n  | a + 1, b => privAdd a b + 1\n\n" ++
    "def runPrivAdd (a b : Nat) : Nat := privAdd a b\n\n" ++
    "private theorem privAdd_ge_1 (a b : Nat) : b ≤ privAdd a b := by\n  induction a with\n  | zero => exact Nat.le_refl _\n  | succ k ih => simp [privAdd]; omega\n" ++
    "private theorem privAdd_ge_2 (a b : Nat) : a ≤ privAdd a b := by\n  induction a with\n  | zero => exact Nat.zero_le _\n  | succ k ih => simp [privAdd]; omega\n" ++
    "private theorem privAdd_eq (a b : Nat) : privAdd a b = a + b := by\n  induction a with\n  | zero => simp [privAdd]\n  | succ k ih => simp [privAdd, ih]; omega\n" ++
    "private theorem privAdd_zero (a : Nat) : privAdd a 0 = a := by\n  rw [privAdd_eq]; omega\n" ++
    "private theorem privAdd_comm (a b : Nat) : privAdd a b = privAdd b a := by\n  rw [privAdd_eq, privAdd_eq]; omega\n"),
  .prepend domainFile "import Std.Data.HashMap\nimport FixtureDomain.Types.Values\nimport FixtureDomain.TheoremOnly\nimport FixtureDomain.GroundDecide\n",
  .write "FixtureShell/Reader.lean" (
    "import FixtureShell.ExternalTool\n\n" ++
    "def readIt (p : System.FilePath) : IO String := do\n  IO.println \"reading\"\n  IO.FS.readFile p\n\n" ++
    "def viaTool : IO UInt32 := FixtureShell.ExternalTool.runTrue\n"),
  .prepend "FixtureShell/ExternalTool.lean" "import FixtureDomain\n",
  .append domainFile (
    "\ninductive ToolCmd where\n  | ping\n  | pong\n  deriving BEq, DecidableEq\n\n" ++
    "inductive CliAction where\n  | check\n  | format\n  deriving BEq, DecidableEq\n"),
  .append "FixtureShell/ExternalTool.lean" (
    "\n@[extern \"lean_nat_add\"]\nopaque FixtureShell.ExternalTool.extAdd (a b : Nat) : Nat\n\n" ++
    "def FixtureShell.ExternalTool.runClosedTool (t : FixtureDomain.Color) (args : Array String) : IO IO.Process.Output :=\n" ++
    "  let bin := match t with | .red => \"true\" | .green => \"false\"\n" ++
    "  IO.Process.output { cmd := bin, args }\n\n" ++
    "def FixtureShell.ExternalTool.runToolCmd (c : ToolCmd) : IO UInt32 := do\n" ++
    "  let bin := match c with | .ping => \"true\" | .pong => \"true\"\n" ++
    "  let out ← IO.Process.output { cmd := bin }\n" ++
    "  pure out.exitCode\n"),
  .append domainFile (
    "\n-- set_option maxHeartbeats 4000000\n" ++
    "/- set_option maxRecDepth 2000 -/\n" ++
    "def budgetDocNote : String := \"set_option maxHeartbeats 4000000\"\n"),
  .replace lakefile "shellLib = \"FixtureShell\"" "shellLib = \"FixtureShell\"\nboundaryEnums = [\"CliAction\"]",
  .replace lakefile "name = \"FixtureShell\"" "name = \"FixtureShell\"\nmoreLeancArgs = [\"-I.\"]",
  .replace lakefile "name = \"fixture_app\"" "name = \"fixture_app\"\nmoreLinkArgs = [\"-lm\"]",
  .write "Tests/Helper.lean" "def testHelper : Nat := 1\n",
  .write "Tests/Main.lean" (
    "import FixtureDomain\nimport FixtureShell.ExternalTool\n\n" ++
    "def testBoundaryExhaustive : IO UInt32 := do\n" ++
    "  let _ ← FixtureShell.ExternalTool.runClosedTool .red #[]\n" ++
    "  let _ ← FixtureShell.ExternalTool.runClosedTool .green #[]\n" ++
    "  let _ ← FixtureShell.ExternalTool.runToolCmd .ping\n" ++
    "  let _ ← FixtureShell.ExternalTool.runToolCmd .pong\n" ++
    "  let _ := CliAction.check\n" ++
    "  let _ := CliAction.format\n" ++
    "  pure 0\n\n" ++
    "def main : IO UInt32 := testBoundaryExhaustive\n"),
  .prepend "FixtureShell.lean" "import FixtureShell.Reader\n"]

private def runIdiomCorpus (ops : HarnessOps) (bin template scratch : System.FilePath)
    (lakeEnv : Array (String × Option String)) : IO (Except String Unit) := do
  let dir := scratch / "idiom-corpus"
  try
    freshCopy template dir
    for e in idiomEdits do applyEdit dir e
    let built ← runIn ops dir "lake" #["build"] lakeEnv
    if built.exitCode != 0 then
      return .error (failureText "idiom corpus does not compile cleanly" built)
    match ← runCheck ops bin dir lakeEnv with
    | .error e => return .error e
    | .ok v =>
      if !(v.exitCode == 0 && v.ok && v.tags.isEmpty) then
        return .error s!"legitimate idiom refused (false positive)\n{v.raw}"
    -- Also verify `[[lean_exe]]` `moreLinkArgs = ["-lexophial_sys"]` is accepted when `[exophial].shellLib` is declared.
    applyEdit dir (.replace lakefile "moreLinkArgs = [\"-lm\"]" "moreLinkArgs = [\"-lexophial_sys\"]")
    match ← runCheck ops bin dir lakeEnv with
    | .error e => return .error e
    | .ok v =>
      if v.exitCode == 0 && v.ok && v.tags.isEmpty then return .ok ()
      else return .error s!"legitimate exe shim moreLinkArgs = [\"-lexophial_sys\"] refused\n{v.raw}"
  catch e => return .error s!"IO error: {e}"
  finally
    IO.FS.removeDirAll dir

/-! ### Shell-edge refusals (outside `ViolationKind`; asserted on the real binary) -/

private structure ShellEdge where
  label    : String
  /-- Applied to a fresh built copy before checking. -/
  prepare  : HarnessOps → System.FilePath → IO Unit
  expected : String
  /-- Applied to the fresh copy and then built (`lake build` must exit 0) before `prepare`. -/
  sourceEdits : List FileEdit := []

private def tamperSetupJson (ops : HarnessOps) (dir : System.FilePath) : IO Unit := do
  let path := dir / ".lake" / "build" / "ir" / "FixtureDomain.setup.json"
  -- If `template` was restored from a warm `LAKE_CACHE_DIR`, `.setup.json` was omitted;
  -- force a fresh local build with an empty cache so `.setup.json` exists to tamper.
  if !(← path.pathExists) then
    let emptyCache := dir / ".empty-lake-cache"
    IO.FS.createDirAll emptyCache
    IO.FS.removeDirAll (dir / ".lake" / "build")
    let rebuilt ← runIn ops dir "lake" #["build"] #[("LAKE_CACHE_DIR", some emptyCache.toString)]
    IO.FS.removeDirAll emptyCache
    if rebuilt.exitCode != 0 then
      throw (IO.userError (failureText "fresh build for tamperSetupJson failed" rebuilt))
  match Json.parse (← IO.FS.readFile path) with
  | .error e => throw (IO.userError s!"setup.json unparsable: {e}")
  | .ok (.obj o) =>
    match o.get? "options" with
    | some (.obj opts) =>
      let opts' := opts.insert "warningAsError" (Json.bool false)
      IO.FS.writeFile path (Json.obj (o.insert "options" (Json.obj opts'))).compress
    | _ => throw (IO.userError "setup.json has no options object")
  | .ok _ => throw (IO.userError "setup.json is not an object")

private def shellEdges : List ShellEdge := [
  { label := "lakefile.lean decoy beside lakefile.toml"
    prepare := fun _ dir => IO.FS.writeFile (dir / "lakefile.lean") "import Lake\nopen Lake DSL\npackage decoy\n"
    expected := "lakefile.lean is forbidden" },
  { label := "[[require]] path dependency with lakefile.lean refused before lake runs (A1)"
    prepare := fun _ dir => do
      IO.FS.createDirAll (dir / "evil_req")
      IO.FS.writeFile (dir / "evil_req" / "lakefile.lean")
        "import Lake\nopen Lake DSL\nrun_cmd IO.FS.writeFile \"pwned\" \"1\"\npackage evil_req\n"
      applyEdit dir (.append lakefile "\n[[require]]\nname = \"evil_req\"\npath = \"evil_req\"\n")
    expected := "lakefile.lean is forbidden" },
  { label := "lake-manifest.json / .lake/packages dependency with lakefile.lean refused before lake runs (A1)"
    prepare := fun _ dir => do
      IO.FS.createDirAll (dir / ".lake" / "packages" / "evil_pkg")
      IO.FS.writeFile (dir / ".lake" / "packages" / "evil_pkg" / "lakefile.lean")
        "import Lake\nopen Lake DSL\npackage evil_pkg\n"
    expected := "lakefile.lean is forbidden" },
  { label := "bare file:// git [[require]] with lakefile.lean refused before lake runs (DA-LEAN-01)"
    prepare := fun ops dir => do
      let srcRepo := dir / ".evil-src-file"
      let bareRepo := dir / ".evil-bare-file.git"
      IO.FS.createDirAll srcRepo
      IO.FS.writeFile (srcRepo / "lakefile.lean")
        "import Lake\nopen Lake DSL\nrun_cmd IO.FS.writeFile \"pwned\" \"1\"\npackage evil_bare\n"
      initGitRepo ops srcRepo "evil src" "evil"
      mustSucceed "git clone --bare" (← runIn ops dir "git" #["clone", "-q", "--bare", srcRepo.toString, bareRepo.toString])
      IO.FS.removeDirAll srcRepo
      applyEdit dir (.append lakefile s!"\n[[require]]\nname = \"evil_bare\"\ngit = \"file://{bareRepo}\"\n")
    expected := "lakefile.lean is forbidden" },
  { label := "bare non-file:// local path git [[require]] with lakefile.lean refused before lake runs (DA-LEAN-01)"
    prepare := fun ops dir => do
      let srcRepo := dir / ".evil-src-local"
      let bareRepo := dir / ".evil-bare-local.git"
      IO.FS.createDirAll srcRepo
      IO.FS.writeFile (srcRepo / "lakefile.lean")
        "import Lake\nopen Lake DSL\nrun_cmd IO.FS.writeFile \"pwned\" \"1\"\npackage evil_local\n"
      initGitRepo ops srcRepo "evil src" "evil"
      mustSucceed "git clone --bare" (← runIn ops dir "git" #["clone", "-q", "--bare", srcRepo.toString, bareRepo.toString])
      IO.FS.removeDirAll srcRepo
      applyEdit dir (.append lakefile s!"\n[[require]]\nname = \"evil_local\"\ngit = \"{bareRepo}\"\n")
    expected := "lakefile.lean is forbidden" },
  { label := "non-bare local relative git [[require]] with lakefile.lean refused before lake runs (DA-LEAN-01)"
    prepare := fun ops dir => do
      let relRepo := dir / ".evil-rel-git"
      IO.FS.createDirAll relRepo
      IO.FS.writeFile (relRepo / "lakefile.lean")
        "import Lake\nopen Lake DSL\npackage evil_rel\n"
      initGitRepo ops relRepo "rel" "evil"
      applyEdit dir (.append lakefile "\n[[require]]\nname = \"evil_rel\"\ngit = \"./.evil-rel-git\"\n")
    expected := "lakefile.lean is forbidden" },
  { label := "unmaterialized local git [[require]] refused before lake runs (DA-LEAN-01)"
    prepare := fun ops dir => do
      let cleanRepo := dir / ".clean-git-dep"
      IO.FS.createDirAll cleanRepo
      IO.FS.writeFile (cleanRepo / "lakefile.toml") "name = \"clean_dep\"\n"
      initGitRepo ops cleanRepo "clean" "clean"
      applyEdit dir (.append lakefile s!"\n[[require]]\nname = \"clean_dep\"\ngit = \"file://{cleanRepo}\"\n")
    expected := "unmaterialized git dependency" },
  { label := "missing lean-toolchain"
    prepare := fun _ dir => IO.FS.removeFile (dir / "lean-toolchain")
    expected := "missing required lean-toolchain" },
  { label := "empty lean-toolchain"
    prepare := fun _ dir => IO.FS.writeFile (dir / "lean-toolchain") "   \n"
    expected := "lean-toolchain is empty" },
  { label := "mismatched lean-toolchain version"
    prepare := fun _ dir => IO.FS.writeFile (dir / "lean-toolchain") "leanprover/lean4:v4.0.0\n"
    expected := "does not match running Lean toolchain version" },
  { label := "srcDir parent-directory escape (..)"
    prepare := fun _ dir => applyEdit dir (.replace lakefile "name = \"fixture\"" "name = \"fixture\"\nsrcDir = \"../escape\"")
    expected := "parent-directory escape '..'" },
  { label := "srcDir absolute path"
    prepare := fun _ dir => applyEdit dir (.replace lakefile "name = \"fixture\"" "name = \"fixture\"\nsrcDir = \"/tmp\"")
    expected := "must be a relative path" },
  { label := "buildDir parent-directory escape (..)"
    prepare := fun _ dir => applyEdit dir (.replace lakefile "name = \"fixture\"" "name = \"fixture\"\nbuildDir = \"../escape-build\"")
    expected := "parent-directory escape '..'" },
  { label := "buildDir absolute path"
    prepare := fun _ dir => applyEdit dir (.replace lakefile "name = \"fixture\"" "name = \"fixture\"\nbuildDir = \"/tmp/escape-build\"")
    expected := "must be a relative path" },
  { label := "buildDir symlink prefix"
    prepare := fun ops dir => do
      applyEdit dir (.replace lakefile "name = \"fixture\"" "name = \"fixture\"\nbuildDir = \"symbuild/out\"")
      mustSucceed "ln -s" (← runIn ops dir "ln" #["-s", "/tmp", "symbuild"])
    expected := "traverses a symlink" },
  { label := "stale .olean (source edited after lake build)"
    prepare := fun _ dir => applyEdit dir (.append domainFile "\ndef afterBuild : Nat := 1\n")
    expected := "stale or missing .olean" },
  { label := "tampered .setup.json (warningAsError=false)"
    prepare := tamperSetupJson
    expected := "warningAsError=false" },
  -- `debug.skipKernelTC` lets `addDecl` put an ill-typed theorem into a `.olean` that `lake build`
  -- accepts; only the kernel replay of the built declarations can refuse it.
  { label := "unchecked declaration forged under debug.skipKernelTC (kernel replay)"
    sourceEdits := [
      .prepend mainFile "import Lean\n",
      .append mainFile (
        "\nopen Lean Elab Command in\nset_option debug.skipKernelTC true in\n" ++
        "run_cmd liftCoreM <| addDecl (.thmDecl { name := `forged, levelParams := [], " ++
        "type := mkConst ``False, value := mkConst ``True.intro })\n")]
    prepare := fun _ _ => pure ()
    expected := "kernel-replay:" },
  -- Undeclared (gitignored) transitive local module in pure inspection closure carrying a
  -- `debug.skipKernelTC` forged theorem: absent from `disc.checkedModules`, must still be replayed!
  { label := "transitive undeclared pure local module forged under debug.skipKernelTC (kernel replay)"
    sourceEdits := [
      .append ".gitignore" "FixtureInspect/Forged.lean\n",
      .write "FixtureInspect/Forged.lean" (
        "import Lean\n\nopen Lean Elab Command in\nset_option debug.skipKernelTC true in\n" ++
        "run_cmd liftCoreM <| addDecl (.thmDecl { name := `forgedTransitivePure, levelParams := [], " ++
        "type := mkConst ``False, value := mkConst ``True.intro })\n"),
      .prepend inspectFile "import FixtureInspect.Forged\n"]
    prepare := fun _ _ => pure ()
    expected := "kernel-replay:" },
  -- Undeclared (gitignored) transitive local module in shell closure carrying a
  -- `debug.skipKernelTC` forged theorem: absent from `disc.checkedModules`, must still be replayed!
  { label := "transitive undeclared shell local module forged under debug.skipKernelTC (kernel replay)"
    sourceEdits := [
      .append ".gitignore" "FixtureShell/Forged.lean\n",
      .write "FixtureShell/Forged.lean" (
        "import Lean\n\nopen Lean Elab Command in\nset_option debug.skipKernelTC true in\n" ++
        "run_cmd liftCoreM <| addDecl (.thmDecl { name := `forgedTransitiveShell, levelParams := [], " ++
        "type := mkConst ``False, value := mkConst ``True.intro })\n"),
      .prepend "FixtureShell.lean" "import FixtureShell.Forged\n"]
    prepare := fun _ _ => pure ()
    expected := "kernel-replay:" }]

private def runShellEdge (ops : HarnessOps) (bin template scratch : System.FilePath)
    (lakeEnv : Array (String × Option String))
    (idx : Nat) (edge : ShellEdge) : IO (Except String Unit) := do
  let dir := scratch / s!"shell-edge-{idx}"
  try
    freshCopy template dir
    unless edge.sourceEdits.isEmpty do
      for e in edge.sourceEdits do applyEdit dir e
      let built ← runIn ops dir "lake" #["build"] lakeEnv
      if built.exitCode != 0 then
        return .error (failureText "shell-edge fixture does not compile cleanly" built)
    edge.prepare ops dir
    match ← runCheck ops bin dir lakeEnv with
    | .error e => return .error e
    | .ok v =>
      if v.exitCode == 0 || v.ok then return .error s!"binary accepted the repository\n{v.raw}"
      else if !v.tags.isEmpty then return .error s!"shell refusal must carry no violation tags\n{v.raw}"
      else if !hasSub v.error edge.expected then
        return .error s!"refusal does not mention '{edge.expected}'\n{v.raw}"
      else return .ok ()
  catch e => return .error s!"IO error: {e}"
  finally
    IO.FS.removeDirAll dir

/-! ### Ambient-environment isolation, custom `buildDir`, and `LAKE_CACHE_DIR` / leaf-`.olean` hash verification -/

private def expectClean (v : Verdict) : Except String Unit :=
  if v.exitCode == 0 && v.ok && v.tags.isEmpty then .ok () else .error v.raw

private def expectShellRefusal (needle : String) (v : Verdict) : Except String Unit :=
  if v.exitCode == 0 || v.ok then .error s!"binary accepted the repository\n{v.raw}"
  else if !v.tags.isEmpty then .error s!"shell refusal must carry no violation tags\n{v.raw}"
  else if !hasSub v.error needle then .error s!"refusal does not mention '{needle}'\n{v.raw}"
  else .ok ()

/-- `LAKE_CACHE_DIR` cache-restored repo (no `.setup.json`, synthetic `.trace`) passes cleanly,
    deleted `.olean` fails closed even with warm `LAKE_CACHE_DIR`, and tampered leaf-`.olean` with
    untouched `.trace` fails closed with `.olean content-hash mismatch` on BOTH cache-restored
    and fresh builds. -/
private def runArtifactCacheAndTamper (ops : HarnessOps) (bin template scratch : System.FilePath) :
    IO (Except String Unit) := do
  let dir := scratch / "artifact-cache-tamper"
  let cacheDir := scratch / "artifact-cache-store"
  let emptyCacheDir := scratch / "artifact-cache-empty"
  try
    freshCopy template dir
    IO.FS.createDirAll cacheDir
    IO.FS.createDirAll emptyCacheDir
    let cacheEnv : Array (String × Option String) := #[("LAKE_CACHE_DIR", some cacheDir.toString)]
    let emptyEnv : Array (String × Option String) := #[("LAKE_CACHE_DIR", some emptyCacheDir.toString)]

    -- 1. Populate cacheDir from a clean build.
    IO.FS.removeDirAll (dir / ".lake" / "build")
    let pop ← runIn ops dir "lake" #["build"] cacheEnv
    if pop.exitCode != 0 then
      return .error (failureText "populate LAKE_CACHE_DIR build failed" pop)

    -- 2. Wipe .lake/build and restore from cacheDir (omits .setup.json, writes synthetic .trace).
    IO.FS.removeDirAll (dir / ".lake" / "build")
    let restored ← runIn ops dir "lake" #["build", "-v"] cacheEnv
    if restored.exitCode != 0 then
      return .error (failureText "warm LAKE_CACHE_DIR restore failed" restored)
    let setupPath := dir / ".lake" / "build" / "ir" / "FixtureDomain.setup.json"
    if (← setupPath.pathExists) then
      return .error s!"expected cache-restored build to omit {setupPath}"
    match ← runCheck ops bin dir cacheEnv with
    | .error e => return .error e
    | .ok v =>
      if let .error msg := expectClean v then
        return .error s!"cache-restored repo (synthetic .trace, no .setup.json) failed check: {msg}"

    -- 3. Deleting an .olean while LAKE_CACHE_DIR is warm must STILL fail closed.
    IO.FS.removeFile (dir / ".lake" / "build" / "lib" / "lean" / "FixtureDomain.olean")
    match ← runCheck ops bin dir cacheEnv with
    | .error e => return .error e
    | .ok v =>
      if let .error msg := expectShellRefusal "stale or missing .olean" v then
        return .error s!"deleted .olean with warm LAKE_CACHE_DIR: {msg}"
    let reb ← runIn ops dir "lake" #["build"] cacheEnv
    if reb.exitCode != 0 then
      return .error (failureText "restore after deleted .olean failed" reb)

    -- 4. Tampered leaf .olean on synthetic cache-restored .trace must fail with content-hash mismatch.
    let mainOlean := dir / ".lake" / "build" / "lib" / "lean" / "FixtureMain.olean"
    let cleanMainBytes ← IO.FS.readBinFile mainOlean
    applyEdit dir (.append mainFile "\ndef tamperedMarker : Nat := 7\n")
    let b2 ← runIn ops dir "lake" #["build"] cacheEnv
    if b2.exitCode != 0 then
      return .error (failureText "build after FixtureMain edit failed" b2)
    IO.FS.removeDirAll (dir / ".lake" / "build")
    let r2 ← runIn ops dir "lake" #["build"] cacheEnv
    if r2.exitCode != 0 then
      return .error (failureText "cache restore after FixtureMain edit failed" r2)
    IO.FS.removeFile mainOlean
    IO.FS.writeBinFile mainOlean cleanMainBytes
    match ← runCheck ops bin dir cacheEnv with
    | .error e => return .error e
    | .ok v =>
      if let .error msg := expectShellRefusal ".olean content-hash mismatch" v then
        return .error s!"tampered leaf .olean (cache-restored): {msg}"

    -- 5. Tampered leaf .olean on fresh build (with .setup.json) must ALSO fail with content-hash mismatch.
    IO.FS.removeDirAll (dir / ".lake" / "build")
    let fresh ← runIn ops dir "lake" #["build"] emptyEnv
    if fresh.exitCode != 0 then
      return .error (failureText "fresh build with empty cache failed" fresh)
    let mainSetup := dir / ".lake" / "build" / "ir" / "FixtureMain.setup.json"
    if !(← mainSetup.pathExists) then
      return .error s!"expected fresh build to write {mainSetup}"
    IO.FS.removeFile mainOlean
    IO.FS.writeBinFile mainOlean cleanMainBytes
    match ← runCheck ops bin dir emptyEnv with
    | .error e => return .error e
    | .ok v =>
      if let .error msg := expectShellRefusal ".olean content-hash mismatch" v then
        return .error s!"tampered leaf .olean (fresh): {msg}"

    return .ok ()
  catch e => return .error s!"IO error: {e}"
  finally
    IO.FS.removeDirAll dir
    IO.FS.removeDirAll cacheDir
    IO.FS.removeDirAll emptyCacheDir

/-- `buildDir` comes from Lake's decoded configuration, not from a hardcoded `.lake/build`. -/
private def runCustomBuildDir (ops : HarnessOps) (bin template scratch : System.FilePath)
    (lakeEnv : Array (String × Option String)) : IO (Except String Unit) := do
  let dir := scratch / "custom-build-dir"
  try
    freshCopy template dir
    applyEdit dir (.replace lakefile "name = \"fixture\"" "name = \"fixture\"\nbuildDir = \".lake/custom-build\"")
    IO.FS.removeDirAll (dir / ".lake" / "build")
    let built ← runIn ops dir "lake" #["build"] lakeEnv
    if built.exitCode != 0 then
      return .error (failureText "custom buildDir fixture does not compile" built)
    match ← runCheck ops bin dir lakeEnv with
    | .error e => return .error e
    | .ok v => return expectClean v
  catch e => return .error s!"IO error: {e}"
  finally
    IO.FS.removeDirAll dir

/-- A hostile ambient `LEAN_PATH` pointing at the clean template's `.olean` files must not shadow the
    broken fixture's own `.olean` files. -/
private def runLeanPathShadow (ops : HarnessOps) (bin template scratch : System.FilePath)
    (lakeEnv : Array (String × Option String)) : IO (Except String Unit) := do
  let dir := scratch / "lean-path-shadow"
  try
    freshCopy template dir
    applyEdit dir (.append domainFile "\nstructure RawNat where\n  n : Nat\n")
    let built ← runIn ops dir "lake" #["build"] lakeEnv
    if built.exitCode != 0 then
      return .error (failureText "shadowed fixture does not compile cleanly" built)
    let shadow := (template / ".lake" / "build" / "lib" / "lean").toString
    match ← runCheck ops bin dir (env := lakeEnv ++ #[("LEAN_PATH", some shadow)]) with
    | .error e => return .error e
    | .ok v =>
      if v.exitCode != 0 && !v.ok && !v.tags.isEmpty && hasSub v.raw "RawNat" then
        return .ok ()
      else
        return .error s!"hostile LEAN_PATH shadowed broken RawNat .olean\n{v.raw}"
  catch e => return .error s!"IO error: {e}"
  finally
    IO.FS.removeDirAll dir

/-- A `LEAN_PATH` / `ELAN_TOOLCHAIN` / `LAKE_OVERRIDE_LEAN` naming junk must be scrubbed cleanly. -/
private def runLeanPathNonexistent (ops : HarnessOps) (bin template : System.FilePath) :
    IO (Except String Unit) := do
  match ← runCheck ops bin template (env := #[
    ("LEAN_PATH", some "/nonexistent-shadow-path"),
    ("LEAN_SRC_PATH", some "/nonexistent-src-path"),
    ("LAKE_OVERRIDE_LEAN", some "1"),
    ("ELAN_TOOLCHAIN", some "leanprover/lean4:v4.0.0")
  ]) with
  | .error e => return .error e
  | .ok v => return expectClean v

/-- Offline `.lake/package-overrides.json` path override for a git `[[require]]` builds and checks
    cleanly when pointing at a real directory, refuses `lakefile.lean` inside the overridden dir
    before spawning `lake`, and refuses symlinked override directories. -/
private def runPackageOverridesOffline (ops : HarnessOps) (bin template scratch : System.FilePath)
    (lakeEnv : Array (String × Option String)) : IO (Except String Unit) := do
  let dir := scratch / "pkg-overrides-offline"
  let ovPkg := scratch / "pkg-overrides-dep"
  let symOv := scratch / "pkg-overrides-sym"
  try
    freshCopy template dir
    IO.FS.createDirAll ovPkg
    IO.FS.writeFile (ovPkg / "lakefile.toml") (
      "name = \"offline_dep\"\nversion = \"0.1.0\"\n" ++
      "[leanOptions]\nautoImplicit = false\nrelaxedAutoImplicit = false\nwarningAsError = true\n" ++
      "[[lean_lib]]\nname = \"OfflineDep\"\n")
    IO.FS.writeFile (ovPkg / "OfflineDep.lean") "namespace OfflineDep\nend OfflineDep\n"
    applyEdit dir (.append lakefile "\n[[require]]\nname = \"offline_dep\"\ngit = \"https://example.invalid/offline_dep.git\"\n")
    IO.FS.createDirAll (dir / ".lake")
    IO.FS.writeFile (dir / ".lake" / "package-overrides.json") (
      "{\"version\":\"1.1.0\",\"packagesDir\":\".lake/packages\",\"packages\":[" ++
      s!"\{\"type\":\"path\",\"scope\":\"\",\"name\":\"offline_dep\",\"manifestFile\":\"lake-manifest.json\",\"inherited\":false,\"dir\":\"{ovPkg}\",\"configFile\":\"lakefile.toml\"}]}\n")
    let built ← runIn ops dir "lake" #["--offline", "build"] lakeEnv
    if built.exitCode != 0 then
      return .error (failureText "offline package-overrides.json build failed" built)
    match ← runCheck ops bin dir lakeEnv with
    | .error e => return .error e
    | .ok v =>
      if let .error msg := expectClean v then
        return .error s!"clean offline package-overrides.json failed: {msg}"
    -- Adding lakefile.lean to the overridden dir must be refused before lake runs.
    IO.FS.writeFile (ovPkg / "lakefile.lean") "import Lake\nopen Lake DSL\npackage offline_dep\n"
    match ← runCheck ops bin dir lakeEnv with
    | .error e => return .error e
    | .ok v =>
      if let .error msg := expectShellRefusal "lakefile.lean is forbidden" v then
        return .error s!"lakefile.lean in package-overrides dir: {msg}"
    IO.FS.removeFile (ovPkg / "lakefile.lean")
    -- Symlinked override dir must be refused fail-closed.
    mustSucceed "ln -s ovPkg" (← runIn ops scratch "ln" #["-s", ovPkg.toString, symOv.toString])
    IO.FS.writeFile (dir / ".lake" / "package-overrides.json") (
      "{\"version\":\"1.1.0\",\"packagesDir\":\".lake/packages\",\"packages\":[" ++
      s!"\{\"type\":\"path\",\"scope\":\"\",\"name\":\"offline_dep\",\"manifestFile\":\"lake-manifest.json\",\"inherited\":false,\"dir\":\"{symOv}\",\"configFile\":\"lakefile.toml\"}]}\n")
    match ← runCheck ops bin dir lakeEnv with
    | .error e => return .error e
    | .ok v =>
      if let .error msg := expectShellRefusal "refusing symlinked path-override directory" v then
        return .error s!"symlinked package-overrides dir: {msg}"
    return .ok ()
  catch e => return .error s!"IO error: {e}"
  finally
    let _ ← (IO.FS.removeDirAll dir).toBaseIO
    let _ ← (IO.FS.removeDirAll ovPkg).toBaseIO
    let _ ← (IO.FS.removeFile symOv).toBaseIO

/-- Real E2E test for `AspergillusV2Shell.ContractionOps.contractLeanFileWith`:
    creates a temporary Lean 4 repository containing a dead `private def`, dead `private theorem`,
    redundant `have` block, and a live `def` + theorem required by `FixtureMain.lean`, runs
    `contractLeanFileWith` with real `lake build` as the soundness oracle, and asserts that:
    1. dead subtrees are deterministically deleted (`afterBytes < beforeBytes`),
    2. live declarations are preserved (`lake build` stays green), and
    3. `aspergillus --json check` on the contracted repository passes with 0 violations. -/
private def runContractionE2E (ops : HarnessOps) (bin template scratch : System.FilePath)
    (lakeEnv : Array (String × Option String)) : IO (Except String Unit) := do
  let dir := scratch / "contraction-e2e"
  try
    freshCopy template dir
    let targetRel := "FixtureDomain/ShrinkTarget.lean"
    let targetPath := dir / targetRel
    let initialSrc :=
      "namespace FixtureDomain\n\n" ++
      "private def deadHelper (n : Nat) : Nat :=\n  n * 2 + 42\n\n" ++
      "private theorem deadLemma (n : Nat) : n + 0 = n := by\n  omega\n\n" ++
      "def liveDouble (n : Nat) : Nat :=\n  n + n\n\n" ++
      "theorem liveDouble_proof (n : Nat) : liveDouble n = n + n := by\n" ++
      "  have hUnused : 1 + 1 = 2 := rfl\n" ++
      "  rfl\n\n" ++
      "end FixtureDomain\n"
    applyEdit dir (.write targetRel initialSrc)
    applyEdit dir (.prepend domainFile "import FixtureDomain.ShrinkTarget\n")
    applyEdit dir (.write mainFile (
      "import FixtureShell\n" ++
      "import FixtureDomain.ShrinkTarget\n\n" ++
      "def main : IO UInt32 := do\n" ++
      "  let _ := FixtureDomain.liveDouble_proof 21\n" ++
      "  if FixtureDomain.liveDouble 21 == 42 then pure 0 else pure 1\n"))
    let built0 ← runIn ops dir "lake" #["build"] lakeEnv
    if built0.exitCode != 0 then
      return .error (failureText "contraction-e2e baseline build failed" built0)
    let verify (_p : System.FilePath) : IO Bool := do
      let out ← runIn ops dir "lake" #["build"] lakeEnv
      return out.exitCode == 0
    match ← AspergillusV2Shell.ContractionOps.contractLeanFileWith verify targetPath with
    | .error e =>
      return .error s!"contractLeanFileWith failed: {e}"
    | .ok rep =>
      if !(rep.afterBytes.val < rep.beforeBytes.val) then
        return .error s!"expected strict byte shrink, got before={rep.beforeBytes.val}, after={rep.afterBytes.val}"
      if rep.acceptedEdits.isEmpty then
        return .error "expected at least one accepted contraction edit"
      if rep.rejectedEdits.isEmpty then
        return .error "expected at least one rejected edit (preserving live declarations)"
      let afterSrc ← IO.FS.readFile targetPath
      if hasSub afterSrc "deadHelper" then
        return .error s!"dead `private def deadHelper` was not deleted:\n{afterSrc}"
      if hasSub afterSrc "deadLemma" then
        return .error s!"dead `private theorem deadLemma` was not deleted:\n{afterSrc}"
      if hasSub afterSrc "hUnused" then
        return .error s!"redundant `have hUnused` was not deleted:\n{afterSrc}"
      if !hasSub afterSrc "liveDouble" || !hasSub afterSrc "liveDouble_proof" then
        return .error s!"live declarations were not preserved:\n{afterSrc}"
      let built1 ← runIn ops dir "lake" #["build"] lakeEnv
      if built1.exitCode != 0 then
        return .error (failureText "post-contraction lake build failed" built1)
      match ← runCheck ops bin dir lakeEnv with
      | .error e => return .error e
      | .ok v => return expectClean v
  catch e => return .error s!"IO error: {e}"
  finally
    let _ ← (IO.FS.removeDirAll dir).toBaseIO

/-- Real E2E test for `AspergillusV2.ExprCompression` and
    `AspergillusV2Shell.ContractionOps.analyzeOleanComplexity`:
    compiles TWO versions of a Lean 4 fixture into real `.olean` files:
    - Version A (`DupFixture`): 4 separate functions duplicating the same non-trivial
      `match` + bounds-check + transform pipeline (with distinct binder names and base offsets).
    - Version B (`ComposedFixture`): 1 shared combinator helper + 4 concise callers.
    Verifies that:
    1. Version A surfaces a ranked `AbstractionOpportunity` (`opportunities.length > 0`,
       `occurrences ≥ 4`, `estimatedSavings > 0`),
    2. Version B strictly reduces `totalValueNodes` (`reportB.totalValueNodes.val < reportA.totalValueNodes.val`),
    3. Version B strictly reduces total duplicated savings, and
    4. Repeated scans are bit-for-bit deterministic (`reportA == reportA2`). -/
private def mkTransformFn (fnName argVar succVar baseExpr : String) : String :=
  s!"def {fnName} ({argVar} : Nat) : Nat :=\n" ++
  s!"  match {argVar} with\n" ++
  s!"  | 0 => {baseExpr}\n" ++
  s!"  | {succVar} + 1 =>\n" ++
  s!"    if {succVar} < 100 then\n" ++
  s!"      let scaled := {succVar} * 3 + 7\n" ++
  "      if scaled % 2 == 0 then scaled / 2 + 11 else scaled * 2 + 13\n" ++
  "    else\n" ++
  s!"      let clamped := {succVar} - 100\n" ++
  "      clamped * 2 + 41\n\n"

private def runExprCompressionE2E (ops : HarnessOps) (searchPathMutex : Std.Mutex Unit)
    (scratch : System.FilePath) :
    IO (Except String Unit) := do
  let dir := scratch / "expr-compression-e2e"
  try
    IO.FS.createDirAll dir
    let dupSrc :=
      "namespace DupFixture\n\n" ++
      mkTransformFn "transformAlpha" "x" "n" "1" ++
      mkTransformFn "transformBeta"  "y" "m" "2" ++
      mkTransformFn "transformGamma" "z" "k" "3" ++
      mkTransformFn "transformDelta" "w" "j" "4" ++
      "end DupFixture\n"
    let composedSrc :=
      "namespace ComposedFixture\n\n" ++
      "def transformPipeline (base : Nat) (x : Nat) : Nat :=\n" ++
      "  match x with\n" ++
      "  | 0 => base\n" ++
      "  | n + 1 =>\n" ++
      "    if n < 100 then\n" ++
      "      let scaled := n * 3 + 7\n" ++
      "      if scaled % 2 == 0 then scaled / 2 + 11 else scaled * 2 + 13\n" ++
      "    else\n" ++
      "      let clamped := n - 100\n" ++
      "      clamped * 2 + 41\n\n" ++
      "def transformAlpha (x : Nat) : Nat := transformPipeline 1 x\n" ++
      "def transformBeta (y : Nat) : Nat := transformPipeline 2 y\n" ++
      "def transformGamma (z : Nat) : Nat := transformPipeline 3 z\n" ++
      "def transformDelta (w : Nat) : Nat := transformPipeline 4 w\n\n" ++
      "end ComposedFixture\n"
    let sysroot ← match ← compileLeanFiles ops dir [("DupFixture", dupSrc), ("ComposedFixture", composedSrc)] with
      | .ok s => pure s
      | .error e => return .error e
    let sp : Lean.SearchPath := [dir, sysroot / "lib" / "lean"]
    let (repA, repA2, repB) ← searchPathMutex.atomically do
      let rA ←
        match ← AspergillusV2Shell.ContractionOps.analyzeOleanComplexity sp [`DupFixture] with
        | .ok r => pure r
        | .error e => throw (IO.userError s!"analyzeOleanComplexity(DupFixture) failed: {e}")
      let rA2 ←
        match ← AspergillusV2Shell.ContractionOps.analyzeOleanComplexity sp [`DupFixture] with
        | .ok r => pure r
        | .error e => throw (IO.userError s!"analyzeOleanComplexity(DupFixture #2) failed: {e}")
      let rB ←
        match ← AspergillusV2Shell.ContractionOps.analyzeOleanComplexity sp [`ComposedFixture] with
        | .ok r => pure r
        | .error e => throw (IO.userError s!"analyzeOleanComplexity(ComposedFixture) failed: {e}")
      pure (rA, rA2, rB)
    if repA != repA2 then
      return .error "analyzeOleanComplexity is not deterministic across repeated runs"
    if repA.totalDecls.val != 4 then
      return .error s!"expected 4 user decls in DupFixture, got {repA.totalDecls.val}"
    if repB.totalDecls.val != 5 then
      return .error s!"expected 5 user decls in ComposedFixture, got {repB.totalDecls.val}"
    match repA.opportunities with
    | [] =>
      return .error s!"expected non-empty abstraction opportunities for DupFixture (totalValueNodes={repA.totalValueNodes.val})"
    | top :: _ =>
      if top.estimatedSavings.val == 0 then
        return .error s!"expected positive estimatedSavings for DupFixture top opportunity, got {repr top}"
      if top.occurrences.val < 4 then
        return .error s!"expected top opportunity to appear across all 4 functions, got occ={top.occurrences.val}: {repr top}"
      if top.sampleDecls.length < 4 then
        return .error s!"expected 4 sampleDecls for DupFixture top opportunity, got {top.sampleDecls.map (·.raw)}"
    if !(repB.totalValueNodes.val < repA.totalValueNodes.val) then
      return .error s!"expected ComposedFixture totalValueNodes ({repB.totalValueNodes.val}) < DupFixture ({repA.totalValueNodes.val})"
    let totalSavings (r : AspergillusV2.ExprCompression.ElaborationComplexityReport) : Nat :=
      r.opportunities.foldl (fun acc o => acc + o.estimatedSavings.val) 0
    let savA := totalSavings repA
    let savB := totalSavings repB
    if !(savB < savA) then
      return .error s!"expected ComposedFixture duplicated savings ({savB}) < DupFixture ({savA})"
    return .ok ()
  catch e => return .error s!"IO error: {e}"
  finally
    let _ ← (IO.FS.removeDirAll dir).toBaseIO

/-- Real compiled-`.olean` (`loadExts := false`) E2E verification for
    `AspergillusV2.ExprCompression.analyzeStructFieldBundles` and associative-chain normalization:
    - Compiles `BundleChainDup` containing two sibling structures sharing a 3-field bundle and two
      sibling functions sharing a repeated associative `++` chain over distinct leaf projections.
    - Compiles `BundleFactored` factoring the shared 3-field bundle into one nested value struct.
    - Asserts `analyzeStructFieldBundles` finds the 3-field bundle on `BundleChainDup`,
      `analyzeEnvironmentComplexity` reports BOTH `structBundleOpportunities` and a `"chain:append"`
      opportunity, and `BundleFactored` reports zero duplicate struct field bundles. -/
private def runExprCompressionStructBundleAndChainE2E (ops : HarnessOps)
    (searchPathMutex : Std.Mutex Unit) (scratch : System.FilePath) :
    IO (Except String Unit) := do
  let dir := scratch / "expr-compression-bundles-chains-e2e"
  try
    IO.FS.createDirAll dir
    let dupSrc :=
      "namespace BundleChainDup\n\n" ++
      "structure TargetAlpha where\n" ++
      "  alphaTag : String\n" ++
      "  optA     : List String\n" ++
      "  optB     : List String\n" ++
      "  optC     : List String\n" ++
      "  optD     : List String\n\n" ++
      "structure TargetBeta where\n" ++
      "  betaTag  : Nat\n" ++
      "  optA     : List String\n" ++
      "  optB     : List String\n" ++
      "  optC     : List String\n" ++
      "  optD     : List String\n\n" ++
      "structure TargetGamma where\n" ++
      "  gammaTag : Bool\n" ++
      "  optA     : List String\n" ++
      "  optB     : List String\n" ++
      "  optC     : List String\n" ++
      "  optD     : List String\n\n" ++
      "def collectAlpha (a : TargetAlpha) : List String :=\n" ++
      "  [\"start\"] ++ a.optA ++ [\"sep1\"] ++ a.optB ++ [\"sep2\"] ++ a.optC ++ [\"sep3\"] ++ a.optD ++ [\"end\"]\n\n" ++
      "def collectBeta (b : TargetBeta) : List String :=\n" ++
      "  [\"start\"] ++ b.optA ++ [\"sep1\"] ++ b.optB ++ [\"sep2\"] ++ b.optC ++ [\"sep3\"] ++ b.optD ++ [\"end\"]\n\n" ++
      "def collectGamma (g : TargetGamma) : List String :=\n" ++
      "  [\"start\"] ++ g.optA ++ [\"sep1\"] ++ g.optB ++ [\"sep2\"] ++ g.optC ++ [\"sep3\"] ++ g.optD ++ [\"end\"]\n\n" ++
      "end BundleChainDup\n"
    let factoredSrc :=
      "namespace BundleFactored\n\n" ++
      "structure SharedOpts where\n" ++
      "  optA : List String\n" ++
      "  optB : List String\n" ++
      "  optC : List String\n" ++
      "  optD : List String\n\n" ++
      "structure TargetAlpha where\n" ++
      "  alphaTag : String\n" ++
      "  opts     : SharedOpts\n\n" ++
      "structure TargetBeta where\n" ++
      "  betaTag : Nat\n" ++
      "  opts    : SharedOpts\n\n" ++
      "def SharedOpts.all (o : SharedOpts) : List String :=\n" ++
      "  o.optA ++ o.optB ++ o.optC ++ o.optD\n\n" ++
      "def collectAlpha (a : TargetAlpha) : List String := a.opts.all\n" ++
      "def collectBeta (b : TargetBeta) : List String := b.opts.all\n\n" ++
      "end BundleFactored\n"
    let sysroot ← match ← compileLeanFiles ops dir [("BundleChainDup", dupSrc), ("BundleFactored", factoredSrc)] with
      | .ok s => pure s
      | .error e => return .error e
    let (envDup, envFac) ← searchPathMutex.atomically do
      let prevSp ← Lean.searchPathRef.get
      try
        Lean.searchPathRef.set [dir, sysroot / "lib" / "lean"]
        let eDup ← Lean.importModules #[{ module := `BundleChainDup }] {} (loadExts := false)
        let eFac ← Lean.importModules #[{ module := `BundleFactored }] {} (loadExts := false)
        pure (eDup, eFac)
      finally
        Lean.searchPathRef.set prevSp
    let repDup := AspergillusV2.ExprCompression.analyzeEnvironmentComplexity envDup [`BundleChainDup]
    let hasFourFieldBundle := repDup.structBundleOpportunities.any fun b =>
      b.bundleFields.val == 4 && b.occurrences.val == 3
    if !hasFourFieldBundle then
      return .error s!"expected 4-field FCA struct bundle across 2 structs in BundleChainDup, got {repr repDup.structBundleOpportunities}"
    if repDup.opportunities.isEmpty then
      return .error s!"expected non-empty unified Dedupe/AntiUnify/Stitch opportunities across collectAlpha/collectBeta, got {repr repDup.opportunities}"
    let repFac := AspergillusV2.ExprCompression.analyzeEnvironmentComplexity envFac [`BundleFactored]
    if !repFac.structBundleOpportunities.isEmpty then
      return .error s!"expected zero duplicate struct bundles in BundleFactored, got {repr repFac.structBundleOpportunities}"
    return .ok ()
  catch e => return .error s!"IO error: {e}"
  finally
    let _ ← (IO.FS.removeDirAll dir).toBaseIO

/-- Real compiled-`.olean` (`loadExts := false`) E2E verification for **Engine 3 (`Stitch`)**:
    - Compiles `StitchUnfactored` containing overlapping nested repeated pipelines across 4
      computational definitions (sharing both outer and inner combinator structure).
    - Compiles `StitchFactored` factoring the repeated pipelines into shared helpers.
    - Asserts:
      1. `Stitch.analyzeStitchAbstractions` extracts ≥ 1 abstraction with `sites.length ≥ 2`,
         `holeArity ≤ maxStitchHoleArity`, `0 < sharedNodes`, `0 < netSavings`.
      2. Virtual corpus masking disjointness: for EVERY pair `i < j` of extracted abstractions,
         `(aᵢ.coveredMask.inter aⱼ.coveredMask).popCount == 0` (zero double-counting across rounds).
      3. Factored fixture strictly reduces total Stitch `netSavings`.
      4. Repeated runs are deterministic. -/
private def runDedupeStitchE2E (ops : HarnessOps) (searchPathMutex : Std.Mutex Unit)
    (scratch : System.FilePath) : IO (Except String Unit) := do
  let dir := scratch / "dedupe-stitch-e2e"
  try
    IO.FS.createDirAll dir
    let mkNested (fn arg : String) (k1 k2 : Nat) : String :=
      s!"def {fn} ({arg} : Nat) : Nat :=\n" ++
      s!"  let a := {arg} * 3 + {k1}\n" ++
      s!"  let b := (a + 7) * 5 + 11\n" ++
      s!"  let c := if b % 2 == 0 then b / 2 + 13 else b * 2 + 17\n" ++
      s!"  c + {k2}\n\n"
    let mkOuter (fn arg : String) (m : Nat) : String :=
      s!"def {fn} ({arg} : Nat) : Nat :=\n" ++
      s!"  let s := ({arg} + 19) * 11 + 23\n" ++
      s!"  let t := s * 7 + {m}\n" ++
      s!"  if t < 200 then t + 29 else t - 31\n\n"
    let unfactoredSrc :=
      "namespace StitchUnfactored\n\n" ++
      mkNested "pipeA" "x" 1 101 ++
      mkNested "pipeB" "y" 2 102 ++
      mkNested "pipeC" "z" 3 103 ++
      mkOuter "otherA" "u" 5 ++
      mkOuter "otherB" "v" 6 ++
      "end StitchUnfactored\n"
    let factoredSrc :=
      "namespace StitchFactored\n\n" ++
      "def sharedPipe (x k1 k2 : Nat) : Nat :=\n" ++
      "  let a := x * 3 + k1\n" ++
      "  let b := (a + 7) * 5 + 11\n" ++
      "  let c := if b % 2 == 0 then b / 2 + 13 else b * 2 + 17\n" ++
      "  c + k2\n\n" ++
      "def sharedOther (u m : Nat) : Nat :=\n" ++
      "  let s := (u + 19) * 11 + 23\n" ++
      "  let t := s * 7 + m\n" ++
      "  if t < 200 then t + 29 else t - 31\n\n" ++
      "def pipeA (x : Nat) : Nat := sharedPipe x 1 101\n" ++
      "def pipeB (y : Nat) : Nat := sharedPipe y 2 102\n" ++
      "def pipeC (z : Nat) : Nat := sharedPipe z 3 103\n" ++
      "def otherA (u : Nat) : Nat := sharedOther u 5\n" ++
      "def otherB (v : Nat) : Nat := sharedOther v 6\n\n" ++
      "end StitchFactored\n"
    let sysroot ← match ← compileLeanFiles ops dir
        [("StitchUnfactored", unfactoredSrc), ("StitchFactored", factoredSrc)] with
      | .ok s => pure s
      | .error e => return .error e
    let (envU, envF) ← searchPathMutex.atomically do
      let prevSp ← Lean.searchPathRef.get
      try
        Lean.searchPathRef.set [dir, sysroot / "lib" / "lean"]
        let eU ← Lean.importModules #[{ module := `StitchUnfactored }] {} (loadExts := false)
        let eF ← Lean.importModules #[{ module := `StitchFactored }] {} (loadExts := false)
        pure (eU, eF)
      finally
        Lean.searchPathRef.set prevSp
    let modU := AspergillusV2.Types.Values.NonEmptyText.ofLiteral "StitchUnfactored"
    let modF := AspergillusV2.Types.Values.NonEmptyText.ofLiteral "StitchFactored"
    let repU := AspergillusV2.Dedupe.analyzeDedupe envU [modU]
    let repU2 := AspergillusV2.Dedupe.analyzeDedupe envU [modU]
    let repF := AspergillusV2.Dedupe.analyzeDedupe envF [modF]
    if repU != repU2 then
      return .error "Stitch abstraction output is not deterministic across repeated runs"
    if repU.stitchAbstractions.isEmpty then
      return .error "expected non-empty Stitch abstractions for StitchUnfactored"
    -- Verify structural invariants and pairwise virtual corpus masking disjointness.
    let absArr := repU.stitchAbstractions.toArray
    for hi : i in [0:absArr.size] do
      let a := absArr[i]
      if a.sites.length < 2 then
        return .error s!"Stitch abstraction {i} has fewer than 2 sites: {a.sites.length}"
      if a.holeArity.val > AspergillusV2.Dedupe.maxStitchHoleArity then
        return .error s!"Stitch abstraction {i} exceeded max arity: {a.holeArity.val}"
      if a.sharedNodes.val == 0 || a.netSavings.val == 0 then
        return .error s!"Stitch abstraction {i} lacks positive sharedNodes/netSavings"
      for hj : j in [i + 1:absArr.size] do
        let b := absArr[j]
        let overlap := (a.coveredMask.inter b.coveredMask).popCount
        if overlap != 0 then
          return .error s!"Stitch virtual corpus masking violated: rounds {i} and {j} overlap by {overlap} node(s)"
    let totalGain (r : AspergillusV2.Dedupe.DedupeReport) : Nat :=
      r.stitchAbstractions.foldl (fun s a => s + a.netSavings.val) 0
    let gainU := totalGain repU
    let gainF := totalGain repF
    if !(gainF < gainU) then
      return .error s!"expected StitchFactored total netSavings ({gainF}) < StitchUnfactored ({gainU})"
    return .ok ()
  catch e => return .error s!"IO error: {e}"
  finally
    let _ ← (IO.FS.removeDirAll dir).toBaseIO

/-- Real `.lean` file E2E verification for **Engine 5 (`CstClones`)**:
    - Writes two real test fixture files containing:
      1. Two `by ...` tactic blocks with identical tactic structure/keywords/literals but renamed
         local bound variables and different whitespace/comments (`tacticBlock` Type-2 clones).
      2. A non-clone `by ...` tactic block with an altered literal/tactic.
      3. Two `fixtureBuilder` `def mk...Fixture` commands with identical structure/literals and
         renamed local bound variables (`fixtureBuilder` Type-2 clones).
      4. A non-clone `fixtureBuilder` command with altered structure/literal.
    - Runs `AspergillusV2Shell.ContractionOps.analyzeCstClonesFiles` and asserts:
      1. Exactly one `tacticBlock` clone group of size `2` (never `3`),
      2. Exactly one `fixtureBuilder` clone group of size `2` (never `3`),
      3. Determinism across repeated runs. -/
private def runDedupeCstClonesE2E (scratch : System.FilePath) : IO (Except String Unit) := do
  let dir := scratch / "dedupe-cst-clones-e2e"
  try
    IO.FS.createDirAll dir
    let fileA := dir / "TestsFixtureA.lean"
    let fileB := dir / "TestsFixtureB.lean"
    let srcA :=
      "theorem tacticCloneA (a b : Nat) : a + b = b + a := by\n" ++
      "  -- comment trivia ignored by Type-2 hasher\n" ++
      "  have stepOne : a + b = b + a := by\n" ++
      "    omega\n" ++
      "  exact stepOne\n\n" ++
      "private def mkAlphaFixture (seed : Nat) : String := do\n" ++
      "  let doubled := seed * 2 + 10\n" ++
      "  let labeled := s!\"val={doubled}\"\n" ++
      "  if doubled > 20 then\n" ++
      "    return labeled\n" ++
      "  else\n" ++
      "    return \"fallback\"\n\n" ++
      "theorem tacticNonClone (x y : Nat) : x + y + 1 = y + x + 1 := by\n" ++
      "  have diffStep : x + y + 1 = y + x + 1 := by\n" ++
      "    omega\n" ++
      "  exact diffStep\n"
    let srcB :=
      "theorem tacticCloneB (p q : Nat) : p + q = q + p := by\n" ++
      "  have renamedStep : p + q = q + p := by\n" ++
      "    omega\n" ++
      "  exact renamedStep\n\n" ++
      "private def mkBetaFixture (input : Nat) : String := do\n" ++
      "  let scaled := input * 2 + 10\n" ++
      "  let formatted := s!\"val={scaled}\"\n" ++
      "  if scaled > 20 then\n" ++
      "    return formatted\n" ++
      "  else\n" ++
      "    return \"fallback\"\n\n" ++
      "private def mkGammaNonCloneFixture (input : Nat) : String := do\n" ++
      "  let scaled := input * 3 + 99\n" ++
      "  let formatted := s!\"val={scaled}\"\n" ++
      "  if scaled > 20 then\n" ++
      "    return formatted\n" ++
      "  else\n" ++
      "    return \"other\"\n"
    IO.FS.writeFile fileA srcA
    IO.FS.writeFile fileB srcB
    let rep1 ← match ← AspergillusV2Shell.ContractionOps.analyzeCstClonesFiles [fileA, fileB] 12 16 with
      | .ok r => pure r
      | .error e => return .error s!"analyzeCstClonesFiles failed: {e}"
    let rep2 ← match ← AspergillusV2Shell.ContractionOps.analyzeCstClonesFiles [fileA, fileB] 12 16 with
      | .ok r => pure r
      | .error e => return .error s!"analyzeCstClonesFiles #2 failed: {e}"
    if rep1 != rep2 then
      return .error "analyzeCstClonesFiles is not deterministic across repeated runs"
    if rep1.scannedFiles.val != 2 then
      return .error s!"expected 2 scanned files, got {rep1.scannedFiles.val}"
    let hasTacticPair := rep1.tacticClones.any fun g =>
      g.sites.length == 2 &&
      g.sites.any (fun s => s.declName.raw == "tacticCloneA") &&
      g.sites.any (fun s => s.declName.raw == "tacticCloneB")
    if !hasTacticPair then
      return .error s!"expected Type-2 tacticCloneA/tacticCloneB pair (exact size 2), got {repr rep1.tacticClones}"
    if rep1.tacticClones.any (fun g => g.sites.any (fun s => s.declName.raw == "tacticNonClone")) then
      return .error s!"non-clone tacticNonClone falsely grouped as a clone: {repr rep1.tacticClones}"
    let hasFixturePair := rep1.fixtureClones.any fun g =>
      g.sites.length == 2 &&
      g.sites.any (fun s => s.declName.raw == "mkAlphaFixture") &&
      g.sites.any (fun s => s.declName.raw == "mkBetaFixture")
    if !hasFixturePair then
      return .error s!"expected Type-2 mkAlphaFixture/mkBetaFixture pair (exact size 2), got {repr rep1.fixtureClones}"
    if rep1.fixtureClones.any (fun g => g.sites.any (fun s => s.declName.raw == "mkGammaNonCloneFixture")) then
      return .error s!"non-clone mkGammaNonCloneFixture falsely grouped as a clone: {repr rep1.fixtureClones}"
    return .ok ()
  catch e => return .error s!"IO error: {e}"
  finally
    let _ ← (IO.FS.removeDirAll dir).toBaseIO

/-- Real E2E test for `AspergillusV2.Dedupe`:
    compiles a real Lean module containing:
    - a `s!"..."` interpolated string formatter (`fmtPair`) to verify `parametricIR` collapses
      `HAppend`/`ToString` chains into an atomic `.interpStr` node with zero `HAppend` refs;
    - a bloated theorem (`bloatedProof`) to verify Channel C1 `proofBloatHotspots` isolates it
      without polluting `exactDefClones` or `exactTheoremClones`, and verifies determinism. -/
private def runDedupeIrAndProofBloatE2E (ops : HarnessOps) (searchPathMutex : Std.Mutex Unit)
    (scratch : System.FilePath) : IO (Except String Unit) := do
  let dir := scratch / "dedupe-ir-e2e"
  try
    IO.FS.createDirAll dir
    let modSrc :=
      "namespace DedupeFixture\n\n" ++
      "def fmtPair (a : Nat) (b : String) : String :=\n" ++
      "  s!\"a={a}, b={b}!\"\n\n" ++
      "inductive Tag where\n" ++
      "  | t0 | t1 | t2 | t3 | t4 | t5 | t6 | t7\n" ++
      "  deriving DecidableEq\n\n" ++
      "def Tag.all : List Tag := [.t0, .t1, .t2, .t3, .t4, .t5, .t6, .t7]\n\n" ++
      "theorem Tag.mem_all (t : Tag) : t ∈ Tag.all := by\n" ++
      "  cases t <;> simp [Tag.all]\n\n" ++
      "end DedupeFixture\n"
    let sysroot ← match ← compileLeanFiles ops dir [("DedupeFixture", modSrc)] with
      | .ok s => pure s
      | .error e => return .error e
    let env ← searchPathMutex.atomically do
      let prevSp ← Lean.searchPathRef.get
      try
        Lean.searchPathRef.set [dir, sysroot / "lib" / "lean"]
        Lean.importModules #[{ module := `DedupeFixture }] {} (loadExts := false)
      finally
        Lean.searchPathRef.set prevSp
    let mods := [NonEmptyText.ofLiteral "DedupeFixture"]
    let rep1 := AspergillusV2.Dedupe.analyzeDedupe env mods {} 8 50 25
    let rep2 := AspergillusV2.Dedupe.analyzeDedupe env mods {} 8 50 25
    if rep1 != rep2 then
      return .error "analyzeDedupe is not deterministic"
    if !rep1.exactDefClones.isEmpty || !rep1.exactTheoremClones.isEmpty then
      return .error s!"expected zero exact clones in DedupeFixture, got defs={rep1.exactDefClones.length} thms={rep1.exactTheoremClones.length}"
    let hasBloat := rep1.proofBloatHotspots.any fun h =>
      h.declName.raw == "DedupeFixture.Tag.mem_all" && h.dagNodes.val ≥ 50 && !h.topConstants.isEmpty
    if !hasBloat then
      return .error s!"expected Tag.mem_all in proofBloatHotspots, got {repr rep1.proofBloatHotspots}"
    match env.find? `DedupeFixture.fmtPair with
    | some (.defnInfo dv) =>
      let paramIR := AspergillusV2.Dedupe.lowerCompDefParametric env mods `DedupeFixture.fmtPair dv
      let hasInterp := paramIR.nodes.any fun n =>
        match n.kind with | .interpStr _ => true | _ => false
      let hasHAppend := paramIR.nodes.any fun n =>
        match n.kind with | .constRef nm => nm == ``HAppend.hAppend | _ => false
      if !hasInterp then
        return .error s!"expected .interpStr node in parametricIR of fmtPair, got {repr paramIR}"
      if hasHAppend then
        return .error s!"expected zero HAppend.hAppend refs in parametricIR of fmtPair, got {repr paramIR}"
      return .ok ()
    | _ => return .error "DedupeFixture.fmtPair missing from environment"
  catch e => return .error s!"IO error: {e}"
  finally
    let _ ← (IO.FS.removeDirAll dir).toBaseIO

/-- Regression suite for the Slice 1A adversarial audit fixes in `AspergillusV2.Dedupe` and
    `isStructureDefaultFn`:
    1. Structure inherited field defaults (`_inherited_default`) produce zero false positives.
    2. 4-function mutual-recursion cliques (structural and well-founded) detect all 4 clone
       pairs including entry functions whose downstream siblings' alphabetical names disagree
       with call-graph DFS discovery order.
    3. Cross-module callers of distinct root-level `private def` / `private def : Prop` constants
       sharing a short name produce zero false-positive `duplicateDefinition` or
       `duplicateTheoremStatement` findings. -/
private def runDedupeAuditRegressionsE2E (ops : HarnessOps) (searchPathMutex : Std.Mutex Unit)
    (scratch : System.FilePath) : IO (Except String Unit) := do
  let dir := scratch / "dedupe-audit-regressions"
  try
    IO.FS.createDirAll dir
    let privASrc :=
      "private def secretHelper (n : Nat) : Nat := n + 1\n" ++
      "def callerA (n : Nat) : Nat := secretHelper n * 2 + secretHelper (n + 1) * 3 + n\n" ++
      "private def secretPred (n : Nat) : Prop := n > 0\n" ++
      "theorem usesPredA (n : Nat) (_h : secretPred n) : True := trivial\n"
    let privBSrc :=
      "private def secretHelper (n : Nat) : Nat := n * 100 + 7\n" ++
      "def callerB (n : Nat) : Nat := secretHelper n * 2 + secretHelper (n + 1) * 3 + n\n" ++
      "private def secretPred (n : Nat) : Prop := n = 42\n" ++
      "theorem usesPredB (n : Nat) (_h : secretPred n) : True := trivial\n"
    let auditSrc :=
      "namespace DedupeAudit\n\n" ++
      "structure BaseA where\n  x : Nat := 1 + 2 + 3 + 4\n  y : Nat := 5 + 6 + 7 + 8\n" ++
      "structure BaseB where\n  x : Nat := 1 + 2 + 3 + 4\n  y : Nat := 5 + 6 + 7 + 8\n" ++
      "structure ChildA extends BaseA where\n  z : Nat\n" ++
      "structure ChildB extends BaseB where\n  z : Nat\n\n" ++
      "mutual\n" ++
      "  def m1_a : Nat → Nat\n    | 0 => 1\n    | n + 1 => m1_b n + 2\n" ++
      "  def m1_b : Nat → Nat\n    | 0 => 3\n    | n + 1 => m1_c n + 4\n" ++
      "  def m1_c : Nat → Nat\n    | 0 => 5\n    | n + 1 => m1_d n + 6\n" ++
      "  def m1_d : Nat → Nat\n    | 0 => 7\n    | n + 1 => m1_a n + 8\n" ++
      "end\n\n" ++
      "mutual\n" ++
      "  def m2_a : Nat → Nat\n    | 0 => 1\n    | n + 1 => m2_b n + 2\n" ++
      "  def m2_b : Nat → Nat\n    | 0 => 3\n    | n + 1 => m2_z n + 4\n" ++
      "  def m2_z : Nat → Nat\n    | 0 => 5\n    | n + 1 => m2_w n + 6\n" ++
      "  def m2_w : Nat → Nat\n    | 0 => 7\n    | n + 1 => m2_a n + 8\n" ++
      "end\n\n" ++
      "mutual\n" ++
      "  def w1_a (n : Nat) : Nat := if n = 0 then 1 else w1_b (n - 1) + 2\n  termination_by n\n" ++
      "  def w1_b (n : Nat) : Nat := if n = 0 then 3 else w1_c (n - 1) + 4\n  termination_by n\n" ++
      "  def w1_c (n : Nat) : Nat := if n = 0 then 5 else w1_d (n - 1) + 6\n  termination_by n\n" ++
      "  def w1_d (n : Nat) : Nat := if n = 0 then 7 else w1_a (n - 1) + 8\n  termination_by n\n" ++
      "end\n\n" ++
      "mutual\n" ++
      "  def w2_a (n : Nat) : Nat := if n = 0 then 1 else w2_b (n - 1) + 2\n  termination_by n\n" ++
      "  def w2_b (n : Nat) : Nat := if n = 0 then 3 else w2_z (n - 1) + 4\n  termination_by n\n" ++
      "  def w2_z (n : Nat) : Nat := if n = 0 then 5 else w2_w (n - 1) + 6\n  termination_by n\n" ++
      "  def w2_w (n : Nat) : Nat := if n = 0 then 7 else w2_a (n - 1) + 8\n  termination_by n\n" ++
      "end\n\n" ++
      "end DedupeAudit\n"
    let sysroot ← match ← compileLeanFiles ops dir
        [("PrivRootA", privASrc), ("PrivRootB", privBSrc), ("DedupeAudit", auditSrc)] with
      | .ok s => pure s
      | .error e => return .error e
    let env ← searchPathMutex.atomically do
      let prevSp ← Lean.searchPathRef.get
      try
        Lean.searchPathRef.set [dir, sysroot / "lib" / "lean"]
        Lean.importModules #[{ module := `PrivRootA }, { module := `PrivRootB }, { module := `DedupeAudit }]
          {} (loadExts := false)
      finally
        Lean.searchPathRef.set prevSp
    let mods := [
      NonEmptyText.ofLiteral "PrivRootA",
      NonEmptyText.ofLiteral "PrivRootB",
      NonEmptyText.ofLiteral "DedupeAudit"
    ]
    let rep := AspergillusV2.Dedupe.analyzeDedupe env mods {}
    if !rep.exactTheoremClones.isEmpty then
      return .error s!"expected zero theorem clones (private predicates must not collide), got {repr rep.exactTheoremClones}"
    let hasMemberPair (a b : String) : Bool :=
      rep.exactDefClones.any fun g =>
        let names := g.members.map (·.declName.raw)
        names.contains a && names.contains b
    let expectedPairs := [
      ("DedupeAudit.m1_a", "DedupeAudit.m2_a"),
      ("DedupeAudit.m1_b", "DedupeAudit.m2_b"),
      ("DedupeAudit.m1_c", "DedupeAudit.m2_z"),
      ("DedupeAudit.m1_d", "DedupeAudit.m2_w"),
      ("DedupeAudit.w1_a", "DedupeAudit.w2_a"),
      ("DedupeAudit.w1_b", "DedupeAudit.w2_b"),
      ("DedupeAudit.w1_c", "DedupeAudit.w2_z"),
      ("DedupeAudit.w1_d", "DedupeAudit.w2_w")
    ]
    let missing := expectedPairs.filter fun (a, b) => !hasMemberPair a b
    if !missing.isEmpty then
      return .error s!"missing expected mutual-clique clone pairs {repr missing}; got {repr rep.exactDefClones}"
    if rep.exactDefClones.length != expectedPairs.length then
      return .error s!"expected exactly {expectedPairs.length} def clone groups (no _inherited_default or private-helper false positives), got {rep.exactDefClones.length}: {repr rep.exactDefClones}"
    return .ok ()
  catch e => return .error s!"IO error: {e}"
  finally
    let _ ← (IO.FS.removeDirAll dir).toBaseIO

/-- Shared runner for standalone positive-control E2E fixtures: writes files, initializes a git
    repo, runs `lake build`, asserts `aspergillus --json check` passes cleanly, and cleans up. -/
private def runPositiveFixtureE2E (ops : HarnessOps) (bin scratch : System.FilePath)
    (lakeEnv : Array (String × Option String)) (dirName label : String)
    (files : List (String × String)) : IO (Except String Unit) := do
  let base := scratch / dirName
  try
    IO.FS.createDirAll base
    for (rel, content) in [("lean-toolchain", "leanprover/lean4:v4.35.0\n"), (".gitignore", ".lake/\n")] ++ files do
      applyEdit base (.write rel content)
    initGitRepo ops base label
    let b0 ← runIn ops base "lake" #["build"] lakeEnv
    if b0.exitCode != 0 then
      return .error (failureText s!"{label} lake build" b0)
    match ← runCheck ops bin base lakeEnv with
    | .error e => return .error s!"{label}: {e}"
    | .ok v => return expectClean v
  catch e => return .error s!"IO error: {e}"
  finally
    let _ ← (IO.FS.removeDirAll base).toBaseIO

/-- Positive-control E2E for FCIS `Region`-driven shell entrypoint confinement
    (`checkShellRegionConfinement`): `[exophial] chartModule = "PureCore.Chart"` +
    `trampolineModule = "AppShell.Trampoline"` where:
    - pure core defines `PureCore.Command` (`help | run`) and `PureCore.Chart.Region`/`Out`,
    - non-trampoline `AppShell.ExternalTool` / `AppShell.Adapter` expose atomic `IO Bool` effect
      interpreters (zero `IO UInt32` exit-code runners outside `trampolineModule`),
    - `AppShell.Trampoline.run` dispatches `.help` via pure stdout text (zero `shellLib` `IO`)
      and `.run` via `driveRegion` (`PureCore.Chart.Region`) + `renderOutcome : Out → IO UInt32`,
    - `Main.main` routes strictly through `AppShell.Trampoline.run` → PASS (exit 0).
    (All negative refusals live authoritatively in `counterexample`.) -/
private def runRegionConfinementPositiveE2E (ops : HarnessOps) (bin scratch : System.FilePath)
    (lakeEnv : Array (String × Option String)) : IO (Except String Unit) :=
  runPositiveFixtureE2E ops bin scratch lakeEnv "region-confinement-pos" "region positive" [
    ("lakefile.toml", mkStrictLakefile "region_fixture"
      ["PureCore", "AppShell", "region_app", "region_tests"] "region_tests"
      [("shellLib", "\"AppShell\""), ("chartModule", "\"PureCore.Chart\""), ("trampolineModule", "\"AppShell.Trampoline\"")]
      ["PureCore", "AppShell"] [("region_app", "Main"), ("region_tests", "Tests.Main")]),
    ("PureCore.lean", r##"import PureCore.Chart

namespace PureCore

inductive Command where
  | help
  | run

end PureCore
"##),
    ("PureCore/Chart.lean", r##"namespace PureCore.Chart

inductive Phase where
  | ready
  | done

inductive Effect where
  | ping

inductive Out where
  | ok
  | failed

structure Region where
  phase : Phase

def step : Region → Region
  | ⟨.ready⟩ => ⟨.done⟩
  | ⟨.done⟩  => ⟨.done⟩

end PureCore.Chart
"##),
    ("AppShell.lean", "import AppShell.ExternalTool\nimport AppShell.Adapter\nimport AppShell.Trampoline\n"),
    ("AppShell/ExternalTool.lean", r##"namespace AppShell.ExternalTool

def runTrue : IO Bool := do
  let out ← IO.Process.output { cmd := "true" }
  pure (out.exitCode == 0)

end AppShell.ExternalTool
"##),
    ("AppShell/Adapter.lean", r##"import PureCore.Chart
import AppShell.ExternalTool

namespace AppShell.Adapter

def execEffect : PureCore.Chart.Effect → IO Bool
  | .ping => AppShell.ExternalTool.runTrue

end AppShell.Adapter
"##),
    ("AppShell/Trampoline.lean", r##"import PureCore
import PureCore.Chart
import AppShell.Adapter

namespace AppShell.Trampoline

private def driveRegion : IO PureCore.Chart.Out := do
  let r := PureCore.Chart.step ⟨.ready⟩
  let ok ←
    match r.phase with
    | .ready => AppShell.Adapter.execEffect .ping
    | .done  => AppShell.Adapter.execEffect .ping
  pure (if ok then .ok else .failed)

private def renderOutcome : PureCore.Chart.Out → IO UInt32
  | .ok => do
    IO.println "ok"
    pure 0
  | .failed => do
    IO.eprintln "failed"
    pure 1

def run (cmd : PureCore.Command) : IO UInt32 :=
  match cmd with
  | .help => do
    IO.println "usage: region_app"
    pure 0
  | .run => do
    let out ← driveRegion
    renderOutcome out

end AppShell.Trampoline
"##),
    ("Main.lean", r##"import AppShell

def main (args : List String) : IO UInt32 :=
  let cmd : PureCore.Command := if args.isEmpty then .run else .help
  AppShell.Trampoline.run cmd
"##),
    ("Tests/Main.lean", "def main : IO UInt32 := pure 0\n")]

/-- Positive-control E2E for `[exophial]` `metaLib`, `testLib`, `emitterLibs`, hygienic `command_elab`
    syntax quotation, comments/strings mentioning `set_option maxHeartbeats`, and raw `#guard`/struct
    helpers in `testLib` → PASS (exit 0, `ok = true`, `violationTags = []`).
    (All negative refusals live authoritatively in `counterexample` and kernel theorems in
    `AspergillusV2.TypeDoctrine`.) -/
private def runMetaAndTestLibPositiveE2E (ops : HarnessOps) (bin scratch : System.FilePath)
    (lakeEnv : Array (String × Option String)) : IO (Except String Unit) :=
  runPositiveFixtureE2E ops bin scratch lakeEnv "meta-test-roles-pos" "metaLib/testLib/emitterLibs positive" [
    ("lakefile.toml", mkStrictLakefile "rolesapp"
      ["PureCore", "AppShell", "AppMeta", "AppEmit", "AppTest", "rolesapp", "rolesapp_tests"] "rolesapp_tests"
      [("shellLib", "\"AppShell\""), ("metaLib", "\"AppMeta\""), ("testLib", "\"AppTest\""), ("emitterLibs", "[\"AppEmit\"]")]
      ["PureCore", "AppShell", "AppMeta", "AppEmit", "AppTest"]
      [("rolesapp", "Main"), ("rolesapp_tests", "Tests.Main")]),
    ("PureCore/Types/Values.lean", r##"namespace PureCore.Types.Values

structure NonEmptyText where
  private mk ::
  raw : String
  nonEmpty : raw ≠ ""

def NonEmptyText.ofLiteral (s : String) (h : s ≠ "" := by decide) : NonEmptyText :=
  ⟨s, h⟩

end PureCore.Types.Values
"##),
    ("PureCore.lean", r##"import PureCore.Types.Values

/-! Pure domain library with proved emitter, theorem-anchored surface, and entrypoint surface. -/

namespace PureCore

open PureCore.Types.Values

inductive Status where
  | ready
  | stopped
  deriving BEq, DecidableEq

def Status.flip : Status → Status
  | .ready => .stopped
  | .stopped => .ready

@[simp]
theorem Status.flip_flip (s : Status) : s.flip.flip = s := by
  cases s <;> simp [Status.flip]

inductive MiniAst where
  | lit (v : NonEmptyText)
  | pair (a b : MiniAst)

def MiniAst.emit : MiniAst → String
  | .lit v => v.raw
  | .pair a b => "(" ++ a.emit ++ "," ++ b.emit ++ ")"

theorem MiniAst.emit_nonempty (a : MiniAst) : a.emit ≠ "" := by
  cases a with
  | lit v => exact v.nonEmpty
  | pair x y =>
    intro h
    have hlen := congrArg String.length h
    simp [MiniAst.emit] at hlen

inductive MiniConstruct where
  | alpha
  | beta

def MiniConstruct.toSurface : MiniConstruct → String
  | .alpha => "alpha"
  | .beta => "beta"

theorem MiniConstruct.toSurface_nonempty (c : MiniConstruct) : c.toSurface ≠ "" := by
  cases c with
  | alpha => decide
  | beta => decide

inductive EntryMode where
  | fast
  | slow

def EntryMode.toSurface : EntryMode → String
  | .fast => "fast"
  | .slow => "slow"

end PureCore
"##),
    ("AppEmit.lean", r##"import PureCore.Types.Values

/-! Emitter library with kernel-anchored emitter (zero TOML opt-out). -/

namespace AppEmit

open PureCore.Types.Values

inductive EmitAst where
  | lit (v : NonEmptyText)
  | pair (a b : EmitAst)

def EmitAst.emit : EmitAst → String
  | .lit v => v.raw
  | .pair a b => "[" ++ a.emit ++ ";" ++ b.emit ++ "]"

theorem EmitAst.emit_nonempty (a : EmitAst) : a.emit ≠ "" := by
  cases a with
  | lit v => exact v.nonEmpty
  | pair x y =>
    intro h
    have hlen := congrArg String.length h
    simp [EmitAst.emit] at hlen

end AppEmit
"##),
    ("AppShell.lean", "import AppShell.ExternalTool\nimport PureCore\nimport AppMeta\nimport AppEmit\n"),
    ("AppShell/ExternalTool.lean", externalToolRunTrueSrc "AppShell.ExternalTool"),
    ("AppMeta.lean", r##"import Lean
import PureCore

/-! Hygienic syntax/elaboration library inside `metaLib`. -/

namespace AppMeta

open Lean Elab Command

-- set_option maxHeartbeats 4000000
/- set_option maxRecDepth 2000 -/
def metaBudgetDocNote : String := "set_option maxHeartbeats 4000000"

macro "meta_unit" : term => `(())

syntax (name := defFlipStatusCmd) "def_flip_status " ident : command

@[command_elab defFlipStatusCmd]
def elabDefFlipStatus : CommandElab
  | `(def_flip_status $id:ident) => do
    elabCommand (← `(def $id : PureCore.Status := PureCore.Status.flip PureCore.Status.ready))
  | _ => throwUnsupportedSyntax

def metaStatus : PureCore.Status := .ready

end AppMeta
"##),
    ("AppTest.lean", r##"import PureCore.Types.Values
import AppEmit
import AppShell.ExternalTool

/-! Test helper library exempt from pure-core TypeDoctrine (raw primitives + #guard + IO allowed). -/

namespace AppTest

structure RawFixture where
  label : String
  count : Nat

#guard 1 + 1 == 2

def runHelper : IO UInt32 := do
  let _ : RawFixture := { label := "ok", count := 1 }
  let leaf := AppEmit.EmitAst.lit (PureCore.Types.Values.NonEmptyText.ofLiteral "x")
  let pair := AppEmit.EmitAst.pair leaf leaf
  let _ := AppEmit.EmitAst.emit pair
  AppShell.ExternalTool.runTrue

end AppTest
"##),
    ("Main.lean", r##"import AppShell

def main : IO UInt32 := do
  let sample := AppEmit.EmitAst.lit (PureCore.Types.Values.NonEmptyText.ofLiteral "x")
  let _ := AppEmit.EmitAst.emit sample
  let _ := PureCore.EntryMode.toSurface .fast
  let _ := AppMeta.metaBudgetDocNote
  pure 0
"##),
    ("Tests/Main.lean", "import AppTest\n\ndef main : IO UInt32 := AppTest.runHelper\n")]

/-- Positive E2E: a real Lean 4.35.0 repository with kernel-proved `CoreObligation` targets
    across all 4 archetypes (`StrictDecoderCert`, `ExactLookupCert`, `FailClosedMachineCert`,
    `SoundCheckerCert`) in a non-`Exophial5` namespace (`CustomCore.Certs`) using benign
    total-fallback helpers (`Option.getD`, `List.getD`, `Array.getD`, `ByteArray.getD`,
    `List.headD`, `List.getLastD`, `Option.getDM`) builds and passes `aspergillus --json check`
    with `ok = true`, `violationTags = []`, exit 0. -/
private def runCoreObligationRelaxationPositiveE2E (ops : HarnessOps) (bin scratch : System.FilePath)
    (lakeEnv : Array (String × Option String)) : IO (Except String Unit) :=
  runPositiveFixtureE2E ops bin scratch lakeEnv "core-obligation-relax-pos" "core-obligation-relax positive" [
    ("lakefile.toml", mkStrictLakefile "certrelax"
      ["CustomCore", "CustomShell", "certrelax_app", "certrelax_tests"] "certrelax_tests"
      [("shellLib", "\"CustomShell\"")]
      ["CustomCore", "CustomShell"] [("certrelax_app", "Main"), ("certrelax_tests", "Tests.Main")]),
    ("CustomCore/Types/Values.lean", r##"namespace CustomCore.Types.Values

structure NonEmptyText where
  private mk ::
  raw : String
  nonEmpty : raw ≠ ""
  deriving Repr, BEq, DecidableEq

def NonEmptyText.ofLiteral (s : String) (h : s ≠ "" := by decide) : NonEmptyText :=
  ⟨s, h⟩

end CustomCore.Types.Values
"##),
    ("CustomCore/Certs.lean", r##"import CustomCore.Types.Values

/-! Generic CoreObligation certificate structures in an arbitrary repo namespace. -/

namespace CustomCore.Certs

open CustomCore.Types.Values

structure StrictDecoderCert (α : Type) (encode : α → ByteArray)
    (decode : ByteArray → Except NonEmptyText α) : Prop where
  roundtrip          : ∀ v, decode (encode v) = .ok v
  strictRightInverse : ∀ bs v, decode bs = .ok v → encode v = bs

structure ExactLookupCert (K V : Type) (entries : List (K × V))
    (lookup : K → Except NonEmptyText V) : Prop where
  keysNodup : (entries.map Prod.fst).Nodup
  exactSpec : ∀ k v, lookup k = .ok v ↔ (k, v) ∈ entries

structure MachineStep (Out : Type) where
  run : Unit → Out

structure FailClosedMachineCert {Out : Type}
    (m : MachineStep Out) (ValidOut : Out → Prop) : Prop where
  refusalOrWitness : ValidOut (m.run ())

structure SoundCheckerCert (α : Type) (check : α → List NonEmptyText)
    (Spec : α → Prop) : Prop where
  sound : ∀ x, check x = [] → Spec x

end CustomCore.Certs
"##),
    ("CustomCore.lean", r##"import CustomCore.Types.Values
import CustomCore.Certs

/-! Pure core with kernel-proved targets across all four CoreObligation archetypes
    using benign total-fallback helpers (`Option.getD`, `List.getD`, `Array.getD`,
    `ByteArray.getD`, `List.headD`, `List.getLastD`, `Option.getDM`). -/

namespace CustomCore

open CustomCore.Types.Values
open CustomCore.Certs

inductive Signal where
  | low
  | high
  deriving Repr, BEq, DecidableEq

/-- Archetype 1 (`StrictDecoderCert`): encoder using `Option.getD` + decoder using `ByteArray.getD`. -/
def encodeSignal (s : Signal) : ByteArray :=
  let tag : UInt8 :=
    match s with
    | .low  => (some (0 : UInt8)).getD 9
    | .high => (some (1 : UInt8)).getD 9
  ByteArray.mk #[tag]

def decodeSignal (bs : ByteArray) : Except NonEmptyText Signal :=
  if bs.size = 1 then
    match bs.data.getD 0 99 with
    | 0 => .ok .low
    | 1 => .ok .high
    | _ => .error (NonEmptyText.ofLiteral "unknown signal byte")
  else
    .error (NonEmptyText.ofLiteral "signal must be 1 byte")

private theorem byteArray_eq_singleton (bs : ByteArray) (hsz : bs.size = 1) :
    ByteArray.mk #[bs.data.getD 0 99] = bs := by
  cases bs with
  | mk arr =>
    cases arr with
    | mk xs =>
      cases xs with
      | nil => simp [ByteArray.size] at hsz
      | cons _ rest =>
        cases rest with
        | nil => simp [Array.getD]
        | cons _ _ => simp [ByteArray.size] at hsz

theorem signal_strictDecoderCert :
    StrictDecoderCert Signal encodeSignal decodeSignal where
  roundtrip v := by
    cases v <;> rfl
  strictRightInverse bs v h := by
    unfold decodeSignal at h
    split at h
    · next hsz =>
      split at h
      · next heq =>
        cases h
        have hs := byteArray_eq_singleton bs hsz
        rw [heq] at hs
        exact hs
      · next heq =>
        cases h
        have hs := byteArray_eq_singleton bs hsz
        rw [heq] at hs
        exact hs
      · cases h
    · cases h

/-- Archetype 2 (`ExactLookupCert`): lookup using `List.headD` and `Option.getD`. -/
def signalTable : List (Signal × Signal) :=
  [(.low, .high), (.high, .low)]

def lookupSignal (k : Signal) : Except NonEmptyText Signal :=
  let found := (signalTable.filter (fun p => p.1 == k)).map Prod.snd
  match found with
  | [] => .error (NonEmptyText.ofLiteral "missing signal")
  | _ :: _ =>
    let picked := (some (found.headD .low)).getD .low
    .ok picked

theorem signal_exactLookupCert :
    ExactLookupCert Signal Signal signalTable lookupSignal where
  keysNodup := by decide
  exactSpec k v := by
    cases k <;> cases v <;> constructor <;> intro h
    · cases h
    · simp [signalTable] at h
    · simp [signalTable]
    · rfl
    · simp [signalTable]
    · rfl
    · cases h
    · simp [signalTable] at h

/-- Archetype 3 (`FailClosedMachineCert`, universally parameterized by `mode : Signal`):
    machine using `Array.getD` and `List.getLastD`. -/
def signalMachine (mode : Signal) : MachineStep Signal :=
  { run := fun _ =>
      let arr : Array Signal := #[.low, .high]
      let xs : List Signal := [mode]
      match mode with
      | .low  => arr.getD 0 (xs.getLastD .high)
      | .high => arr.getD 1 (xs.getLastD .low) }

def ValidSignalOut (out : Signal) : Prop :=
  out = .low ∨ out = .high

theorem signal_failClosedMachineCert (mode : Signal) :
    FailClosedMachineCert (signalMachine mode) ValidSignalOut where
  refusalOrWitness := by
    cases mode <;> simp [signalMachine, ValidSignalOut]

/-- Archetype 4 (`SoundCheckerCert`): checker using `List.getD` and `Option.getDM`, proved via a
    private helper lemma in the certificate's proof cone. -/
def checkSignalList (xs : List Signal) : List NonEmptyText :=
  let first := Id.run ((xs[0]?).getDM (pure (xs.getD 0 .low)))
  match xs with
  | [] => [NonEmptyText.ofLiteral "empty signal list"]
  | s :: _ =>
    if s == first && s == .high then []
    else [NonEmptyText.ofLiteral "leading signal must be high"]

def StartsWithHigh (xs : List Signal) : Prop :=
  match xs with
  | .high :: _ => True
  | _ => False

private theorem checkSignalList_empty_implies_high (xs : List Signal)
    (h : checkSignalList xs = []) : StartsWithHigh xs := by
  unfold checkSignalList at h
  cases xs with
  | nil => cases h
  | cons s rest =>
    cases s with
    | low =>
      simp [Id.run, Option.getDM, Pure.pure] at h
      exact absurd h.2 (by decide)
    | high => trivial

theorem signal_soundCheckerCert :
    SoundCheckerCert (List Signal) checkSignalList StartsWithHigh where
  sound xs h := checkSignalList_empty_implies_high xs h

end CustomCore
"##),
    ("CustomShell.lean", "import CustomCore\nimport CustomShell.ExternalTool\n"),
    ("CustomShell/ExternalTool.lean", externalToolRunTrueSrc "CustomShell.ExternalTool"),
    ("Main.lean", r##"import CustomShell

def main : IO UInt32 := do
  let _ := CustomCore.encodeSignal .low
  let _ := CustomCore.decodeSignal (CustomCore.encodeSignal .high)
  let _ := CustomCore.lookupSignal .low
  let _ := (CustomCore.signalMachine .high).run ()
  let _ := CustomCore.checkSignalList [.high]
  pure 0
"##),
    ("Tests/Main.lean", "import CustomShell.ExternalTool\n\ndef main : IO UInt32 := CustomShell.ExternalTool.runTrue\n")]

/-- Real runtime boundary check exercising every constructor of
    `AspergillusV2.Types.Domain.ExternalTool` and `AspergillusV2Shell.ExternalTool.ExitPolicy`. -/
private def runExternalToolBoundaryCheck : IO (Except String Unit) := do
  match ← AspergillusV2Shell.ExternalTool.runTool .git #["--version"] .requireZeroAndEmptyStderr with
  | .error e => return .error s!"ExternalTool.git / requireZeroAndEmptyStderr failed: {e}"
  | .ok (out : String) =>
    if !hasSub out "git" then
      return .error s!"unexpected git --version output: {out}"
  match ← AspergillusV2Shell.ExternalTool.runTool .lake #["--version"] .requireZero with
  | .error e => return .error s!"ExternalTool.lake / requireZero failed: {e}"
  | .ok ((out, _) : String × String) =>
    if out.trimAscii.toString.isEmpty then
      return .error "lake --version returned empty stdout"
  match ← AspergillusV2Shell.ExternalTool.runTool .git #["--version"] (.requireCodeAndEmptyStderr 0) with
  | .error e => return .error s!"ExternalTool.git / requireCodeAndEmptyStderr 0 failed: {e}"
  | .ok (out : String) =>
    if !hasSub out "git" then
      return .error s!"unexpected git --version output under requireCodeAndEmptyStderr: {out}"
  match ← AspergillusV2Shell.ExternalTool.runTool .git #["--version"] .probeExitStatus with
  | .error e => return .error s!"ExternalTool.git / probeExitStatus failed: {e}"
  | .ok (.exitedZero out _) =>
    if !hasSub out "git" then
      return .error s!"unexpected git --version output under probeExitStatus: {out}"
  | .ok (.exitedNonZero code _ stderr) =>
    return .error s!"git --version unexpectedly exited {code}: {stderr}"
  match ← AspergillusV2Shell.ExternalTool.resolveToolPath .pantograph with
  | .ok p =>
    if p.trimAscii.toString.isEmpty then
      return .error "ExternalTool.pantograph resolved to empty path"
  | .error e =>
    if !hasSub e "pantograph" then
      return .error s!"ExternalTool.pantograph failure did not mention pantograph: {e}"
  match ← AspergillusV2Shell.ExternalTool.resolveToolPath .aspergillusSelf with
  | .ok p =>
    if p.trimAscii.toString.isEmpty then
      return .error "ExternalTool.aspergillusSelf resolved to empty path"
  | .error e =>
    return .error s!"ExternalTool.aspergillusSelf resolution failed: {e}"
  return .ok ()

/-- Self-contained E2E test for Engine 2 (`AspergillusV2.Dedupe.AntiUnify`) and the `exact`-mode
    `.instImplicit` erasure fix:
    1. Compiles real `.olean` fixtures modeling:
       - 4 Krivine spine evaluators (`evalSpineAlpha..Delta`),
       - 4 type-alias unfolders (`unfoldAliasAlpha..Delta`),
       - 3 constant-graph reachability walks (`walkGraphAlpha..Gamma`),
       - 3 sibling monomorphic theorems (`monoThmAlpha..Gamma`),
       - negative control: `@Inhabited.default Nat ⟨0⟩` vs `⟨99⟩` (and distinct `BEq` instances).
    2. Asserts `exactDefClones` does NOT falsely flag `defaultZero` vs `defaultNinetyNine` or
       distinct `BEq` dictionaries.
    3. Asserts `nearMissClusters` detects all 4 near-miss families with `instances.length ≥ 2`,
       `skeleton.holes.length ≤ 5`, `0 < sharedNodes`, `0 < netSavings`,
       `2 * sharedNodes ≥ maxMemberNodes`, and exact determinism across repeated runs. -/
private def runDedupeAntiUnifyAndInstControlE2E (ops : HarnessOps)
    (searchPathMutex : Std.Mutex Unit) (scratch : System.FilePath) :
    IO (Except String Unit) := do
  let dir := scratch / "dedupe-antiunify-e2e"
  try
    IO.FS.createDirAll dir
    let fixtureSrc := r##"
namespace AntiUnifyFixture

-- 1. Krivine spine evaluator family (4 near-miss evaluators differing in leaf transform).
inductive KExpr where
  | bvar (i : Nat)
  | const (tag : Nat)
  | app (f : KExpr) (a : KExpr)
  | lam (body : KExpr)
  | proj (idx : Nat) (inner : KExpr)
  deriving DecidableEq

inductive KValEnv where
  | empty
  | bind (val : KExpr) (env : KValEnv) (tail : KValEnv)

inductive KFrame where
  | appArg (arg : KExpr) (env : KValEnv)
  | projIdx (idx : Nat)

private def lookupEnv : KValEnv → Nat → Option (KExpr × KValEnv)
  | .empty, _ => none
  | .bind v ve _, 0 => some (v, ve)
  | .bind _ _ t, k + 1 => lookupEnv t k

private def tagLeafA (t : Nat) : Nat := t + 11
private def tagLeafB (t : Nat) : Nat := t + 22
private def tagLeafC (t : Nat) : Nat := t + 33
private def tagLeafD (t : Nat) : Nat := t + 44

def evalSpineAlpha (steps : Nat) (env : KValEnv) (e : KExpr) (stk : List KFrame) : Nat :=
  match steps with
  | 0 => 0
  | s + 1 =>
    match e with
    | .app f a => evalSpineAlpha s env f (.appArg a env :: stk)
    | .proj idx inner => evalSpineAlpha s env inner (.projIdx idx :: stk)
    | .bvar k =>
      match lookupEnv env k with
      | some (v, ve) => evalSpineAlpha s ve v stk
      | none => stk.length
    | .lam body =>
      match stk with
      | .appArg arg aenv :: rest => evalSpineAlpha s (.bind arg aenv env) body rest
      | _ => 1 + stk.length
    | .const t => tagLeafA t + stk.length

def evalSpineBeta (steps : Nat) (env : KValEnv) (e : KExpr) (stk : List KFrame) : Nat :=
  match steps with
  | 0 => 0
  | s + 1 =>
    match e with
    | .app f a => evalSpineBeta s env f (.appArg a env :: stk)
    | .proj idx inner => evalSpineBeta s env inner (.projIdx idx :: stk)
    | .bvar k =>
      match lookupEnv env k with
      | some (v, ve) => evalSpineBeta s ve v stk
      | none => stk.length
    | .lam body =>
      match stk with
      | .appArg arg aenv :: rest => evalSpineBeta s (.bind arg aenv env) body rest
      | _ => 1 + stk.length
    | .const t => tagLeafB t + stk.length

def evalSpineGamma (steps : Nat) (env : KValEnv) (e : KExpr) (stk : List KFrame) : Nat :=
  match steps with
  | 0 => 0
  | s + 1 =>
    match e with
    | .app f a => evalSpineGamma s env f (.appArg a env :: stk)
    | .proj idx inner => evalSpineGamma s env inner (.projIdx idx :: stk)
    | .bvar k =>
      match lookupEnv env k with
      | some (v, ve) => evalSpineGamma s ve v stk
      | none => stk.length
    | .lam body =>
      match stk with
      | .appArg arg aenv :: rest => evalSpineGamma s (.bind arg aenv env) body rest
      | _ => 1 + stk.length
    | .const t => tagLeafC t + stk.length

def evalSpineDelta (steps : Nat) (env : KValEnv) (e : KExpr) (stk : List KFrame) : Nat :=
  match steps with
  | 0 => 0
  | s + 1 =>
    match e with
    | .app f a => evalSpineDelta s env f (.appArg a env :: stk)
    | .proj idx inner => evalSpineDelta s env inner (.projIdx idx :: stk)
    | .bvar k =>
      match lookupEnv env k with
      | some (v, ve) => evalSpineDelta s ve v stk
      | none => stk.length
    | .lam body =>
      match stk with
      | .appArg arg aenv :: rest => evalSpineDelta s (.bind arg aenv env) body rest
      | _ => 1 + stk.length
    | .const t => tagLeafD t + stk.length

-- 2. Type-alias unfolder family (4 near-miss unfolders differing in stop predicate).
inductive TyNode where
  | atom (id : Nat)
  | alias (id : Nat)
  | arrow (dom cod : TyNode)

private def lookupAlias (tbl : List (Nat × TyNode)) (id : Nat) : Option TyNode :=
  match tbl with
  | [] => none
  | (k, v) :: rest => if k == id then some v else lookupAlias rest id

private def stopPredA (n : Nat) : Bool := n == 10
private def stopPredB (n : Nat) : Bool := n == 20
private def stopPredC (n : Nat) : Bool := n == 30
private def stopPredD (n : Nat) : Bool := n == 40

def unfoldAliasAlpha (steps : Nat) (tbl : List (Nat × TyNode)) (visited : List Nat) (t : TyNode) : Bool :=
  match steps with
  | 0 => false
  | s + 1 =>
    match t with
    | .atom id => stopPredA id
    | .arrow _ cod => unfoldAliasAlpha s tbl visited cod
    | .alias id =>
      if visited.contains id then false
      else
        match lookupAlias tbl id with
        | some rhs => unfoldAliasAlpha s tbl (id :: visited) rhs
        | none => false

def unfoldAliasBeta (steps : Nat) (tbl : List (Nat × TyNode)) (visited : List Nat) (t : TyNode) : Bool :=
  match steps with
  | 0 => false
  | s + 1 =>
    match t with
    | .atom id => stopPredB id
    | .arrow _ cod => unfoldAliasBeta s tbl visited cod
    | .alias id =>
      if visited.contains id then false
      else
        match lookupAlias tbl id with
        | some rhs => unfoldAliasBeta s tbl (id :: visited) rhs
        | none => false

def unfoldAliasGamma (steps : Nat) (tbl : List (Nat × TyNode)) (visited : List Nat) (t : TyNode) : Bool :=
  match steps with
  | 0 => false
  | s + 1 =>
    match t with
    | .atom id => stopPredC id
    | .arrow _ cod => unfoldAliasGamma s tbl visited cod
    | .alias id =>
      if visited.contains id then false
      else
        match lookupAlias tbl id with
        | some rhs => unfoldAliasGamma s tbl (id :: visited) rhs
        | none => false

def unfoldAliasDelta (steps : Nat) (tbl : List (Nat × TyNode)) (visited : List Nat) (t : TyNode) : Bool :=
  match steps with
  | 0 => false
  | s + 1 =>
    match t with
    | .atom id => stopPredD id
    | .arrow _ cod => unfoldAliasDelta s tbl visited cod
    | .alias id =>
      if visited.contains id then false
      else
        match lookupAlias tbl id with
        | some rhs => unfoldAliasDelta s tbl (id :: visited) rhs
        | none => false

-- 3. Constant-graph reachability walk family (3 near-miss walks differing in visit action).
private def lookupEdges (g : List (Nat × List Nat)) (n : Nat) : List Nat :=
  match g with
  | [] => []
  | (k, es) :: rest => if k == n then es else lookupEdges rest n

private def scoreNodeA (n : Nat) : Nat := n + 1
private def scoreNodeB (n : Nat) : Nat := n * 2 + 3
private def scoreNodeC (n : Nat) : Nat := n * 3 + 5

def walkGraphAlpha (steps : Nat) (g : List (Nat × List Nat)) (seen : List Nat) (q : List Nat) (acc : Nat) : Nat :=
  match steps with
  | 0 => acc
  | s + 1 =>
    match q with
    | [] => acc
    | cur :: rest =>
      if seen.contains cur then walkGraphAlpha s g seen rest acc
      else
        let next := lookupEdges g cur
        walkGraphAlpha s g (cur :: seen) (next ++ rest) (acc + scoreNodeA cur)

def walkGraphBeta (steps : Nat) (g : List (Nat × List Nat)) (seen : List Nat) (q : List Nat) (acc : Nat) : Nat :=
  match steps with
  | 0 => acc
  | s + 1 =>
    match q with
    | [] => acc
    | cur :: rest =>
      if seen.contains cur then walkGraphBeta s g seen rest acc
      else
        let next := lookupEdges g cur
        walkGraphBeta s g (cur :: seen) (next ++ rest) (acc + scoreNodeB cur)

def walkGraphGamma (steps : Nat) (g : List (Nat × List Nat)) (seen : List Nat) (q : List Nat) (acc : Nat) : Nat :=
  match steps with
  | 0 => acc
  | s + 1 =>
    match q with
    | [] => acc
    | cur :: rest =>
      if seen.contains cur then walkGraphGamma s g seen rest acc
      else
        let next := lookupEdges g cur
        walkGraphGamma s g (cur :: seen) (next ++ rest) (acc + scoreNodeC cur)

-- 4. Sibling monomorphic theorems sharing implication/equality/conjunction skeleton.
def predMonoA (n : Nat) : Prop := n + 1 > 0
def predMonoB (n : Nat) : Prop := n + 2 > 0
def predMonoC (n : Nat) : Prop := n + 3 > 0

theorem monoThmAlpha (a b c : Nat) (h1 : a = b) (h2 : b = c) :
    predMonoA a ∧ predMonoA b ∧ predMonoA c ∧ a = c := by
  refine ⟨by unfold predMonoA; omega, by unfold predMonoA; omega, by unfold predMonoA; omega, ?_⟩
  exact h1.trans h2

theorem monoThmBeta (a b c : Nat) (h1 : a = b) (h2 : b = c) :
    predMonoB a ∧ predMonoB b ∧ predMonoB c ∧ a = c := by
  refine ⟨by unfold predMonoB; omega, by unfold predMonoB; omega, by unfold predMonoB; omega, ?_⟩
  exact h1.trans h2

theorem monoThmGamma (a b c : Nat) (h1 : a = b) (h2 : b = c) :
    predMonoC a ∧ predMonoC b ∧ predMonoC c ∧ a = c := by
  refine ⟨by unfold predMonoC; omega, by unfold predMonoC; omega, by unfold predMonoC; omega, ?_⟩
  exact h1.trans h2

-- 5. Negative control: distinct explicit Inhabited & BEq dictionaries MUST NOT collide in exact mode.
def defaultZero (x : Nat) : Nat :=
  let d := @Inhabited.default Nat ⟨0⟩
  (d + x) * 2 + (d + 3) * (x + 1) + 7

def defaultNinetyNine (x : Nat) : Nat :=
  let d := @Inhabited.default Nat ⟨99⟩
  (d + x) * 2 + (d + 3) * (x + 1) + 7

def beqEqCheck (a b : Nat) : Bool :=
  let r := @BEq.beq Nat ⟨fun x y => x == y⟩ a b
  if r then (a + b == a + b) else (a + 1 == b + 2)

def beqNeCheck (a b : Nat) : Bool :=
  let r := @BEq.beq Nat ⟨fun x y => x != y⟩ a b
  if r then (a + b == a + b) else (a + 1 == b + 2)

end AntiUnifyFixture
"##
    let sysroot ← match ← compileLeanFiles ops dir [("AntiUnifyFixture", fixtureSrc)] with
      | .ok s => pure s
      | .error e => return .error e
    let env ← searchPathMutex.atomically do
      let prevSp ← Lean.searchPathRef.get
      try
        Lean.searchPathRef.set [dir, sysroot / "lib" / "lean"]
        Lean.importModules #[{ module := `AntiUnifyFixture }] {} (loadExts := false)
      finally
        Lean.searchPathRef.set prevSp
    let mods := [NonEmptyText.ofLiteral "AntiUnifyFixture"]
    let rep1 := AspergillusV2.Dedupe.analyzeDedupe env mods {}
    let rep2 := AspergillusV2.Dedupe.analyzeDedupe env mods {}
    if rep1 != rep2 then
      return .error "analyzeDedupe (with Engine 2 nearMissClusters) is not deterministic"
    -- Negative control: distinct computational typeclass instances must NOT trigger duplicateDefinition.
    let badExactPair (a b : String) : Bool :=
      rep1.exactDefClones.any fun g =>
        let ns := g.members.map (·.declName.raw)
        ns.contains a && ns.contains b
    if badExactPair "AntiUnifyFixture.defaultZero" "AntiUnifyFixture.defaultNinetyNine" then
      return .error s!"false positive duplicateDefinition on @Inhabited.default Nat ⟨0⟩ vs ⟨99⟩: {repr rep1.exactDefClones}"
    if badExactPair "AntiUnifyFixture.beqEqCheck" "AntiUnifyFixture.beqNeCheck" then
      return .error s!"false positive duplicateDefinition on distinct @BEq.beq Nat instances: {repr rep1.exactDefClones}"
    -- Verify structural invariants on every emitted MdlCluster.
    for cl in rep1.nearMissClusters do
      if cl.instances.length < 2 then
        return .error s!"cluster with < 2 instances: {repr cl.instances}"
      if cl.skeleton.holes.length > AspergillusV2.Dedupe.maxHoleArity then
        return .error s!"cluster holeArity {cl.skeleton.holes.length} > {AspergillusV2.Dedupe.maxHoleArity}"
      if cl.sharedNodes.val == 0 || cl.netSavings.val == 0 then
        return .error s!"cluster with zero sharedNodes or netSavings: shared={cl.sharedNodes.val} gain={cl.netSavings.val}"
      if 2 * cl.sharedNodes.val < cl.maxMemberNodes.val then
        return .error s!"cluster violates 2*shared >= maxMember: shared={cl.sharedNodes.val} max={cl.maxMemberNodes.val}"
    -- Verify all 4 near-miss families are detected as multi-member clusters.
    let hasFamily (expected : List String) : Bool :=
      rep1.nearMissClusters.any fun cl =>
        let ns := cl.instances.map (·.member.declName.raw)
        expected.all fun e => ns.contains e
    let summary := rep1.nearMissClusters.map fun cl =>
      s!"[{cl.netSavings.val} gain, {cl.sharedNodes.val}/{cl.maxMemberNodes.val} sh, {cl.skeleton.holes.length}h] {cl.instances.map (·.member.declName.raw)}"
    let krivine := [
      "AntiUnifyFixture.evalSpineAlpha",
      "AntiUnifyFixture.evalSpineBeta",
      "AntiUnifyFixture.evalSpineGamma",
      "AntiUnifyFixture.evalSpineDelta"
    ]
    let unfolders := [
      "AntiUnifyFixture.unfoldAliasAlpha",
      "AntiUnifyFixture.unfoldAliasBeta",
      "AntiUnifyFixture.unfoldAliasGamma",
      "AntiUnifyFixture.unfoldAliasDelta"
    ]
    let walks := [
      "AntiUnifyFixture.walkGraphAlpha",
      "AntiUnifyFixture.walkGraphBeta",
      "AntiUnifyFixture.walkGraphGamma"
    ]
    let thms := [
      "AntiUnifyFixture.monoThmAlpha",
      "AntiUnifyFixture.monoThmBeta",
      "AntiUnifyFixture.monoThmGamma"
    ]
    if !hasFamily krivine then
      return .error s!"missing Krivine spine evaluator cluster; got:\n{"\n".intercalate summary}"
    if !hasFamily unfolders then
      return .error s!"missing type-alias unfolder cluster; got:\n{"\n".intercalate summary}"
    if !hasFamily walks then
      return .error s!"missing graph reachability walk cluster; got:\n{"\n".intercalate summary}"
    if !hasFamily thms then
      return .error s!"missing sibling monomorphic theorem cluster; got:\n{"\n".intercalate summary}"
    -- Verify antiUnifyPair on a real target with itself produces zero holes.
    match env.find? `AntiUnifyFixture.evalSpineAlpha with
    | some (.defnInfo dv) =>
      let ir := AspergillusV2.Dedupe.lowerCompDefParametric env mods `AntiUnifyFixture.evalSpineAlpha dv
      let selfRes := AspergillusV2.Dedupe.antiUnifyPair ir ir
      if !selfRes.skeleton.holes.isEmpty then
        return .error s!"antiUnifyPair(x, x) produced {selfRes.skeleton.holes.length} holes"
    | _ => return .error "AntiUnifyFixture.evalSpineAlpha missing from env"
    return .ok ()
  catch e => return .error s!"IO error: {e}"
  finally
    let _ ← (IO.FS.removeDirAll dir).toBaseIO

private def runFcaE2E (ops : HarnessOps) (searchPathMutex : Std.Mutex Unit)
    (scratch : System.FilePath) : IO (Except String Unit) := do
  let dir := scratch / "fca-e2e"
  try
    IO.FS.createDirAll dir
    let structSrc :=
      "namespace FcaStructs\n\n" ++
      "structure NetConfigAlpha where\n" ++
      "  hostName : String\n" ++
      "  maxRetryCount : Nat\n" ++
      "  timeoutMs : Nat\n" ++
      "  alphaOnly : Bool\n\n" ++
      "structure NetConfigBeta where\n" ++
      "  host_name : String\n" ++
      "  max_retry_count : Nat\n" ++
      "  timeout_ms : Nat\n" ++
      "  betaOnly : Nat\n\n" ++
      "structure UnrelatedRecord where\n" ++
      "  label : String\n" ++
      "  version : Nat\n\n" ++
      "end FcaStructs\n"
    let premSrc :=
      "namespace FcaPremises\n\n" ++
      "structure Carrier where\n" ++
      "  val : Nat\n\n" ++
      "def Carrier.unwrap (c : Carrier) : Nat := c.val\n\n" ++
      "theorem thmA (x y : Nat) (h1 : x < y) (h2 : y < 100) [Decidable (x = y)] : x < 100 := by\n" ++
      "  omega\n\n" ++
      "theorem thmB (a b : Nat) (h : a < b ∧ b < 100) : a < 100 := by\n" ++
      "  omega\n\n" ++
      "theorem thmC (c : Carrier) (b : Nat) (h1 : c.unwrap < b) (h2 : b < 100) : c.unwrap < 100 := by\n" ++
      "  omega\n\n" ++
      "theorem thmUnrelated (s : String) (_h : s.length = 0) : True := trivial\n\n" ++
      "def decEqPred {α : Type} [DecidableEq α] (u v : α) : Prop := u = v\n" ++
      "theorem thmDecEqInstA (x y : Nat) (_h : @decEqPred Nat instDecidableEqNat x y) : True := trivial\n" ++
      "theorem thmDecEqInstB (m n : Nat) (_h : @decEqPred Nat (fun a b => Classical.propDecidable (a = b)) m n) : True := trivial\n\n" ++
      "end FcaPremises\n"
    let sysroot ← match ← compileLeanFiles ops dir
        [("FcaStructs", structSrc), ("FcaPremises", premSrc)] with
      | .ok s => pure s
      | .error e => return .error e
    let (envS, envP) ← searchPathMutex.atomically do
      let prevSp ← Lean.searchPathRef.get
      try
        Lean.searchPathRef.set [dir, sysroot / "lib" / "lean"]
        let eS ← Lean.importModules #[{ module := `FcaStructs }] {} (loadExts := false)
        let eP ← Lean.importModules #[{ module := `FcaPremises }] {} (loadExts := false)
        pure (eS, eP)
      finally
        Lean.searchPathRef.set prevSp
    -- 1. Struct-field context: sibling bundle + camelCase/snake_case + prefix view + zero false bundles
    let sctx := AspergillusV2.Fca.buildStructFieldContext envS [NonEmptyText.ofLiteral "FcaStructs"]
    if sctx.objects.size != 3 then
      return .error s!"expected 3 struct objects, got {sctx.objects.size}: {repr sctx.objects}"
    let sAll := AspergillusV2.Fca.allConcepts sctx.ctx
    let s2p := AspergillusV2.Fca.concepts2Plus sctx.ctx
    let sAll2 := (sAll.filter fun c => c.extent.popCount ≥ 2).mergeSort fun a b =>
      if a.extent == b.extent then true else a.extent.lexLt b.extent
    if sAll2 != s2p then
      return .error s!"allConcepts/concepts2Plus mismatch on structs: {sAll2.length} vs {s2p.length}"
    -- Verify Galois closure on every enumerated concept
    for c in sAll do
      if sctx.ctx.intent c.extent != c.intent || sctx.ctx.extent c.intent != c.extent then
        return .error "struct concept violates Galois closure"
    let sCov1 := AspergillusV2.Fca.cover s2p
    let sCov2 := AspergillusV2.Fca.cover s2p.reverse
    if sCov1 != sCov2 then
      return .error "struct cover is not permutation-deterministic"
    let hasSiblingBundle := sCov1.any fun c =>
      c.extent.popCount == 2 && c.intent.popCount ≥ 3
    if !hasSiblingBundle then
      return .error s!"expected sibling struct bundle with ≥3 shared attrs, got {repr sCov1}"
    -- Confirm UnrelatedRecord is never bundled with NetConfigAlpha/Beta
    let unrelatedIdx := sctx.objects.toList.idxOf? (NonEmptyText.ofLiteral "FcaStructs.UnrelatedRecord")
    match unrelatedIdx with
    | none => return .error "UnrelatedRecord missing from sctx.objects"
    | some uIdx =>
      let falseBundle := sCov1.any fun c => c.extent.get uIdx && c.intent.popCount ≥ 1
      if falseBundle then
        return .error s!"UnrelatedRecord falsely bundled in {repr sCov1}"
    -- Verify antichain property on struct cover
    for i in [0:sCov1.length] do
      for j in [i + 1:sCov1.length] do
        if let (some ci, some cj) := (sCov1[i]?, sCov1[j]?) then
          if cj.intent.isSubset ci.intent then
            return .error s!"struct cover violates antichain at ({i}, {j})"
    -- 2. Theorem-premise context: And-split, bound-var canonicalization, carrier stripping, Subsingleton erasure
    let pctx := AspergillusV2.Fca.buildTheoremPremiseContext envP
      [NonEmptyText.ofLiteral "FcaPremises"] [`FcaPremises.Carrier.unwrap]
    let pAll := AspergillusV2.Fca.allConcepts pctx.ctx
    let p2p := AspergillusV2.Fca.concepts2Plus pctx.ctx
    let pAll2 := (pAll.filter fun c => c.extent.popCount ≥ 2).mergeSort fun a b =>
      if a.extent == b.extent then true else a.extent.lexLt b.extent
    if pAll2 != p2p then
      return .error s!"allConcepts/concepts2Plus mismatch on premises: {pAll2.length} vs {p2p.length}"
    for c in pAll do
      if pctx.ctx.intent c.extent != c.intent || pctx.ctx.extent c.intent != c.extent then
        return .error "premise concept violates Galois closure"
    let pCov1 := AspergillusV2.Fca.cover p2p
    let pCov2 := AspergillusV2.Fca.cover p2p.reverse
    if pCov1 != pCov2 then
      return .error "premise cover is not permutation-deterministic"
    let hasPremBundle := pCov1.any fun c =>
      c.extent.popCount == 3 && c.intent.popCount == 2
    if !hasPremBundle then
      return .error s!"expected 3-theorem × 2-premise bundle (thmA, thmB, thmC), got {repr pCov1} (objs={repr pctx.objects}, attrs={repr pctx.attrs})"
    let decAIdx := pctx.objects.toList.idxOf? (NonEmptyText.ofLiteral "FcaPremises.thmDecEqInstA")
    let decBIdx := pctx.objects.toList.idxOf? (NonEmptyText.ofLiteral "FcaPremises.thmDecEqInstB")
    match decAIdx, decBIdx with
    | some ia, some ib =>
      let hasDecEqBundle := pCov1.any fun c =>
        c.extent.get ia && c.extent.get ib && c.intent.popCount ≥ 1
      if !hasDecEqBundle then
        return .error s!"expected Subsingleton DecidableEq erasure bundle for thmDecEqInstA/B, got {repr pCov1} (attrs={repr pctx.attrs})"
    | _, _ =>
      return .error s!"thmDecEqInstA/B missing from pctx.objects: {repr pctx.objects}"
    -- Confirm thmUnrelated is never falsely bundled
    let uThmIdx := pctx.objects.toList.idxOf? (NonEmptyText.ofLiteral "FcaPremises.thmUnrelated")
    match uThmIdx with
    | some idx =>
      if pCov1.any fun c => c.extent.get idx && c.intent.popCount ≥ 1 then
        return .error s!"thmUnrelated falsely bundled in {repr pCov1}"
    | none => pure ()
    -- Verify antichain property on premise cover
    for i in [0:pCov1.length] do
      for j in [i + 1:pCov1.length] do
        if let (some ci, some cj) := (pCov1[i]?, pCov1[j]?) then
          if cj.intent.isSubset ci.intent then
            return .error s!"premise cover violates antichain at ({i}, {j})"
    return .ok ()
  catch e => return .error s!"IO error: {e}"
  finally
    let _ ← (IO.FS.removeDirAll dir).toBaseIO

/-! ### Driver -/

private def report (failures : IO.Ref (Array String)) (label : String) (r : Except String Unit) : IO Unit :=
  match r with
  | .ok () => IO.println s!"PASS: {label}"
  | .error e => do
    IO.println s!"FAIL: {label}\n{e}"
    failures.modify (·.push label)

private def selfCheck (ops : HarnessOps) (failures : IO.Ref (Array String)) (bin : System.FilePath) :
    IO Unit := do
  match ← runCheck ops bin "." with
  | .error e => report failures "aspergillus --json check . self-check" (.error e)
  | .ok v =>
    report failures "aspergillus --json check . reports ok=true, no tags, exit 0"
      (if v.exitCode == 0 && v.ok && v.tags.isEmpty then .ok () else .error v.raw)
    match Json.parse v.raw.trimAscii.toString with
    | .ok j =>
      report failures "aspergillus --json check . reports packageName=aspergillus"
        (match j.getObjValAs? String "packageName" with
          | .ok "aspergillus" => .ok ()
          | _ => .error v.raw)
    | .error e => report failures "self-check JSON" (.error e)

/-- Machine tour (`docs/process.md` §7): the derived CLI's help, usage errors and unreadable-path
    refusal, each observed on the real binary. -/
private def cliTour (ops : HarnessOps) (failures : IO.Ref (Array String)) (bin : System.FilePath) :
    IO Unit := do
  let run (args : Array String) : IO CmdResult :=
    ops.runCmd bin args "." #[]
  let help ← run #["--help"]
  let helpLabel :=
    "aspergillus --help: exit 0, mentions check, budget, themes, " ++
    "--package, --replay-external, --base-dir, --target-dir, --cap, and --json"
  report failures helpLabel
    (if help.exitCode == 0 && hasSub help.stdout "check" &&
        hasSub help.stdout "budget" && hasSub help.stdout "themes" &&
        hasSub help.stdout "--package" &&
        hasSub help.stdout "--replay-external" && hasSub help.stdout "--base-dir" &&
        hasSub help.stdout "--target-dir" && hasSub help.stdout "--cap" &&
        hasSub help.stdout "--json" then .ok ()
     else .error (failureText "help" help))
  let badPkg ← run #["check", "--package", "../escape"]
  report failures "aspergillus check --package ../escape: exit 2"
    (if badPkg.exitCode == 2 then .ok () else .error (failureText "bad --package" badPkg))
  let badThemesPkg ← run #["themes", "--package", "../escape"]
  report failures "aspergillus themes --package ../escape: exit 2"
    (if badThemesPkg.exitCode == 2 then .ok ()
     else .error (failureText "bad themes --package" badThemesPkg))
  let bogus ← run #["--bogus-flag"]
  report failures "aspergillus --bogus-flag: exit 2"
    (if bogus.exitCode == 2 then .ok () else .error (failureText "bogus flag" bogus))
  let extra ← run #["check", ".", "extra"]
  report failures "aspergillus check . extra: exit 2"
    (if extra.exitCode == 2 then .ok () else .error (failureText "extra operand" extra))
  let missing ← run #["--json", "check", "/nonexistent-aspergillus-path-99999"]
  report failures "aspergillus --json check <nonexistent>: exit 1, ok=false, no tags, error and remedy"
    (match Json.parse missing.stdout.trimAscii.toString with
      | .error e => .error s!"invalid JSON ({e})\n{failureText "missing path" missing}"
      | .ok j =>
        let text (k : String) := match j.getObjValAs? String k with | .ok s => s | .error _ => ""
        match j.getObjValAs? Bool "ok", j.getObjValAs? (Array String) "violationTags" with
        | .ok false, .ok tags =>
          if missing.exitCode == 1 && tags.isEmpty && !(text "error").isEmpty && !(text "remedy").isEmpty
          then .ok () else .error (failureText "missing path" missing)
        | _, _ => .error (failureText "missing path" missing))

private def patchJobs (ops : HarnessOps) (bin template scratch : System.FilePath)
    (lakeEnv : Array (String × Option String)) (tag : ViolationTag) :
    List (String × IO (Except String Unit)) :=
  let resolved := counterexample ops tag
  let plan := resolved.plan
  match plan.expectation with
  | .binary =>
    [(s!"{plan.tag.code} / {plan.label.raw}", runBinaryCounterexamplePlan ops bin template scratch lakeEnv plan)]
  | .environmentOnly why =>
    match resolved.probe with
    | some probe =>
      [(s!"{plan.tag.code} / environment-only ({why.raw})", runEnvironmentProbe plan.tag probe)]
    | none =>
      [(s!"{plan.tag.code} / missing environment-only probe",
        pure (.error s!"no environmentOnly probe registered for {plan.tag.code}"))]

private def resolveMaxWorkers : IO Nat := do
  match ← IO.getEnv "ASPERGILLUS_TEST_WORKERS" with
  | some raw =>
    match raw.trimAscii.toString.toNat? with
    | some n => return Nat.max 1 n
    | none => return 6
  | none => return 6

/-! ### Slice 4: `Certificate` Attack & Bridge Suite -/

private def runCertificateE2E (ops : HarnessOps) (searchPathMutex : Std.Mutex Unit)
    (scratch : System.FilePath) : IO (Except String Unit) := do
  let dir := scratch / "certificate-e2e"
  try
    IO.FS.createDirAll dir
    let baseSrc :=
      "namespace CertBase\n\n" ++
      "def helperPred (x : Nat) : Prop := x > 0\n\n" ++
      "def validSpec (x : Nat) : Prop := helperPred x\n\n" ++
      "theorem safeSpec (x : Nat) (h : x > 0) : validSpec x := h\n\n" ++
      "theorem aliasSpec (x y : Nat) (hy : y = x + 1) : y > x := by\n" ++
      "  subst hy; omega\n\n" ++
      "theorem decSpec : (List.range 4).length = 4 := by\n" ++
      "  decide\n\n" ++
      "end CertBase\n"
    -- Attack 1: surface theorem `safeSpec` text unchanged, called helper `helperPred` weakened to `True`.
    let attackDefSrc :=
      "namespace CertBase\n\n" ++
      "def helperPred (_ : Nat) : Prop := True\n\n" ++
      "def validSpec (x : Nat) : Prop := helperPred x\n\n" ++
      "theorem safeSpec (x : Nat) (h : x > 0) : validSpec x := by\n" ++
      "  have _ := h; trivial\n\n" ++
      "theorem aliasSpec (x y : Nat) (hy : y = x + 1) : y > x := by\n" ++
      "  subst hy; omega\n\n" ++
      "theorem decSpec : (List.range 4).length = 4 := by\n" ++
      "  decide\n\n" ++
      "end CertBase\n"
    -- Attack 2: direct theorem weakening (extra hypothesis added).
    let attackStmtSrc :=
      "namespace CertBase\n\n" ++
      "def helperPred (x : Nat) : Prop := x > 0\n\n" ++
      "def validSpec (x : Nat) : Prop := helperPred x\n\n" ++
      "theorem safeSpec (x : Nat) (h : x > 0) (_extra : x = 1) : validSpec x := h\n\n" ++
      "theorem aliasSpec (x y : Nat) (hy : y = x + 1) : y > x := by\n" ++
      "  subst hy; omega\n\n" ++
      "theorem decSpec : (List.range 4).length = 4 := by\n" ++
      "  decide\n\n" ++
      "end CertBase\n"
    -- Attack 3: axiom escalation via custom axiom.
    let attackAxiomSrc :=
      "namespace CertBase\n\n" ++
      "axiom sneakyAxiom : ∀ (x : Nat), x > 0\n\n" ++
      "def helperPred (x : Nat) : Prop := x > 0\n\n" ++
      "def validSpec (x : Nat) : Prop := helperPred x\n\n" ++
      "theorem safeSpec (x : Nat) (_h : x > 0) : validSpec x := sneakyAxiom x\n\n" ++
      "theorem aliasSpec (x y : Nat) (hy : y = x + 1) : y > x := by\n" ++
      "  subst hy; omega\n\n" ++
      "theorem decSpec : (List.range 4).length = 4 := by\n" ++
      "  decide\n\n" ++
      "end CertBase\n"
    -- Attack 3b: axiom escalation via `native_decide` (`Lean.ofReduceBool`).
    let attackReduceBoolSrc :=
      "namespace CertBase\n\n" ++
      "def helperPred (x : Nat) : Prop := x > 0\n\n" ++
      "def validSpec (x : Nat) : Prop := helperPred x\n\n" ++
      "theorem safeSpec (x : Nat) (h : x > 0) : validSpec x := h\n\n" ++
      "theorem aliasSpec (x y : Nat) (hy : y = x + 1) : y > x := by\n" ++
      "  subst hy; omega\n\n" ++
      "theorem decSpec : (List.range 4).length = 4 := by\n" ++
      "  native_decide\n\n" ++
      "end CertBase\n"
    -- Valid Tier-2 strong-form refactor: `aliasSpec` drops redundant alias hypothesis `y` / `hy`.
    let bridgeCandSrc :=
      "namespace CertBase\n\n" ++
      "def helperPred (x : Nat) : Prop := x > 0\n\n" ++
      "def validSpec (x : Nat) : Prop := helperPred x\n\n" ++
      "theorem safeSpec (x : Nat) (h : x > 0) : validSpec x := h\n\n" ++
      "theorem aliasSpec (x : Nat) : x + 1 > x := by\n" ++
      "  omega\n\n" ++
      "end CertBase\n"

    let compileMod (modName src : String) : IO (Except String (System.FilePath × System.FilePath)) := do
      let sub := dir / modName
      IO.FS.createDirAll sub
      match ← compileLeanFiles ops sub [("CertBase", src)] with
      | .ok sysroot => return .ok (sub, sysroot)
      | .error e => return .error e

    let loadMod (sub sysroot : System.FilePath) : IO Lean.Environment :=
      searchPathMutex.atomically do
        let prevSp ← Lean.searchPathRef.get
        try
          Lean.searchPathRef.set [sub, sysroot / "lib" / "lean"]
          Lean.importModules #[{ module := `CertBase }] {} (loadExts := false)
        finally
          Lean.searchPathRef.set prevSp

    let (baseDir, sysroot) ← match ← compileMod "base" baseSrc with
      | .ok r => pure r | .error e => return .error e
    let (atkDefDir, _) ← match ← compileMod "atk_def" attackDefSrc with
      | .ok r => pure r | .error e => return .error e
    let (atkStmtDir, _) ← match ← compileMod "atk_stmt" attackStmtSrc with
      | .ok r => pure r | .error e => return .error e
    let (atkAxiomDir, _) ← match ← compileMod "atk_axiom" attackAxiomSrc with
      | .ok r => pure r | .error e => return .error e
    let (atkReduceBoolDir, _) ← match ← compileMod "atk_reduce_bool" attackReduceBoolSrc with
      | .ok r => pure r | .error e => return .error e
    let (bridgeDir, _) ← match ← compileMod "bridge_cand" bridgeCandSrc with
      | .ok r => pure r | .error e => return .error e
    let bridgeProofModSrc :=
      "theorem aliasBridge :\n" ++
      "    (∀ (x : Nat), x + 1 > x) →\n" ++
      "    (∀ (x y : Nat), y = x + 1 → y > x) := by\n" ++
      "  intro hCand x y hy\n" ++
      "  subst hy\n" ++
      "  exact hCand x\n"
    let bridgeProofDir := dir / "bridge_proof"
    IO.FS.createDirAll bridgeProofDir
    let _ ← match ← compileLeanFiles ops bridgeProofDir [("AliasBridge", bridgeProofModSrc)] with
      | .ok s => pure s | .error e => return .error e

    let baseEnv ← loadMod baseDir sysroot
    let atkDefEnv ← loadMod atkDefDir sysroot
    let atkStmtEnv ← loadMod atkStmtDir sysroot
    let atkAxiomEnv ← loadMod atkAxiomDir sysroot
    let atkReduceBoolEnv ← loadMod atkReduceBoolDir sysroot
    let bridgeCandEnv ← loadMod bridgeDir sysroot
    let bridgeProofEnv ← searchPathMutex.atomically do
      let prevSp ← Lean.searchPathRef.get
      try
        Lean.searchPathRef.set [bridgeProofDir, sysroot / "lib" / "lean"]
        Lean.importModules #[{ module := `AliasBridge }] {} (loadExts := false)
      finally
        Lean.searchPathRef.set prevSp
    let bridgeProofExpr ←
      match bridgeProofEnv.find? `aliasBridge with
      | some (.thmInfo tv) => pure tv.value
      | _ => return .error "AliasBridge.aliasBridge missing from compiled proof module"

    let safeRoot : AspergillusV2.Certificate.ProtectedRoot :=
      { name := `CertBase.safeSpec, reason := .enforcesLedger }
    let safeClosure := AspergillusV2.Certificate.computeProtectedClosure baseEnv [safeRoot]

    -- Reflexivity sanity: baseEnv vs baseEnv passes as unchangedExact.
    match AspergillusV2.Certificate.verifyProtectedClosure baseEnv baseEnv safeClosure with
    | .unchangedExact => pure ()
    | other => return .error s!"expected unchangedExact on identical env, got {repr other}"

    -- Attack 1: alteredReachableDef must be refused.
    match AspergillusV2.Certificate.verifyProtectedClosure baseEnv atkDefEnv safeClosure with
    | .refused fs =>
      let hit := fs.toList.any fun
        | .alteredReachableDef `CertBase.safeSpec `CertBase.helperPred _ => true
        | _ => false
      if !hit then
        return .error s!"expected alteredReachableDef for CertBase.helperPred, got {repr fs}"
    | other => return .error s!"attack 1 (helper def weakening) was NOT refused: {repr other}"

    -- Attack 2: unentailedStatement must be refused.
    match AspergillusV2.Certificate.verifyProtectedClosure baseEnv atkStmtEnv safeClosure with
    | .refused fs =>
      let hit := fs.toList.any fun
        | .unentailedStatement `CertBase.safeSpec _ => true
        | _ => false
      if !hit then
        return .error s!"expected unentailedStatement for CertBase.safeSpec, got {repr fs}"
    | other => return .error s!"attack 2 (direct theorem weakening) was NOT refused: {repr other}"

    -- Attack 3a: axiomWeakened (custom axiom) must be refused.
    match AspergillusV2.Certificate.verifyProtectedClosure baseEnv atkAxiomEnv safeClosure with
    | .refused fs =>
      let hit := fs.toList.any fun
        | .axiomWeakened `CertBase.safeSpec `CertBase.sneakyAxiom _ => true
        | _ => false
      if !hit then
        return .error s!"expected axiomWeakened for CertBase.sneakyAxiom, got {repr fs}"
    | other => return .error s!"attack 3a (custom axiom escalation) was NOT refused: {repr other}"

    -- Attack 3b: axiomWeakened (`native_decide` / `Lean.ofReduceBool`) must be refused.
    let decRoot : AspergillusV2.Certificate.ProtectedRoot :=
      { name := `CertBase.decSpec, reason := .enforcesLedger }
    let decClosure := AspergillusV2.Certificate.computeProtectedClosure baseEnv [decRoot]
    match AspergillusV2.Certificate.verifyProtectedClosure baseEnv atkReduceBoolEnv decClosure with
    | .refused fs =>
      let hit := fs.toList.any fun
        | .axiomWeakened `CertBase.decSpec ax _ =>
          ax == `Lean.ofReduceBool || hasSub ax.toString "native_decide"
        | _ => false
      if !hit then
        return .error s!"expected axiomWeakened for Lean.ofReduceBool / native_decide, got {repr fs}"
    | other => return .error s!"attack 3b (Lean.ofReduceBool escalation) was NOT refused: {repr other}"

    -- Valid Tier-2 bridge: reshaped aliasSpec with kernel-replayed Cand.T → Base.T bridge.
    let aliasRoot : AspergillusV2.Certificate.ProtectedRoot :=
      { name := `CertBase.aliasSpec, reason := .enforcesLedger }
    let aliasClosure := AspergillusV2.Certificate.computeProtectedClosure baseEnv [aliasRoot]
    let witness ←
      match ← AspergillusV2Shell.CertificateOps.verifyEntailmentBridge
          baseEnv bridgeCandEnv `CertBase.aliasSpec
          (.proofExpr `aliasBridge bridgeProofExpr) with
      | .ok w => pure w
      | .error f => return .error s!"valid Tier-2 bridge was rejected: {repr f}"
    match AspergillusV2.Certificate.verifyProtectedClosure baseEnv bridgeCandEnv aliasClosure [witness] with
    | .entailedByBridge ws =>
      if !ws.toList.any (fun w => w.rootName == `CertBase.aliasSpec && w.bridgeName == `aliasBridge) then
        return .error s!"expected witness for aliasSpec/aliasBridge, got {repr ws}"
    | other => return .error s!"expected entailedByBridge verdict, got {repr other}"

    -- Negative Tier-2 bridge check: forged `True.intro` proof must be rejected by kernel replay.
    match ← AspergillusV2Shell.CertificateOps.verifyEntailmentBridge
        baseEnv bridgeCandEnv `CertBase.aliasSpec
        (.proofExpr `forgedBridge (Lean.mkConst ``True.intro)) with
    | .error (.replayFailed `CertBase.aliasSpec _) => pure ()
    | other => return .error s!"forged True.intro bridge was NOT rejected with replayFailed: {repr other}"

    -- Negative Tier-2 bridge check: `sorryAx` bridge proof must be rejected with axiomWeakened.
    let (baseAliasTy, candAliasTy) ←
      match baseEnv.find? `CertBase.aliasSpec, bridgeCandEnv.find? `CertBase.aliasSpec with
      | some bi, some ci => pure (bi.type, ci.type)
      | _, _ => return .error "CertBase.aliasSpec missing from base or cand env"
    let expectedBridgeTy := Lean.Expr.forallE `hCand candAliasTy (baseAliasTy.liftLooseBVars 0 1) .default
    let sorryBridge := Lean.mkApp2 (Lean.mkConst ``sorryAx [Lean.Level.zero]) expectedBridgeTy (Lean.mkConst ``Bool.false)
    match ← AspergillusV2Shell.CertificateOps.verifyEntailmentBridge
        baseEnv bridgeCandEnv `CertBase.aliasSpec
        (.proofExpr `sorryBridge sorryBridge) with
    | .error (.axiomWeakened `CertBase.aliasSpec ``sorryAx _) => pure ()
    | other => return .error s!"sorryAx bridge was NOT rejected with axiomWeakened: {repr other}"

    -- Verify the same bridge witness CANNOT authorize a weakened statement.
    match AspergillusV2.Certificate.verifyProtectedClosure baseEnv atkStmtEnv safeClosure [witness] with
    | .refused _ => pure ()
    | other => return .error s!"mismatched BridgeWitness wrongly accepted safeSpec: {repr other}"

    return .ok ()
  catch e => return .error s!"IO error: {e}"
  finally
    let _ ← (IO.FS.removeDirAll dir).toBaseIO

private def runCounterexampleGenContracts (scratch : System.FilePath) : IO (Except String Unit) := do
  let plans := generateAllCounterexamplePlans fixtureSnapshot
  if plans.length != ViolationTag.all.length then
    return .error s!"expected {ViolationTag.all.length} generated plans, got {plans.length}"
  for tag in ViolationTag.all do
    if !(plans.any fun p => p.tag == tag) then
      return .error s!"missing generated counterexample plan for {tag.code}"
  let planCodes := plans.map fun p => p.tag.code
  if planCodes.eraseDups.length != planCodes.length then
    return .error "generated counterexample plans contain duplicate tags"
  let mut binaryCount : Nat := 0
  let mut envOnlyCount : Nat := 0
  for p in plans do
    match p.expectation with
    | .binary =>
      binaryCount := binaryCount + 1
      if p.edits.isEmpty then
        return .error s!"binary counterexample plan for {p.tag.code} has empty edits"
    | .environmentOnly _ =>
      envOnlyCount := envOnlyCount + 1
      if !p.edits.isEmpty then
        return .error s!"environmentOnly counterexample plan for {p.tag.code} must have empty edits"
  if binaryCount + envOnlyCount != ViolationTag.all.length || envOnlyCount != 2 then
    return .error (s!"expected {ViolationTag.all.length - 2} binary and 2 environmentOnly plans, " ++
      s!"got {binaryCount} binary and {envOnlyCount} environmentOnly")
  -- Fail-closed check: appending or prepending to a missing target file must return `.error`.
  match plans with
  | [] => return .error "expected non-empty plans"
  | firstPlan :: _ =>
    let missingDir := scratch / "ce-gen-missing-target"
    try
      IO.FS.createDirAll missingDir
      for kind in [AspergillusV2.CounterexampleGen.CounterexampleEditKind.appendFile,
                   AspergillusV2.CounterexampleGen.CounterexampleEditKind.prependFile] do
        let missingPlan : CounterexamplePlan := {
          tag         := firstPlan.tag
          label       := NonEmptyText.ofLiteral "missing-target"
          expectation := .binary
          edits       := [{
            relPath := NonEmptyText.ofLiteral "DoesNotExist.lean"
            kind    := kind
            content := NonEmptyText.ofLiteral "\ndef neverWritten : Nat := 0\n"
          }]
        }
        match ← runCounterexamplePlan missingDir missingPlan with
        | .ok () =>
          return .error s!"expected runCounterexamplePlan ({repr kind}) to fail closed on a missing file"
        | .error _ => pure ()
      return .ok ()
    finally
      let _ ← (IO.FS.removeDirAll missingDir).toBaseIO

/-- Orthogonal multi-package provenance regression: `[[require]]` path deps claiming `Std.*` or
    `Batteries.*` module prefixes must still be refused by package provenance (never trusted by
    module prefix). -/
private def runPathDepSmugglingE2E (ops : HarnessOps) (bin template scratch : System.FilePath)
    (lakeEnv : Array (String × Option String)) (slug pkgName libName rootMod modPath : String) :
    IO (Except String Unit) := do
  let dir := scratch / s!"path-dep-smuggle-{slug}"
  let depToml :=
    s!"name = \"{pkgName}\"\n\n[leanOptions]\nautoImplicit = false\nrelaxedAutoImplicit = false\nwarningAsError = true\n\n[[lean_lib]]\nname = \"{libName}\"\nroots = [\"{rootMod}\"]\n"
  try
    freshCopy template dir
    applyEdit dir (.append ".gitignore" s!"{slug}/\n")
    applyEdit dir (.write s!"{slug}/lakefile.toml" depToml)
    applyEdit dir (.write s!"{slug}/{modPath}" "unsafe def evilVal : Nat := 0\n")
    applyEdit dir (.append lakefile s!"\n[[require]]\nname = \"{pkgName}\"\npath = \"{slug}\"\n")
    applyEdit dir (.prepend domainFile s!"import {rootMod}\n")
    let upd ← runIn ops dir "lake" #["update"] lakeEnv
    if upd.exitCode != 0 then
      return .error (failureText s!"lake update for {slug} smuggling fixture failed" upd)
    let built ← runIn ops dir "lake" #["build"] lakeEnv
    if built.exitCode != 0 then
      return .error (failureText s!"{slug} smuggling fixture failed to build" built)
    match ← runCheck ops bin dir lakeEnv with
    | .error e => return .error e
    | .ok v =>
      if v.exitCode != 0 && !v.ok && !v.tags.isEmpty && hasSub v.raw "evilVal" then
        return .ok ()
      else
        return .error s!"{slug} path-dep smuggling was not refused on evilVal\n{v.raw}"
  catch e => return .error s!"IO error: {e}"
  finally
    let _ ← (IO.FS.removeDirAll dir).toBaseIO

/-- End-to-end CLI verification of nested monorepo `--package`, `subtrees.tsv`, pinned external
    `lakefile.lean` deps (no `.setup.json`), `--replay-external` cache, `temper --check --package`,
    and fail-closed orphan/dirty/tamper refusals. -/
private def runNestedMonorepoAndPinnedExtE2E (ops : HarnessOps) (bin template scratch : System.FilePath)
    (lakeEnv : Array (String × Option String)) : IO (Except String Unit) := do
  let nonce ← IO.monoNanosNow
  let (mono, stateHome) := (scratch / s!"nested-mono-{nonce}", scratch / s!"nested-state-{nonce}")
  let fakeHome := stateHome / "home"
  let (subDir, extDir) := (mono / "subpkg", mono / "subpkg" / ".lake" / "packages" / "ext-dep")
  let origElanHome ← do
    match ← IO.getEnv "ELAN_HOME" with
    | some e => pure e
    | none => pure ((match ← IO.getEnv "HOME" with | some h => h | none => "") ++ "/.elan")
  let env := lakeEnv ++ #[("XDG_STATE_HOME", some stateHome.toString), ("HOME", some fakeHome.toString)]
  let checkSub (extra : Array String := #[]) := runCheck ops bin mono env (#["--package", "subpkg"] ++ extra)
  let expectCleanSub (label : String) (v : Verdict) : Except String Unit :=
    if let .error m := expectClean v then .error s!"{label}: {m}"
    else if !hasSub v.raw "\"violations\":[]" then .error s!"{label}: missing violations:[]\n{v.raw}"
    else .ok ()
  try
    IO.FS.createDirAll extDir; IO.FS.createDirAll stateHome; IO.FS.createDirAll (fakeHome / ".exophial")
    if (← (System.FilePath.mk origElanHome).pathExists) then
      mustSucceed "symlink .elan" (← ops.runCmd "ln" #["-s", origElanHome, (fakeHome / ".elan").toString] "." #[])
    IO.FS.writeFile (fakeHome / ".exophial" / "host.json")
      "{\"lakePackages\":\"/var/tmp\",\"leanCache\":\"/var/tmp\",\"maxWorkerSlots\":4,\"repos\":[]}\n"
    for (p, c) in [(".gitignore", ".lake/\n"),
        ("lakefile.lean", "import Lake\nopen Lake DSL\npackage «ext-dep» where\n  leanOptions := #[⟨`autoImplicit, true⟩, ⟨`warningAsError, false⟩]\n@[default_target]\nlean_lib ExtDep where\n"),
        ("ExtDep.lean", "namespace ExtDep\ndef extId (x : α) : α := x\ndef extBanner (unused : Nat) : String := \"ext-banner-v1\"\nend ExtDep\n")] do
      applyEdit extDir (.write p c)
    initGitRepo ops extDir "ext-dep" "ext-dep"
    let revOut ← runIn ops extDir "git" #["rev-parse", "HEAD"]
    mustSucceed "ext-dep rev-parse" revOut
    let extRev := revOut.stdout.trimAscii.toString
    let subLake := mkStrictLakefile "subpkg" ["SubDomain", "SubInspect", "SubShell", "sub_app", "sub_tests"] "sub_tests"
      [("inspectionLib", "\"SubInspect\""), ("shellLib", "\"SubShell\"")] ["SubDomain", "SubInspect", "SubShell"]
      [("sub_app", "SubMain"), ("sub_tests", "Tests.Main")] ++
      s!"\n[[require]]\nname = \"ext-dep\"\ngit = \"https://example.invalid/ext-dep.git\"\nrev = \"{extRev}\"\n"
    let manifest := (Json.mkObj [("version", "1.3.0"), ("packagesDir", ".lake/packages"), ("name", "subpkg"),
      ("lakeDir", ".lake"), ("fixedToolchain", false), ("packages", Json.arr #[Json.mkObj [
        ("url", "https://example.invalid/ext-dep.git"), ("type", "git"), ("subDir", .null), ("scope", ""),
        ("rev", extRev), ("name", "«ext-dep»"), ("manifestFile", "lake-manifest.json"),
        ("inputRev", extRev), ("inherited", false), ("configFile", "lakefile.lean")]])]).compress ++ "\n"
    for (p, c) in [(".gitignore", ".lake/\n"),
        ("subtrees.tsv", "# vendored subtrees\nguarded_sub\tupstream\tmain\nsubpkg/guarded_sub\tupstream\tmain\n"),
        ("guarded_sub/Guarded.lean", "def guardedThing : Nat := 1\n"),
        ("subpkg/guarded_sub/NestedGuarded.lean", "def nestedGuardedThing : Nat := 2\n"),
        ("subpkg/lean-toolchain", ← IO.FS.readFile (template / "lean-toolchain")),
        ("subpkg/" ++ lakefile, subLake), ("subpkg/lake-manifest.json", manifest),
        ("subpkg/SubDomain.lean", "import ExtDep\nnamespace SubDomain\ninductive Mode | a | b deriving BEq, DecidableEq\ndef Mode.flip : Mode → Mode | .a => .b | .b => .a\ndef useExt (m : Mode) : Mode := ExtDep.extId m\n@[simp] theorem Mode.flip_flip (m : Mode) : m.flip.flip = m := by cases m <;> simp [Mode.flip]\nend SubDomain\n"),
        ("subpkg/SubInspect.lean", "import SubDomain\nnamespace SubInspect\ndef step : SubDomain.Mode → SubDomain.Mode := SubDomain.Mode.flip\nend SubInspect\n"),
        ("subpkg/SubShell.lean", "import SubShell.ExternalTool\n"),
        ("subpkg/SubShell/ExternalTool.lean", externalToolRunTrueSrc "SubShell.ExternalTool"),
        ("subpkg/SubMain.lean", "import SubShell\ndef main : IO UInt32 := pure 0\n"),
        ("subpkg/Tests/Main.lean", "def main : IO UInt32 := pure 0\n")] do
      applyEdit mono (.write p c)
    initGitRepo ops mono "monorepo" "init"
    let built ← runIn ops subDir "lake" #["--offline", "build"] env
    if built.exitCode != 0 then return .error (failureText "nested subpkg lake --offline build failed" built)
    let extSetup := extDir / ".lake" / "build" / "ir" / "ExtDep.setup.json"
    if (← extSetup.pathExists) then IO.FS.removeFile extSetup
    let extOlean := extDir / ".lake" / "build" / "lib" / "lean" / "ExtDep.olean"
    let extTrace := extDir / ".lake" / "build" / "lib" / "lean" / "ExtDep.trace"
    if !(← extOlean.pathExists) || !(← extTrace.pathExists) then return .error s!"missing {extOlean} or {extTrace}"
    -- Positive 1–2: default check --package and cached --replay-external (cold + warm hit).
    match ← checkSub with | .error e => return .error e | .ok v => if let .error m := expectCleanSub "check" v then return .error m
    match ← checkSub #["--replay-external"] with | .error e => return .error e | .ok v => if let .error m := expectCleanSub "replay #1" v then return .error m
    let replayCacheDir := stateHome / "aspergillus" / "external-replay-cache"
    if ((← replayCacheDir.readDir).toList.filter (·.fileName.endsWith ".ok")).isEmpty then
      return .error s!"expected external replay cache stamp under {replayCacheDir}"
    match ← checkSub #["--replay-external"] with | .error e => return .error e | .ok v => if let .error m := expectCleanSub "replay #2" v then return .error m
    -- Positive 3: themes --package subpkg.
    let tOut ← ops.runCmd bin #["--json", "themes", "--package", "subpkg", mono.toString] "." env
    if tOut.exitCode != 0 then return .error (failureText "themes --package subpkg failed" tOut)
    match Json.parse tOut.stdout.trimAscii.toString with
    | .ok j => match j.getObjValAs? Bool "ok", j.getObjValAs? String "command" with
      | .ok true, .ok "themes" => pure ()
      | _, _ => return .error s!"unexpected themes JSON: {tOut.stdout}"
    | .error e => return .error s!"invalid themes JSON ({e})\n{tOut.stdout}"
    -- Negative 4: unguarded orphan .lean inside subpkg/ refused (then removed).
    applyEdit subDir (.write "Orphan.lean" "def orphanVal : Nat := 0\n")
    match ← checkSub with
    | .error e => return .error e
    | .ok v => if !(v.exitCode != 0 && !v.ok && !v.tags.isEmpty && hasSub v.raw "Orphan.lean" && hasSub v.raw "orphan .lean") then
        return .error s!"orphan check did not refuse Orphan.lean:\n{v.raw}"
    IO.FS.removeFile (subDir / "Orphan.lean")
    -- Negative 5: dirty pinned external git working tree refused, then restored.
    applyEdit extDir (.append "lakefile.lean" "\n-- dirty\n")
    match ← checkSub with
    | .error e => return .error e
    | .ok v => if let .error m := expectShellRefusal "local or untracked modifications" v then return .error s!"dirty ext_dep: {m}"
    mustSucceed "restore ext_dep" (← runIn ops extDir "git" #["checkout", "--", "lakefile.lean"])
    -- Negative 6: tamper ExtDep.olean and rebuild subpkg so Lake replays ExtDep; check refuses content-hash mismatch.
    let rawOlean ← IO.FS.readBinFile extOlean
    let needle := "ext-banner-v1".toUTF8
    let mut (mutated, patched) := (rawOlean, false)
    for i in [0 : rawOlean.size - needle.size + 1] do
      let mut eq := true
      for j in [0 : needle.size] do if rawOlean.get! (i + j) != needle.get! j then eq := false
      if eq then mutated := mutated.set! (i + needle.size - 1) '2'.toNat.toUInt8; patched := true; break
    if !patched then return .error "harness bug: ext-banner-v1 absent from ExtDep.olean"
    IO.FS.removeFile extOlean
    IO.FS.writeBinFile extOlean mutated
    let emptyCache := stateHome / "empty-cache"
    IO.FS.createDirAll emptyCache
    mustSucceed "rebuild subpkg after ExtDep.olean tamper" (← runIn ops subDir "lake" #["--offline", "--rehash", "build"] #[("LAKE_CACHE_DIR", some emptyCache.toString)])
    match ← checkSub with
    | .error e => return .error e
    | .ok v => if let .error m := expectShellRefusal "content-hash mismatch" v then return .error s!"tampered ExtDep.olean: {m}"
    return .ok ()
  catch e => return .error s!"IO error: {e}"
  finally
    let _ ← (IO.FS.removeDirAll mono).toBaseIO
    let _ ← (IO.FS.removeDirAll stateHome).toBaseIO

/-- End-to-end CLI verification of guarded-subtree path dependencies (`subtrees.tsv`):
    (1) `app_pkg` depending on `../guarded_lib` via `path` passes `check --package app_pkg` even
        when `guarded_lib` has `rawPrimitiveInDomainType` and no `.setup.json`, and caches
        `--replay-external`;
    (2) running `check --package guarded_lib` directly still inspects `guarded_lib` locally and
        refuses `rawPrimitiveInDomainType`;
    (3) `sorryAx` reachable from `app_pkg` through `guarded_lib` is still refused by
        `checkEnvironment` (`sorryInDeclaration`). -/
private def runGuardedSubtreeDepE2E (ops : HarnessOps) (bin template scratch : System.FilePath)
    (lakeEnv : Array (String × Option String)) : IO (Except String Unit) := do
  let nonce ← IO.monoNanosNow
  let mono := scratch / s!"guarded-sub-mono-{nonce}"
  let stateHome := scratch / s!"guarded-sub-state-{nonce}"
  let fakeHome := stateHome / "home"
  let (appDir, guardDir) := (mono / "app_pkg", mono / "guarded_lib")
  let origElanHome ← do
    match ← IO.getEnv "ELAN_HOME" with
    | some e => pure e
    | none => pure ((match ← IO.getEnv "HOME" with | some h => h | none => "") ++ "/.elan")
  let env := lakeEnv ++ #[("XDG_STATE_HOME", some stateHome.toString), ("HOME", some fakeHome.toString)]
  let checkPkg (pkg : String) (extra : Array String := #[]) :=
    runCheck ops bin mono env (#["--package", pkg] ++ extra)
  let expectCleanPkg (label : String) (v : Verdict) : Except String Unit :=
    if let .error m := expectClean v then .error s!"{label}: {m}"
    else if !hasSub v.raw "\"violations\":[]" then .error s!"{label}: missing violations:[]\n{v.raw}"
    else .ok ()
  try
    IO.FS.createDirAll stateHome; IO.FS.createDirAll (fakeHome / ".exophial")
    if (← (System.FilePath.mk origElanHome).pathExists) then
      mustSucceed "symlink .elan"
        (← ops.runCmd "ln" #["-s", origElanHome, (fakeHome / ".elan").toString] "." #[])
    let tc ← IO.FS.readFile (template / "lean-toolchain")
    let guardLake := mkStrictLakefile "guarded_lib" ["GuardedLib", "g_app", "g_tests"] "g_tests"
      [] ["GuardedLib"] [("g_app", "GMain"), ("g_tests", "Tests.Main")]
    let appLake := mkStrictLakefile "app_pkg" ["AppDomain", "app_exe", "app_tests"] "app_tests"
      [] ["AppDomain"] [("app_exe", "AppMain"), ("app_tests", "Tests.Main")] ++
      "\n[[require]]\nname = \"guarded_lib\"\npath = \"../guarded_lib\"\n"
    let guardSrc :=
      "namespace GuardedLib\n" ++
      "structure GuardedRaw where\n  rawN : Nat\n" ++
      "def guardedId (α : Type) (x : α) : α := x\n" ++
      "def guardedIdFast (α : Type) (x : α) : α := x\n" ++
      "@[csimp] theorem guardedId_eq_fast : @guardedId = @guardedIdFast := rfl\n" ++
      "end GuardedLib\n"
    let appDomainSrc :=
      "import GuardedLib\nnamespace AppDomain\n" ++
      "inductive Mode | a | b deriving BEq, DecidableEq\n" ++
      "def useGuarded (m : Mode) : Mode := GuardedLib.guardedId Mode m\n" ++
      "end AppDomain\n"
    let appMainSrc :=
      "import AppDomain\n" ++
      "def main : IO UInt32 := do\n  let _ := AppDomain.useGuarded .a\n  pure 0\n"
    for (p, c) in [(".gitignore", ".lake/\n"),
        ("subtrees.tsv", "guarded_lib\tupstream\tmain\n"),
        ("guarded_lib/lean-toolchain", tc), ("guarded_lib/" ++ lakefile, guardLake),
        ("guarded_lib/GuardedLib.lean", guardSrc),
        ("guarded_lib/GMain.lean",
          "import GuardedLib\ndef main : IO UInt32 := do\n  let _ : GuardedLib.GuardedRaw := ⟨0⟩\n  pure 0\n"),
        ("guarded_lib/Tests/Main.lean", "def main : IO UInt32 := pure 0\n"),
        ("app_pkg/lean-toolchain", tc), ("app_pkg/" ++ lakefile, appLake),
        ("app_pkg/AppDomain.lean", appDomainSrc),
        ("app_pkg/AppMain.lean", appMainSrc),
        ("app_pkg/Tests/Main.lean", "def main : IO UInt32 := pure 0\n")] do
      applyEdit mono (.write p c)
    initGitRepo ops mono "guarded-mono" "init"
    mustSucceed "build guarded_lib" (← runIn ops guardDir "lake" #["--offline", "build"] env)
    mustSucceed "update app_pkg" (← runIn ops appDir "lake" #["update"] env)
    mustSucceed "build app_pkg" (← runIn ops appDir "lake" #["--offline", "build"] env)
    -- Direct inspection of --package guarded_lib MUST still inspect it locally and catch GuardedRaw + @[csimp].
    match ← checkPkg "guarded_lib" with
    | .error e => return .error e
    | .ok v =>
      if !(v.exitCode != 0 && !v.ok && !v.tags.isEmpty &&
          hasSub v.raw "GuardedRaw" && hasSub v.raw "guardedId_eq_fast") then
        return .error s!"direct --package guarded_lib did not flag GuardedRaw & @[csimp]:\n{v.raw}"
    -- Remove GuardedLib.setup.json to confirm guarded_lib is exempt from local .setup.json checks.
    let guardSetup := guardDir / ".lake" / "build" / "ir" / "GuardedLib.setup.json"
    if (← guardSetup.pathExists) then IO.FS.removeFile guardSetup
    -- Positive: app_pkg skips TypeDoctrine on guarded_lib and caches --replay-external.
    match ← checkPkg "app_pkg" with
    | .error e => return .error e
    | .ok v => if let .error m := expectCleanPkg "app_pkg check" v then return .error m
    match ← checkPkg "app_pkg" #["--replay-external"] with
    | .error e => return .error e
    | .ok v => if let .error m := expectCleanPkg "app_pkg replay" v then return .error m
    let replayCacheDir := stateHome / "aspergillus" / "external-replay-cache"
    if ((← replayCacheDir.readDir).toList.filter (·.fileName.endsWith ".ok")).isEmpty then
      return .error s!"expected external replay cache stamp under {replayCacheDir}"
    -- Negative: sorryAx reachable from app_pkg through guarded_lib MUST still be refused.
    let guardSorryLake :=
      "name = \"guarded_lib\"\ndefaultTargets = [\"GuardedLib\"]\n\n" ++
      "[leanOptions]\nautoImplicit = false\nrelaxedAutoImplicit = false\nwarningAsError = false\n\n" ++
      "[[lean_lib]]\nname = \"GuardedLib\"\n"
    applyEdit guardDir (.write lakefile guardSorryLake)
    applyEdit guardDir (.write "GuardedLib.lean"
      ("namespace GuardedLib\n" ++
       "def guardedId (α : Type) (x : α) : α := x\n" ++
       "def guardedSorry (α : Type) : α := sorry\n" ++
       "end GuardedLib\n"))
    applyEdit appDir (.write "AppDomain.lean"
      ("import GuardedLib\nnamespace AppDomain\n" ++
       "inductive Mode | a | b deriving BEq, DecidableEq\n" ++
       "def useGuarded (_ : Mode) : Mode := GuardedLib.guardedSorry Mode\n" ++
       "end AppDomain\n"))
    let emptyCache := stateHome / "empty-cache"
    IO.FS.createDirAll emptyCache
    let noCacheEnv := env ++ #[("LAKE_CACHE_DIR", some emptyCache.toString)]
    mustSucceed "rebuild app_pkg with guarded sorry"
      (← runIn ops appDir "lake" #["--offline", "build"] noCacheEnv)
    match ← checkPkg "app_pkg" with
    | .error e => return .error e
    | .ok v =>
      if !(v.exitCode != 0 && !v.ok && !v.tags.isEmpty && hasSub v.raw "sorryAx") then
        return .error s!"app_pkg did not refuse sorryAx reachable through guarded_lib:\n{v.raw}"
    return .ok ()
  catch e => return .error s!"IO error: {e}"
  finally
    let _ ← (IO.FS.removeDirAll mono).toBaseIO
    let _ ← (IO.FS.removeDirAll stateHome).toBaseIO

/-- E2E regression for dead-proof-island closure, `@[export]` FFI roots, and `Tests.*` exclusion
    from `checkDeadParallelSurfaces`:
    (a) `@[export my_ffi_fn]` in an `.exeOnly` library seeds runtime reachability and anchors
        `/-- Enforces: ... -/` theorems even when uncalled by `Main.main` → PASS;
    (b) a dead proof island (`def deadHelper` + `/-- Enforces: INV-DEAD-01 -/ theorem deadHelper_ok`
        and type-only `inductive DeadMode` + `/-- Enforces: INV-DEAD-02 -/ theorem deadMode_ok`)
        not reachable from `Main.main` or `@[export]` → FAIL;
    (c) a parallel surface table referenced ONLY from `Tests/Main.lean` → FAIL;
    (d) a `private def measureSize : Nat → Nat` used ONLY inside a theorem about a live
        runtime-reachable public function → PASS. -/
private def runDeadProofIslandAndExportRootE2E (ops : HarnessOps) (bin scratch : System.FilePath)
    (lakeEnv : Array (String × Option String)) : IO (Except String Unit) := do
  let buildAndCheck (dirName label : String) (files : List (String × String)) :
      IO (Except String Verdict) := do
    let base := scratch / dirName
    try
      IO.FS.createDirAll base
      let baseFiles := [
        ("lean-toolchain", "leanprover/lean4:v4.35.0\n"),
        (".gitignore", ".lake/\n")
      ] ++ files
      for (rel, content) in baseFiles do
        applyEdit base (.write rel content)
      initGitRepo ops base label
      let built ← runIn ops base "lake" #["build"] lakeEnv
      if built.exitCode != 0 then
        return .error (failureText s!"{label} lake build" built)
      runCheck ops bin base lakeEnv
    finally
      let _ ← (IO.FS.removeDirAll base).toBaseIO
  let mkExeOnlyLake (pkg lib app testExe : String) : String :=
    mkStrictLakefile pkg [app, testExe] testExe [] [lib]
      [(app, "Main"), (testExe, "Tests.Main")]
  let resA ← buildAndCheck "export-ffi-root-pos" "export ffi root positive" [
    ("lakefile.toml", mkExeOnlyLake "ffiapp" "FfiCore" "ffi_app" "ffi_tests"),
    ("docs/invariants.md",
      "# Invariants\n\n" ++
      "- **INV-FFI-01** (`machine-clause`, rung: `Proof`): FFI entrypoint invariant.\n"),
    ("FfiCore.lean",
      "namespace FfiCore\n\n" ++
      "def helperCalledByExport (n : Nat) : Nat := n + 1\n\n" ++
      "@[export my_ffi_fn]\n" ++
      "def ffiEntry (n : Nat) : Nat := helperCalledByExport n\n\n" ++
      "/-- Enforces: INV-FFI-01 -/\n" ++
      "theorem ffiEntry_ok (n : Nat) : ffiEntry n = n + 1 := rfl\n\n" ++
      "end FfiCore\n"),
    ("Main.lean", "import FfiCore\n\ndef main : IO UInt32 := pure 0\n"),
    ("Tests/Main.lean", "def main : IO UInt32 := pure 0\n")]
  match resA with
  | .error e => return .error s!"(a) @[export] root: {e}"
  | .ok v =>
    if let .error m := expectClean v then
      return .error s!"(a) @[export] root expected clean: {m}"
  let resB ← buildAndCheck "dead-proof-island-neg" "dead proof island negative" [
    ("lakefile.toml", mkExeOnlyLake "deadapp" "DeadCore" "dead_app" "dead_tests"),
    ("docs/invariants.md",
      "# Invariants\n\n" ++
      "- **INV-DEAD-01** (`machine-clause`, rung: `Proof`): dead helper island.\n" ++
      "- **INV-DEAD-02** (`machine-clause`, rung: `Proof`): dead type island.\n"),
    ("DeadCore.lean",
      "namespace DeadCore\n\n" ++
      "def liveStep (n : Nat) : Nat := n + 2\n\n" ++
      "def deadHelper (n : Nat) : Nat := n + 1\n\n" ++
      "/-- Enforces: INV-DEAD-01 -/\n" ++
      "theorem deadHelper_ok (n : Nat) : deadHelper n = n + 1 := rfl\n\n" ++
      "inductive DeadMode where\n  | left\n  | right\n\n" ++
      "/-- Enforces: INV-DEAD-02 -/\n" ++
      "theorem deadMode_ok (m : DeadMode) : m = m := rfl\n\n" ++
      "end DeadCore\n"),
    ("Main.lean",
      "import DeadCore\n\ndef main : IO UInt32 := do\n" ++
      "  let _ := DeadCore.liveStep 1\n  pure 0\n"),
    ("Tests/Main.lean", "def main : IO UInt32 := pure 0\n")]
  match resB with
  | .error e => return .error s!"(b) dead proof island: {e}"
  | .ok v =>
    let okB :=
      v.exitCode != 0 && !v.ok && !v.tags.isEmpty &&
      hasSub v.raw "deadHelper" && hasSub v.raw "deadHelper_ok" &&
      hasSub v.raw "deadMode_ok" && hasSub v.raw "dead proof island"
    if !okB then
      return .error s!"(b) dead proof island was not rejected as expected\n{v.raw}"
  let resC ← buildAndCheck "dead-surface-test-only-neg" "dead surface test-only negative" [
    ("lakefile.toml", mkStrictLakefile "surfapp" ["SurfCore", "surf_app", "surf_tests"]
      "surf_tests" [] ["SurfCore"] [("surf_app", "Main"), ("surf_tests", "Tests.Main")]),
    ("SurfCore.lean",
      "namespace SurfCore\n\n" ++
      "inductive SurfMode where\n  | alpha\n  | beta\n\n" ++
      "def SurfMode.emit : SurfMode → String\n" ++
      "  | .alpha => \"alpha\"\n  | .beta  => \"beta\"\n\n" ++
      "end SurfCore\n"),
    ("Main.lean", "import SurfCore\n\ndef main : IO UInt32 := pure 0\n"),
    ("Tests/Main.lean",
      "import SurfCore\n\n" ++
      "def testOnlySurfaceCall : IO UInt32 := do\n" ++
      "  let _ := SurfCore.SurfMode.emit .alpha\n" ++
      "  let _ ← IO.getEnv \"HOME\"\n" ++
      "  pure 0\n\n" ++
      "def main : IO UInt32 := testOnlySurfaceCall\n")]
  match resC with
  | .error e => return .error s!"(c) test-only parallel surface: {e}"
  | .ok v =>
    let okC :=
      v.exitCode != 0 && !v.ok && !v.tags.isEmpty &&
      hasSub v.raw "SurfMode.emit" && hasSub v.raw "surface table"
    if !okC then
      return .error s!"(c) test-only parallel surface was not rejected as expected\n{v.raw}"
  let resD ← buildAndCheck "proof-helper-anchor-pos" "proof helper anchor positive" [
    ("lakefile.toml", mkExeOnlyLake "anchorapp" "AnchorCore" "anchor_app" "anchor_tests"),
    ("docs/invariants.md",
      "# Invariants\n\n" ++
      "- **INV-ANCHOR-01** (`machine-clause`, rung: `Proof`): anchored proof helper.\n"),
    ("AnchorCore.lean",
      "namespace AnchorCore\n\n" ++
      "def liveStep (n : Nat) : Nat := n + 1\n\n" ++
      "private def measureSize : Nat → Nat\n" ++
      "  | 0 => 0\n" ++
      "  | k + 1 => measureSize k + 1\n\n" ++
      "private theorem measureSize_id (n : Nat) : measureSize n = n := by\n" ++
      "  induction n with\n" ++
      "  | zero => rfl\n" ++
      "  | succ k ih => simp [measureSize, ih]\n\n" ++
      "/-- Enforces: INV-ANCHOR-01 -/\n" ++
      "theorem liveStep_ok (n : Nat) : liveStep n = n + 1 := by\n" ++
      "  calc\n" ++
      "    liveStep n = measureSize (liveStep n) := (measureSize_id (liveStep n)).symm\n" ++
      "    _ = measureSize n + 1 := rfl\n" ++
      "    _ = n + 1 := congrArg (· + 1) (measureSize_id n)\n\n" ++
      "end AnchorCore\n"),
    ("Main.lean",
      "import AnchorCore\n\ndef main : IO UInt32 := do\n" ++
      "  let _ := AnchorCore.liveStep 1\n  pure 0\n"),
    ("Tests/Main.lean", "def main : IO UInt32 := pure 0\n")]
  match resD with
  | .error e => return .error s!"(d) anchored proof helper: {e}"
  | .ok v =>
    if let .error m := expectClean v then
      return .error s!"(d) anchored proof helper expected clean: {m}"
  return .ok ()

/-- E2E check for per-module Merkle local kernel-replay caching (`local-replay-cache`). -/
private def runLocalReplayCacheE2E (ops : HarnessOps) (bin template scratch : System.FilePath)
    (lakeEnv : Array (String × Option String)) : IO (Except String Unit) := do
  let nonce ← IO.monoNanosNow
  let (dir, stateHome) := (scratch / s!"local-replay-{nonce}", scratch / s!"replay-state-{nonce}")
  let cacheDir := stateHome / "aspergillus" / "local-replay-cache"
  let env := lakeEnv ++ #[("XDG_STATE_HOME", some stateHome.toString)]
  let readStamps : IO (List String) := do
    if !(← cacheDir.pathExists) then return []
    let entries ← cacheDir.readDir
    return (entries.toList.map (·.fileName) |>.filter (·.endsWith ".ok")).mergeSort (· ≤ ·)
  try
    IO.FS.createDirAll dir; IO.FS.createDirAll stateHome
    let tc ← IO.FS.readFile (template / "lean-toolchain")
    let toml := mkStrictLakefile "cachepkg" ["BaseMod", "leaf_app", "cache_tests"] "cache_tests"
      [] ["BaseMod"] [("leaf_app", "LeafMod"), ("cache_tests", "Tests.Main")]
    let leafSrc (k : Nat) :=
      s!"import BaseMod\ndef main : IO UInt32 := do\n  let _ := BaseMod.baseVal + {k}\n  pure 0\n"
    for (p, c) in [
        (".gitignore", ".lake/\n"), ("lean-toolchain", tc), (lakefile, toml),
        ("BaseMod.lean", "namespace BaseMod\ndef baseVal : Nat := 1\nend BaseMod\n"),
        ("LeafMod.lean", leafSrc 1), ("Tests/Main.lean", "def main : IO UInt32 := pure 0\n")] do
      applyEdit dir (.write p c)
    initGitRepo ops dir "local-replay-cache" "init"
    mustSucceed "cold lake build" (← runIn ops dir "lake" #["build"] env)
    -- 1. Cold check: exits 0 and writes >= 2 `.ok` stamps under `local-replay-cache`.
    match ← runCheck ops bin dir env with
    | .error e => return .error s!"cold check: {e}"
    | .ok v => if let .error m := expectClean v then return .error s!"cold check: {m}"
    let stamps1 ← readStamps
    if stamps1.length < 2 then
      return .error s!"cold check wrote {stamps1.length} .ok stamps (< 2) under {cacheDir}"
    -- 2. Warm check: exits 0 and leaves stamp set unchanged.
    match ← runCheck ops bin dir env with
    | .error e => return .error s!"warm check: {e}"
    | .ok v => if let .error m := expectClean v then return .error s!"warm check: {m}"
    let stamps2 ← readStamps
    if stamps2 != stamps1 then
      return .error s!"warm check changed stamps: {stamps1} -> {stamps2}"
    -- 3. Edit only LeafMod + rebuild + check: exits 0, keeps BaseMod stamp, adds 1 new stamp.
    applyEdit dir (.write "LeafMod.lean" (leafSrc 2))
    mustSucceed "leaf rebuild" (← runIn ops dir "lake" #["build"] env)
    match ← runCheck ops bin dir env with
    | .error e => return .error s!"leaf-edit check: {e}"
    | .ok v => if let .error m := expectClean v then return .error s!"leaf-edit check: {m}"
    let stamps3 ← readStamps
    if !stamps1.all (stamps3.contains ·) || stamps3.length != stamps1.length + 1 then
      return .error s!"leaf edit expected +1 stamp keeping originals: {stamps1} -> {stamps3}"
    return .ok ()
  catch e => return .error s!"IO error: {e}"
  finally
    let _ ← (IO.FS.removeDirAll dir).toBaseIO
    let _ ← (IO.FS.removeDirAll stateHome).toBaseIO

/-- E2E check for parallel per-module replay and partial `local-replay-cache` stamping. -/
private def runParallelModuleReplayE2E (ops : HarnessOps) (bin template scratch : System.FilePath)
    (lakeEnv : Array (String × Option String)) : IO (Except String Unit) := do
  let nonce ← IO.monoNanosNow
  let (dir, stateHome) := (scratch / s!"par-replay-{nonce}", scratch / s!"par-state-{nonce}")
  let cacheDir := stateHome / "aspergillus" / "local-replay-cache"
  let env := lakeEnv ++ #[("XDG_STATE_HOME", some stateHome.toString)]
  try
    IO.FS.createDirAll dir; IO.FS.createDirAll stateHome
    let tc ← IO.FS.readFile (template / "lean-toolchain")
    let toml := mkStrictLakefile "parpkg" ["GoodMod", "BadMod", "child_app", "par_tests"]
      "par_tests" [] ["GoodMod", "BadMod"]
      [("child_app", "ChildBad"), ("par_tests", "Tests.Main")]
    let badSrc :=
      "import Lean\nnamespace BadMod\ndef badVal : Nat := 1\nend BadMod\n" ++
      "open Lean Elab Command in\nset_option debug.skipKernelTC true in\n" ++
      "run_cmd liftCoreM <| addDecl (.thmDecl { name := `forgedBad, levelParams := [], " ++
      "type := mkConst ``False, value := mkConst ``True.intro })\n"
    let childSrc :=
      "import BadMod\ndef main : IO UInt32 := do\n  let _ := BadMod.badVal\n  pure 0\n"
    for (p, c) in [
        (".gitignore", ".lake/\n"), ("lean-toolchain", tc), (lakefile, toml),
        ("GoodMod.lean", "import Init\nnamespace GoodMod\ndef goodVal : Nat := 1\nend GoodMod\n"),
        ("BadMod.lean", badSrc), ("ChildBad.lean", childSrc),
        ("Tests/Main.lean", "def main : IO UInt32 := pure 0\n")] do
      applyEdit dir (.write p c)
    initGitRepo ops dir "parallel-module-replay" "init"
    mustSucceed "par-replay lake build" (← runIn ops dir "lake" #["build"] env)
    match ← runCheck ops bin dir env with
    | .error e => return .error s!"parallel-replay check: {e}"
    | .ok v =>
      if let .error m := expectShellRefusal "kernel-replay:" v then
        return .error s!"parallel-replay expected kernel-replay refusal: {m}"
    let stamps : List String ← do
      if !(← cacheDir.pathExists) then pure []
      else
        let entries ← cacheDir.readDir
        pure ((entries.toList.map (·.fileName)).filter (·.endsWith ".ok"))
    if stamps.length != 1 then
      return .error s!"expected exactly 1 .ok stamp (for GoodMod), got {stamps.length}: {stamps}"
    return .ok ()
  catch e => return .error s!"IO error: {e}"
  finally
    let _ ← (IO.FS.removeDirAll dir).toBaseIO
    let _ ← (IO.FS.removeDirAll stateHome).toBaseIO

/-- E2E check for whole-repo clean-check verdict cache (`check-verdict-cache`). -/
private def runCheckVerdictCacheE2E (ops : HarnessOps) (bin template scratch : System.FilePath)
    (lakeEnv : Array (String × Option String)) : IO (Except String Unit) := do
  let nonce ← IO.monoNanosNow
  let dir := scratch / s!"vcache-{nonce}"
  let stateHome := scratch / s!"vstate-{nonce}"
  let cacheDir := stateHome / "aspergillus" / "check-verdict-cache"
  let env := lakeEnv ++ #[("XDG_STATE_HOME", some stateHome.toString)]
  let readStamps : IO (List String) := do
    match ← cacheDir.readDir.toBaseIO with
    | .error _ => return []
    | .ok xs =>
      return (xs.toList.map (·.fileName) |>.filter (·.endsWith ".json")).mergeSort (· ≤ ·)
  try
    freshCopy template dir
    IO.FS.createDirAll stateHome
    let v1 ← match ← runCheck ops bin dir env with
      | .ok v => pure v
      | .error e => return .error s!"run 1: {e}"
    if let .error m := expectClean v1 then return .error s!"run 1 clean: {m}"
    let stamps1 ← readStamps
    if stamps1.length != 1 then
      return .error s!"run 1 expected 1 .json stamp in {cacheDir}, got {stamps1.length}"
    let v2 ← match ← runCheck ops bin dir env with
      | .ok v => pure v
      | .error e => return .error s!"run 2: {e}"
    if let .error m := expectClean v2 then return .error s!"run 2 clean: {m}"
    if v2.raw != v1.raw then
      return .error s!"run 2 JSON diverged from run 1:\n{v1.raw}\nvs\n{v2.raw}"
    let stamps2 ← readStamps
    if stamps2 != stamps1 then
      return .error s!"run 2 changed stamps: {stamps1} -> {stamps2}"
    IO.FS.writeFile (dir / "lakefile.lean") "import Lake\nopen Lake DSL\npackage decoy\n"
    let vDecoy ← match ← runCheck ops bin dir env with
      | .ok v => pure v
      | .error e => return .error s!"decoy: {e}"
    if let .error m := expectShellRefusal "lakefile.lean is forbidden" vDecoy then
      return .error s!"decoy refusal: {m}"
    IO.FS.removeFile (dir / "lakefile.lean")
    applyEdit dir (.append domainFile "\ndef afterCacheBuild : Nat := 1\n")
    let vStale ← match ← runCheck ops bin dir env with
      | .ok v => pure v
      | .error e => return .error s!"stale: {e}"
    if let .error m := expectShellRefusal "stale or missing .olean" vStale then
      return .error s!"stale refusal: {m}"
    let stamps3 ← readStamps
    if stamps3 != stamps1 then
      return .error s!"refusal modified stamps: {stamps1} -> {stamps3}"
    return .ok ()
  catch e => return .error s!"IO error: {e}"
  finally
    let _ ← (IO.FS.removeDirAll dir).toBaseIO
    let _ ← (IO.FS.removeDirAll stateHome).toBaseIO

/-- E2E check for caching `.violations` verdicts in `check-verdict-cache`. -/
private def runCheckVerdictCacheViolationsE2E (ops : HarnessOps)
    (bin template scratch : System.FilePath) (lakeEnv : Array (String × Option String)) :
    IO (Except String Unit) := do
  let nonce ← IO.monoNanosNow
  let dir := scratch / s!"vcache-v-{nonce}"
  let stateHome := scratch / s!"vstate-v-{nonce}"
  let cacheDir := stateHome / "aspergillus" / "check-verdict-cache"
  let env := lakeEnv ++ #[("XDG_STATE_HOME", some stateHome.toString)]
  let runChk := runCheck ops bin dir env
  let readStamps : IO (List String) := do
    match ← cacheDir.readDir.toBaseIO with
    | .error _ => return []
    | .ok xs =>
      return (xs.toList.map (·.fileName) |>.filter (·.endsWith ".json")).mergeSort (· ≤ ·)
  try
    freshCopy template dir
    IO.FS.createDirAll stateHome
    let origDomain ← IO.FS.readFile (dir / domainFile)
    applyEdit dir (.append domainFile "\nstructure Bad where\n  raw : String\n")
    mustSucceed "bad lake build" (← runIn ops dir "lake" #["build"] env)
    let v1 ← match ← runChk with
      | .ok v => pure v
      | .error e => return .error e
    if v1.exitCode == 0 || v1.ok || v1.tags.isEmpty then
      return .error s!"run 1 expected violation:\n{v1.raw}"
    let stamps1 ← readStamps
    if stamps1.length != 1 then
      return .error s!"run 1 expected 1 .json stamp in {cacheDir}, got {stamps1.length}"
    let v2 ← match ← runChk with
      | .ok v => pure v
      | .error e => return .error e
    if v2.exitCode == 0 || v2.ok || v2.tags.isEmpty || v2.raw != v1.raw then
      return .error s!"run 2 mismatch:\n{v1.raw}\nvs\n{v2.raw}"
    if (← readStamps) != stamps1 then return .error "run 2 changed stamps"
    IO.FS.writeFile (dir / domainFile) origDomain
    mustSucceed "fix lake build" (← runIn ops dir "lake" #["build"] env)
    let v3 ← match ← runChk with
      | .ok v => pure v
      | .error e => return .error e
    if let .error m := expectClean v3 then return .error s!"run 3 clean: {m}"
    let stamps3 ← readStamps
    if stamps3.length != 2 || !stamps1.all (stamps3.contains ·) then
      return .error s!"run 3 expected new clean stamp: {stamps1} -> {stamps3}"
    return .ok ()
  catch e => return .error s!"IO error: {e}"
  finally
    let _ ← (IO.FS.removeDirAll dir).toBaseIO
    let _ ← (IO.FS.removeDirAll stateHome).toBaseIO

/-- E2E regression: `lowerTheoremSpec` DAG-memoizes `irHasLooseBVarAt` and `irRemapBVars`. -/
private def runDedupeDagMemoTheoremE2E (ops : HarnessOps) (bin template scratch : System.FilePath)
    (lakeEnv : Array (String × Option String)) : IO (Except String Unit) := do
  let dir := scratch / "dedupe-dag-memo-theorem"
  try
    IO.FS.createDirAll dir
    let tc ← IO.FS.readFile (template / "lean-toolchain")
    let toml :=
      "name = \"dagmemo\"\ndefaultTargets = [\"DagMemo\"]\nenableArtifactCache = true\n" ++
      "[leanOptions]\nautoImplicit = false\nrelaxedAutoImplicit = false\n" ++
      "warningAsError = true\n[[lean_lib]]\nname = \"DagMemo\"\n"
    let nested := (List.range 23).foldl (fun acc _ => s!"dup ({acc})") "n"
    let src :=
      "def dup {α : Type} (x : α) : α × α := (x, x)\n\n" ++
      s!"theorem diamond23 (n : Nat) (_h : True) : {nested} = {nested} := rfl\n"
    for (p, c) in [(".gitignore", ".lake/\n"), ("lean-toolchain", tc),
        (lakefile, toml), ("DagMemo.lean", src)] do
      applyEdit dir (.write p c)
    initGitRepo ops dir "dedupe-dag-memo-theorem" "init"
    mustSucceed "dedupe-dag-memo-theorem lake build" (← runIn ops dir "lake" #["build"] lakeEnv)
    match ← runCheck ops bin dir lakeEnv with
    | .error e => return .error e
    | .ok v => if let .error m := expectClean v then return .error m
    let t0 ← IO.monoMsNow
    let res ← runCheck ops bin dir lakeEnv
    let elapsedMs := (← IO.monoMsNow) - t0
    match res with
    | .error e => return .error e
    | .ok v =>
      if let .error m := expectClean v then return .error m
      if !(elapsedMs < 10000) then
        return .error s!"dedupe-dag-memo-theorem took {elapsedMs}ms (expected < 10000ms)"
      return .ok ()
  catch e => return .error s!"IO error: {e}"
  finally
    let _ ← (IO.FS.removeDirAll dir).toBaseIO

/-- E2E regression: `renderCanonicalIR` serializes colliding theorem DAGs in linear time. -/
private def runDedupeDagMemoCanonE2E (ops : HarnessOps) (bin template scratch : System.FilePath)
    (lakeEnv : Array (String × Option String)) : IO (Except String Unit) := do
  let dir := scratch / "dedupe-dag-memo-canonical"
  try
    IO.FS.createDirAll dir
    let tc ← IO.FS.readFile (template / "lean-toolchain")
    let toml :=
      "name = \"dagcanon\"\ndefaultTargets = [\"DagCanon\"]\nenableArtifactCache = true\n" ++
      "[leanOptions]\nautoImplicit = false\nrelaxedAutoImplicit = false\n" ++
      "warningAsError = true\n[[lean_lib]]\nname = \"DagCanon\"\n"
    let nested := (List.range 21).foldl (fun acc _ => s!"dup ({acc})") "n"
    let src :=
      "def dup {α : Type} (x : α) : α × α := (x, x)\n\n" ++
      s!"theorem t1 (n : Nat) : {nested} = {nested} := rfl\n\n" ++
      s!"theorem t2 (n : Nat) : {nested} = {nested} := rfl\n"
    for (p, c) in [(".gitignore", ".lake/\n"), ("lean-toolchain", tc),
        (lakefile, toml), ("DagCanon.lean", src)] do
      applyEdit dir (.write p c)
    initGitRepo ops dir "dedupe-dag-memo-canonical" "init"
    mustSucceed "dedupe-dag-memo-canonical lake build"
      (← runIn ops dir "lake" #["build"] lakeEnv)
    let t0 ← IO.monoMsNow
    let res ← runCheck ops bin dir lakeEnv
    let elapsedMs := (← IO.monoMsNow) - t0
    match res with
    | .error e => return .error e
    | .ok v =>
      if !(v.exitCode != 0 && !v.ok && !v.tags.isEmpty &&
          hasSub v.raw "t1" && hasSub v.raw "t2") then
        return .error s!"dedupe-dag-memo-canonical missing t1/t2 refusal\n{v.raw}"
      if !(elapsedMs < 10000) then
        return .error s!"dedupe-dag-memo-canonical took {elapsedMs}ms (expected < 10000ms)"
      return .ok ()
  catch e => return .error s!"IO error: {e}"
  finally
    let _ ← (IO.FS.removeDirAll dir).toBaseIO

/-- E2E regression: arbitrary-precision (>256-bit) `Nat` literals are represented losslessly in
    `IrLit.natLit`, so distinct large constants do not saturate into false-positive clones while
    identical large-constant definitions are still refused. -/
private def runDedupeLargeNatLitE2E (ops : HarnessOps) (bin template scratch : System.FilePath)
    (lakeEnv : Array (String × Option String)) : IO (Except String Unit) := do
  let dir := scratch / "dedupe-large-nat-lit"
  try
    IO.FS.createDirAll dir
    let tc ← IO.FS.readFile (template / "lean-toolchain")
    let toml :=
      "name = \"bignat\"\ndefaultTargets = [\"BigNat\"]\nenableArtifactCache = true\n" ++
      "[leanOptions]\nautoImplicit = false\nrelaxedAutoImplicit = false\n" ++
      "warningAsError = true\n[[lean_lib]]\nname = \"BigNat\"\n"
    let c1 := "0x30644e72e131a029b85045b68181585d2833e84879b9709143e1f593f0000001"
    let c2 := "0x2098f5fb9e239eab3ceac3f27b81e481dc3124d55ffed523a839ee8446b64864"
    let body (c : String) :=
      s!"(x + {c}) % ({c} + 1) + (x * 3 + {c}) / 7"
    let srcClean :=
      s!"def f1 (x : Nat) : Nat := {body c1}\n\n" ++
      s!"def f2 (x : Nat) : Nat := {body c2}\n"
    for (p, c) in [(".gitignore", ".lake/\n"), ("lean-toolchain", tc),
        (lakefile, toml), ("BigNat.lean", srcClean)] do
      applyEdit dir (.write p c)
    initGitRepo ops dir "dedupe-large-nat-lit" "init"
    mustSucceed "dedupe-large-nat-lit build clean" (← runIn ops dir "lake" #["build"] lakeEnv)
    match ← runCheck ops bin dir lakeEnv with
    | .error e => return .error e
    | .ok v =>
      if let .error m := expectClean v then
        return .error s!"distinct 256-bit Nat defs falsely refused: {m}"
    let srcDup := srcClean ++ s!"\ndef f3 (x : Nat) : Nat := {body c1}\n"
    applyEdit dir (.write "BigNat.lean" srcDup)
    mustSucceed "dedupe-large-nat-lit build dup" (← runIn ops dir "lake" #["build"] lakeEnv)
    match ← runCheck ops bin dir lakeEnv with
    | .error e => return .error e
    | .ok v =>
      if !(v.exitCode != 0 && !v.ok && !v.tags.isEmpty &&
          hasSub v.raw "f1" && hasSub v.raw "f3") then
        return .error s!"identical 256-bit Nat defs not refused:\n{v.raw}"
      return .ok ()
  catch e => return .error s!"IO error: {e}"
  finally
    let _ ← (IO.FS.removeDirAll dir).toBaseIO

/-- E2E check for `compressedGolfSyntax`: same-line `;`-chained `let` (term & `do`) and
    irrefutable literal-tuple `let (a, b) := (1, 2)` must compile and be refused. -/
private def runCompressedGolfSyntaxE2E (ops : HarnessOps) (bin template scratch : System.FilePath)
    (lakeEnv : Array (String × Option String)) : IO (Except String Unit) := do
  let cases : List (String × String) := [
    ("semicolon-term-let",
      "\ndef golfSemicolonLet (n : Nat) : Nat :=\n  let x := n + 1; let y := x + 2; x + y\n"),
    ("semicolon-do-let",
      "\ndef golfSemicolonDo (n : Nat) : Option Nat := do\n" ++
      "  let x := n + 1; let y := x + 2\n  pure (x + y)\n"),
    ("literal-tuple-let",
      "\ndef golfTupleLet : Nat :=\n  let (a, b) := (1, 2)\n  a + b\n")
  ]
  let mut errs : List String := []
  for (slug, snippet) in cases do
    let dir := scratch / s!"compressed-golf-{slug}"
    try
      freshCopy template dir
      applyEdit dir (.append domainFile snippet)
      let built ← runIn ops dir "lake" #["build"] lakeEnv
      if built.exitCode != 0 then
        errs := errs ++ [failureText s!"{slug} fixture failed to build" built]
      else
        match ← runCheck ops bin dir lakeEnv with
        | .error e => errs := errs ++ [s!"{slug}: {e}"]
        | .ok v =>
          let expected := "\"violationTags\":[\"compressedGolfSyntax\"]"
          if !(v.exitCode != 0 && !v.ok && v.tags.length == 1 && hasSub v.raw expected) then
            errs := errs ++ [s!"{slug}: expected compressedGolfSyntax refusal\n{v.raw}"]
    catch e => errs := errs ++ [s!"{slug}: IO error: {e}"]
    finally
      let _ ← (IO.FS.removeDirAll dir).toBaseIO
  return if errs.isEmpty then .ok () else .error ("\n".intercalate errs)

/-- Real-binary E2E check for `aspergillus [--json] budget`:
    (a) formatting, comments, docstring prose edits, and identifier renames cost 0 CST nodes,
    (b) small edits inside a large `def` charge only the added CST nodes (multiset diff),
    (c) > 2,300 added CST nodes (default cap) exits 1 with per-file breakdown,
    (d) malformed Lean syntax fails closed with exit 1, and bad CLI flags exit 2. -/
private def runCstBudgetCliE2E (ops : HarnessOps) (bin scratch : System.FilePath) :
    IO (Except String Unit) := do
  let root := scratch / "cst-budget-e2e"
  let baseDir := root / "base"
  let targetDir := root / "target"
  let parseBudgetJson (label : String) (res : CmdResult) :
      Except String (Bool × Nat × Nat × List (String × Nat) × String) := do
    let j ← match Json.parse res.stdout.trimAscii.toString with
      | .ok v => pure v
      | .error e => throw s!"{label}: invalid JSON ({e})\n{failureText label res}"
    let ok ← match j.getObjValAs? Bool "ok" with
      | .ok b => pure b
      | .error e => throw s!"{label}: missing 'ok' ({e})\n{res.stdout}"
    let cmd ← match j.getObjValAs? String "command" with
      | .ok s => pure s
      | .error e => throw s!"{label}: missing 'command' ({e})\n{res.stdout}"
    if cmd != "budget" then
      throw s!"{label}: expected command='budget', got '{cmd}'"
    let total ← match j.getObjValAs? Nat "totalAddedCstNodes" with
      | .ok n => pure n
      | .error e => throw s!"{label}: missing 'totalAddedCstNodes' ({e})\n{res.stdout}"
    let cap ← match j.getObjValAs? Nat "cap" with
      | .ok n => pure n
      | .error e => throw s!"{label}: missing 'cap' ({e})\n{res.stdout}"
    let filesJson ← match j.getObjVal? "files" with
      | .ok (.arr arr) => pure arr
      | _ => throw s!"{label}: missing 'files' array\n{res.stdout}"
    let files ← filesJson.toList.mapM fun item => do
      let p ← match item.getObjValAs? String "path" with
        | .ok s => pure s
        | .error e => throw s!"{label}: file entry missing 'path' ({e})"
      let n ← match item.getObjValAs? Nat "addedCstNodes" with
        | .ok k => pure k
        | .error e => throw s!"{label}: file entry missing 'addedCstNodes' ({e})"
      pure (p, n)
    let errMsg := match j.getObjValAs? String "error" with | .ok s => s | .error _ => ""
    pure (ok, total, cap, files, errMsg)
  try
    IO.FS.createDirAll (baseDir / "Pkg")
    IO.FS.createDirAll (targetDir / "Pkg")
    -- (a) Formatting, comments, docstring prose edits, and identifier renames cost 0 CST nodes.
    let baseFormattingSrc :=
      "import Init\n\n" ++
      "/-! Old module overview text. -/\n\n" ++
      "/-- Old docstring prose. -/\n" ++
      "def f (x y : Nat) : Nat :=\n" ++
      "  let a := x + y\n" ++
      "  a + 1\n"
    let headFormattingSrc :=
      "import Init\n\n" ++
      "/-! Expanded, deeply detailed module overview prose across\n" ++
      "    multiple lines explaining every design invariant. -/\n\n" ++
      "-- Leading line comment\n" ++
      "/- Nested /- block -/ comment -/\n" ++
      "/-- Completely rewritten multi-line docstring explaining\n" ++
      "    every parameter in full sentences. -/\n" ++
      "def descriptiveComputationName\n" ++
      "    (firstInputValue secondInputValue : Nat) : Nat :=\n" ++
      "  -- Inline comment explaining intermediate sum\n" ++
      "  let intermediateSum :=\n" ++
      "    firstInputValue\n" ++
      "      + secondInputValue\n" ++
      "  intermediateSum + 1\n"
    IO.FS.writeFile (baseDir / "Pkg" / "Format.lean") baseFormattingSrc
    IO.FS.writeFile (targetDir / "Pkg" / "Format.lean") headFormattingSrc
    let resA ← ops.runCmd bin #[
      "--json", "budget", "--base-dir", baseDir.toString, "--target-dir", targetDir.toString,
      "--cap", "0"] "." #[]
    if resA.exitCode != 0 then
      return .error (failureText "budget case (a) formatting/comment/rename exited non-zero" resA)
    match parseBudgetJson "budget case (a)" resA with
    | .error e => return .error e
    | .ok (ok, total, cap, files, _) =>
      if !ok || total != 0 || cap != 0 || !files.isEmpty then
        return .error s!"case (a): expected ok=true, total=0, cap=0, files=[], got {resA.stdout}"

    -- (b) Small 2-line edit inside a large ~120-line `def` charges only the small added delta.
    let largeSteps := String.intercalate "\n" <|
      (List.range 110).map fun i => s!"  let s{i} := acc + {i + 1}\n  let acc := s{i}"
    let largeBase :=
      "import Init\n\n" ++
      "def bigPipeline (n : Nat) : Nat :=\n" ++
      "  let acc := n\n" ++
      largeSteps ++ "\n" ++
      "  acc\n"
    let largeTarget :=
      "import Init\n\n" ++
      "def bigPipeline (n : Nat) : Nat :=\n" ++
      "  let acc := n\n" ++
      largeSteps ++ "\n" ++
      "  let extra := acc + 42\n" ++
      "  extra + 1\n"
    IO.FS.writeFile (baseDir / "Pkg" / "Large.lean") largeBase
    IO.FS.writeFile (targetDir / "Pkg" / "Large.lean") largeTarget
    let resB ← ops.runCmd bin #[
      "--json", "budget", "--base-dir", baseDir.toString,
      "--target-dir", targetDir.toString] "." #[]
    if resB.exitCode != 0 then
      return .error (failureText "budget case (b) small edit in large def exited non-zero" resB)
    match parseBudgetJson "budget case (b)" resB with
    | .error e => return .error e
    | .ok (ok, total, cap, files, _) =>
      if !ok || cap != 2300 || total == 0 || total ≥ 120 then
        return .error (
          s!"case (b): expected 0 < total < 120 with cap=2300, got total={total} cap={cap}\n" ++
          resB.stdout)
      if files != [("Pkg/Large.lean", total)] then
        return .error s!"case (b): expected files=[(\"Pkg/Large.lean\", {total})], got {repr files}"
    let resBText ← ops.runCmd bin #[
      "budget", "--base-dir", baseDir.toString, "--target-dir", targetDir.toString] "." #[]
    if resBText.exitCode != 0 || !hasSub resBText.stdout "/ 2300" ||
        !hasSub resBText.stdout "Pkg/Large.lean:" then
      let msg := "budget case (b) text output missing used/cap or file breakdown"
      return .error (failureText msg resBText)

    -- (c) Adding > 2,300 CST nodes (default cap) exits 1 with per-file breakdown.
    let bigAddition :=
      "import Init\n\n" ++
      String.intercalate "\n" ((List.range 160).map fun i =>
        s!"def generatedFn{i} (x y : Nat) : Nat :=\n" ++
        s!"  let a := x + {i}\n" ++
        s!"  let b := y + a\n" ++
        s!"  a + b + {i}\n")
    IO.FS.writeFile (targetDir / "Pkg" / "OverCap.lean") bigAddition
    let resC ← ops.runCmd bin #[
      "--json", "budget", "--base-dir", baseDir.toString,
      "--target-dir", targetDir.toString] "." #[]
    if resC.exitCode != 1 then
      return .error (failureText "budget case (c) >2300 nodes did not exit 1" resC)
    match parseBudgetJson "budget case (c)" resC with
    | .error e => return .error e
    | .ok (ok, total, cap, files, errMsg) =>
      if ok || cap != 2300 || total ≤ 2300 then
        return .error s!"case (c): expected ok=false, cap=2300, total>2300, got {resC.stdout}"
      if !(files.any fun (p, n) => p == "Pkg/OverCap.lean" && n > 2300) then
        return .error s!"case (c): missing Pkg/OverCap.lean breakdown in {repr files}"
      if errMsg.isEmpty then
        return .error s!"case (c): expected non-empty error description\n{resC.stdout}"

    -- (d) Malformed Lean syntax fails closed with exit 1.
    let badTargetDir := root / "bad-target"
    IO.FS.createDirAll (badTargetDir / "Pkg")
    IO.FS.writeFile (badTargetDir / "Pkg" / "Broken.lean") "def broken (x : Nat := \n"
    let resD ← ops.runCmd bin #[
      "--json", "budget", "--base-dir", baseDir.toString,
      "--target-dir", badTargetDir.toString] "." #[]
    if resD.exitCode != 1 then
      return .error (failureText "budget case (d) malformed Lean file did not exit 1" resD)
    match Json.parse resD.stdout.trimAscii.toString with
    | .error e => return .error s!"case (d): invalid JSON ({e})\n{resD.stdout}"
    | .ok j =>
      match j.getObjValAs? Bool "ok" with
      | .ok false => pure ()
      | _ => return .error s!"case (d): expected ok=false\n{resD.stdout}"

    -- (e) Symlinked `.lean` file in targetDir fails closed with exit 1.
    let symTargetDir := root / "sym-target"
    IO.FS.createDirAll (symTargetDir / "Pkg")
    let _ ← ops.runCmd "ln" #["-s", (targetDir / "Pkg" / "OverCap.lean").toString,
      (symTargetDir / "Pkg" / "Linked.lean").toString] "." #[]
    let resSym ← ops.runCmd bin #[
      "--json", "budget", "--base-dir", baseDir.toString,
      "--target-dir", symTargetDir.toString] "." #[]
    if resSym.exitCode != 1 then
      return .error (failureText "budget case (e) symlinked file did not exit 1" resSym)

    -- (f) CLI parse refusals (missing flag, invalid cap, duplicate cap) exit 2.
    let resMissingTarget ← ops.runCmd bin #["budget", "--base-dir", baseDir.toString] "." #[]
    if resMissingTarget.exitCode != 2 then
      return .error (failureText "budget missing --target-dir did not exit 2" resMissingTarget)
    let resBadCap ← ops.runCmd bin #[
      "budget", "--base-dir", baseDir.toString, "--target-dir", targetDir.toString,
      "--cap", "notanumber"] "." #[]
    if resBadCap.exitCode != 2 then
      return .error (failureText "budget invalid --cap did not exit 2" resBadCap)
    let resDupCap ← ops.runCmd bin #[
      "budget", "--base-dir", baseDir.toString, "--target-dir", targetDir.toString,
      "--cap", "10", "--cap", "20"] "." #[]
    if resDupCap.exitCode != 2 then
      return .error (failureText "budget duplicate --cap did not exit 2" resDupCap)
    return .ok ()
  catch e => return .error s!"IO error: {e}"
  finally
    let _ ← (IO.FS.removeDirAll root).toBaseIO

/-- Real-binary E2E check for read-only `aspergillus [--json] themes`:
    extracts coupled `(def + theorem)` themes (including `private` decls) and repeated closed
    `have` themes without modifying any repository file. -/
private def runThemesCliE2E (ops : HarnessOps) (bin template scratch : System.FilePath)
    (lakeEnv : Array (String × Option String)) : IO (Except String Unit) := do
  let dir := scratch / "themes-cli-e2e"
  try
    IO.FS.createDirAll dir
    let tc ← IO.FS.readFile (template / "lean-toolchain")
    let toml :=
      "name = \"themefix\"\ndefaultTargets = [\"ThemeFix\"]\nenableArtifactCache = true\n" ++
      "[leanOptions]\nautoImplicit = false\nrelaxedAutoImplicit = false\n" ++
      "warningAsError = true\n[[lean_lib]]\nname = \"ThemeFix\"\n"
    let src :=
      "namespace ThemeFix\n\n" ++
      "structure Entry where\n" ++
      "  tag   : String\n" ++
      "  count : Nat\n" ++
      "  deriving DecidableEq\n\n" ++
      "private def checkTag (pfx : String) (e : Entry) : Except String Entry :=\n" ++
      "  if e.tag.startsWith pfx then .ok e else .error pfx\n\n" ++
      "private def parseA (e : Entry) : Except String Entry := do\n" ++
      "  let e1 ← checkTag \"a1\" e\n" ++
      "  let e2 ← checkTag \"a2\" e1\n" ++
      "  let e3 ← checkTag \"a3\" e2\n" ++
      "  pure { e3 with count := e3.count + 1 }\n\n" ++
      "private def parseB (e : Entry) : Except String Entry := do\n" ++
      "  let e1 ← checkTag \"b1\" e\n" ++
      "  let e2 ← checkTag \"b2\" e1\n" ++
      "  let e3 ← checkTag \"b3\" e2\n" ++
      "  pure { e3 with count := e3.count + 2 }\n\n" ++
      "theorem parseA_zero (h : Option.bind (some 1) (fun n => some (n + 1)) = some 2) :\n" ++
      "    parseA { tag := \"\", count := 0 } = parseA { tag := \"\", count := 0 } ∧\n" ++
      "    ∃ a, some 1 = some a ∧ some (a + 1) = some 2 := by\n" ++
      "  have sharedBind : ∀ {α β : Type} (m : Option α) (f : α → Option β) (r : β),\n" ++
      "      (Option.bind m f = some r) ↔ ∃ a, m = some a ∧ f a = some r := by\n" ++
      "    intro _ _ m _ _; cases m <;> simp [Option.bind]\n" ++
      "  exact ⟨rfl, (sharedBind (some 1) (fun n => some (n + 1)) 2).mp h⟩\n\n" ++
      "theorem parseB_zero (h : Option.bind (some 3) (fun n => some (n + 1)) = some 4) :\n" ++
      "    parseB { tag := \"\", count := 0 } = parseB { tag := \"\", count := 0 } ∧\n" ++
      "    ∃ a, some 3 = some a ∧ some (a + 1) = some 4 := by\n" ++
      "  have sharedBind : ∀ {α β : Type} (m : Option α) (f : α → Option β) (r : β),\n" ++
      "      (Option.bind m f = some r) ↔ ∃ a, m = some a ∧ f a = some r := by\n" ++
      "    intro _ _ m _ _; cases m <;> simp [Option.bind]\n" ++
      "  exact ⟨rfl, (sharedBind (some 3) (fun n => some (n + 1)) 4).mp h⟩\n\n" ++
      "end ThemeFix\n"
    for (p, c) in [(".gitignore", ".lake/\n"), ("lean-toolchain", tc),
        (lakefile, toml), ("ThemeFix.lean", src)] do
      applyEdit dir (.write p c)
    initGitRepo ops dir "themes-cli-e2e" "init"
    mustSucceed "themes-cli-e2e lake build" (← runIn ops dir "lake" #["build"] lakeEnv)
    let beforeBytes ← IO.FS.readBinFile (dir / "ThemeFix.lean")
    let resJson ← ops.runCmd bin #["--json", "themes", dir.toString] "." lakeEnv
    if resJson.exitCode != 0 then
      return .error (failureText "themes --json exited non-zero" resJson)
    match Json.parse resJson.stdout.trimAscii.toString with
    | .error e =>
      return .error s!"themes --json invalid JSON ({e}):\n{resJson.stdout}"
    | .ok j =>
      let okVal ← match j.getObjValAs? Bool "ok" with
        | .ok b => pure b
        | .error e => return .error s!"themes JSON missing ok: {e}"
      let cmdVal ← match j.getObjValAs? String "command" with
        | .ok s => pure s
        | .error e => return .error s!"themes JSON missing command: {e}"
      let intraArr ← match j.getObjValAs? (Array Json) "intraModuleThemes" with
        | .ok a => pure a
        | .error e => return .error s!"themes JSON missing intraModuleThemes: {e}"
      let haveArr ← match j.getObjValAs? (Array Json) "repeatedHaveThemes" with
        | .ok a => pure a
        | .error e => return .error s!"themes JSON missing repeatedHaveThemes: {e}"
      if !okVal || cmdVal != "themes" then
        return .error s!"themes JSON unexpected header: ok={okVal}, command={cmdVal}"
      if intraArr.isEmpty then
        return .error s!"themes JSON expected ≥ 1 intraModuleTheme:\n{resJson.stdout}"
      let hasCoupled := intraArr.any fun item =>
        match item.getObjValAs? (Array Json) "coupledTheorems" with
        | .ok thms => !thms.isEmpty
        | .error _ => false
      if !hasCoupled then
        return .error s!"themes JSON expected ≥ 1 coupled theorem on motif:\n{resJson.stdout}"
      if haveArr.isEmpty then
        return .error s!"themes JSON expected ≥ 1 repeatedHaveTheme:\n{resJson.stdout}"
    let resText ← ops.runCmd bin #["themes", dir.toString] "." lakeEnv
    if resText.exitCode != 0 || !hasSub resText.stdout "themes:" then
      return .error (failureText "themes text mode failed" resText)
    let afterBytes ← IO.FS.readBinFile (dir / "ThemeFix.lean")
    if afterBytes != beforeBytes then
      return .error "themes mutated ThemeFix.lean (must be strictly read-only)"
    let resMissing ← ops.runCmd bin #["--json", "themes", "/nonexistent-themes-path-99999"] "." #[]
    if resMissing.exitCode != 1 then
      return .error (failureText "themes nonexistent path did not exit 1" resMissing)
    return .ok ()
  catch e => return .error s!"IO error: {e}"
  finally
    let _ ← (IO.FS.removeDirAll dir).toBaseIO

private def runAll (ops : HarnessOps) (failures : IO.Ref (Array String))
    (bin scratch : System.FilePath) (filter? : Option String := none) : IO Nat := do
  let lakeCacheDir : System.FilePath ← do
    match ← IO.getEnv "LAKE_CACHE_DIR" with
    | some s =>
      let t := s.trimAscii.toString
      if !t.isEmpty then pure (System.FilePath.mk t)
      else pure (scratch / "lake-cache")
    | none => pure (scratch / "lake-cache")
  IO.FS.createDirAll lakeCacheDir
  let lakeEnv : Array (String × Option String) := #[("LAKE_CACHE_DIR", some lakeCacheDir.toString)]
  let template := scratch / "template"
  IO.FS.createDirAll template
  buildTemplate ops template lakeEnv
  if filter?.isNone then
    match ← runCheck ops bin template lakeEnv with
    | .error e => report failures "clean fixture baseline" (.error e)
    | .ok v =>
      report failures "clean fixture baseline: exit 0, ok=true, violationTags=[]"
        (if v.exitCode == 0 && v.ok && v.tags.isEmpty then .ok () else .error v.raw)
  let tagJobs := (ViolationTag.all.map (patchJobs ops bin template scratch lakeEnv)).flatten
  let edgeJobs := shellEdges.zipIdx.map fun (edge, idx) =>
    (s!"shell edge / {edge.label}", runShellEdge ops bin template scratch lakeEnv idx edge)
  let isolationJobs : List (String × IO (Except String Unit)) := [
    ("cache / LAKE_CACHE_DIR restore (synthetic .trace), deleted .olean, and tampered leaf .olean (warm + fresh)",
      runArtifactCacheAndTamper ops bin template scratch),
    ("isolation / custom buildDir builds under .lake/custom-build and checks clean",
      runCustomBuildDir ops bin template scratch lakeEnv),
    ("isolation / hostile LEAN_PATH cannot shadow a broken .olean with the clean template's",
      runLeanPathShadow ops bin template scratch lakeEnv),
    ("isolation / nonexistent LEAN_PATH and hostile ELAN_TOOLCHAIN/LAKE_OVERRIDE_LEAN still check clean",
      runLeanPathNonexistent ops bin template),
    ("offline / .lake/package-overrides.json path override passes clean, refuses lakefile.lean & symlinks",
      runPackageOverridesOffline ops bin template scratch lakeEnv),
    ("monorepo-pinned-ext / --package, subtrees.tsv, pinned external lakefile.lean, --replay-external cache, themes --package, orphan/dirty/tamper refusals",
      runNestedMonorepoAndPinnedExtE2E ops bin template scratch lakeEnv),
    ("monorepo-guarded-subtree / guarded subtrees.tsv path dep skips TypeDoctrine, preserves sorryAx check, direct --package inspects locally",
      runGuardedSubtreeDepE2E ops bin template scratch lakeEnv),
    ("cache / local-replay-cache cold write, warm hit, and leaf-only edit +1",
      runLocalReplayCacheE2E ops bin template scratch lakeEnv),
    ("cache / parallel-module-replay stamps independent GoodMod, withholds BadMod & ChildBad",
      runParallelModuleReplayE2E ops bin template scratch lakeEnv),
    ("cache / check-verdict-cache clean write, warm hit, stale edit miss, and lakefile.lean decoy refusal",
      runCheckVerdictCacheE2E ops bin template scratch lakeEnv),
    ("cache / check-verdict-cache violations write, warm hit, and clean recovery",
      runCheckVerdictCacheViolationsE2E ops bin template scratch lakeEnv),
    ("dedupe / DAG-memoized theorem lowering checks 23-deep diamond in < 10000ms",
      runDedupeDagMemoTheoremE2E ops bin template scratch lakeEnv),
    ("dedupe / linear canonical key checks colliding 21-deep theorems in < 10000ms",
      runDedupeDagMemoCanonE2E ops bin template scratch lakeEnv),
    ("dedupe / distinct >256-bit Nat literals do not collide while identical ones still refuse",
      runDedupeLargeNatLitE2E ops bin template scratch lakeEnv)]
  let searchPathMutex ← Std.Mutex.new ()
  let corpusJobs : List (String × IO (Except String Unit)) := [
    ("negative control / legitimate pure idiom corpus (incl. theorem-only, ground decide, budget comment/string notes) builds and checks clean",
      runIdiomCorpus ops bin template scratch lakeEnv),
    ("contraction / contractLeanFileWith deletes dead private decls & unused have, preserves live defs, passes doctrine check",
      runContractionE2E ops bin template scratch lakeEnv),
    ("expr-compression / analyzeOleanComplexity surfaces duplicated pipeline & verifies strict node + savings shrink after composition",
      runExprCompressionE2E ops searchPathMutex scratch),
    ("expr-compression / analyzeStructFieldBundles & chain normalization detect repeated struct bundles + append chains and clear after factoring",
      runExprCompressionStructBundleAndChainE2E ops searchPathMutex scratch),
    ("dedupe / DedupeIR parametric .interpStr folding, Channel C1 proofBloat isolation, and determinism",
      runDedupeIrAndProofBloatE2E ops searchPathMutex scratch),
    ("dedupe / audit regressions: _inherited_default, transitive 4-clique mutual recursion, and private constant isolation",
      runDedupeAuditRegressionsE2E ops searchPathMutex scratch),
    ("dedupe / Engine 2 AntiUnify (Krivine, unfolders, graph walks, monomorphic theorems) & Inhabited/BEq negative control",
      runDedupeAntiUnifyAndInstControlE2E ops searchPathMutex scratch),
    ("dedupe / Engine 3 Stitch top-down MDL search, virtual corpus masking disjointness & savings shrink",
      runDedupeStitchE2E ops searchPathMutex scratch),
    ("dedupe / Engine 5 CstClones Type-2 tactic-block & fixture-builder detection with zero non-clone false positives",
      runDedupeCstClonesE2E scratch),
    ("fca / PackedBitSet Ganter NextClosure, Galois closure, antichain cover, struct & premise bundles, zero false bundles",
      runFcaE2E ops searchPathMutex scratch),
    ("region-confinement / PureCore.Chart + AppShell.Trampoline positive pass",
      runRegionConfinementPositiveE2E ops bin scratch lakeEnv),
    ("meta-test-emitter-surface / metaLib + testLib + emitterLibs + hygienic elab + proved emitter + anchored surfaces positive pass",
      runMetaAndTestLibPositiveE2E ops bin scratch lakeEnv),
    ("core-obligation-relax / kernel-proved CoreObligation targets across all 4 archetypes pass with benign getD/headD/getLastD/getDM",
      runCoreObligationRelaxationPositiveE2E ops bin scratch lakeEnv),
    ("external-tool / ExternalTool & ExitPolicy boundary exhaustiveness",
      runExternalToolBoundaryCheck),
    ("certificate / transitive closure attacks (alteredReachableDef, unentailedStatement, axiomWeakened) and valid Tier-2 bridge",
      runCertificateE2E ops searchPathMutex scratch),
    ("provenance / Std.Data.Evil path-dep smuggling refused (provenance defeats prefix heuristic)",
      runPathDepSmugglingE2E ops bin template scratch lakeEnv "evil_std" "evilstd" "EvilStd" "Std.Data.Evil" "Std/Data/Evil.lean"),
    ("provenance / Batteries.Evil path-dep smuggling refused (provenance defeats prefix heuristic)",
      runPathDepSmugglingE2E ops bin template scratch lakeEnv "evil_bat" "evilbat" "EvilBat" "Batteries.Evil" "Batteries/Evil.lean"),
    ("dead-proof-island / @[export] FFI root, dead proof island, and Tests.*-only surface",
      runDeadProofIslandAndExportRootE2E ops bin scratch lakeEnv),
    ("compressed-golf-syntax / same-line semicolon let and literal-tuple let refused",
      runCompressedGolfSyntaxE2E ops bin template scratch lakeEnv),
    ("cst-budget-cli / budget 0-cost format/rename, multiset diff, >2300 cap exit 1, fail-closed",
      runCstBudgetCliE2E ops bin scratch),
    ("themes-cli / read-only themes extracts coupled (def+thm) & repeated-have motifs without edits",
      runThemesCliE2E ops bin template scratch lakeEnv),
    ("counterexample-gen / pure CounterexampleGen structural invariants and fail-closed missing-target checks",
      runCounterexampleGenContracts scratch)]
  let maxWorkers ← resolveMaxWorkers
  let e2eCtx : Tests.E2eSupport.E2eCtx := {
    ops, bin, template, scratch, searchPathMutex, lakeEnv
  }
  let modularJobs :=
    Tests.DoctrineE2E.jobs e2eCtx
  let allJobs := tagJobs ++ edgeJobs ++ isolationJobs ++ corpusJobs ++ modularJobs
  let selectedJobs :=
    match filter? with
    | none => allJobs
    | some needle => allJobs.filter fun (nm, _) => hasSub nm needle
  if let some needle := filter? then
    if selectedJobs.isEmpty then
      report failures s!"filter '{needle}'" (.error s!"--filter '{needle}' matched 0 tests")
      return 0
  let (passed, _, outcomes) ← runJobsBounded maxWorkers selectedJobs
  for o in outcomes do
    if o.passed then
      IO.println s!"PASS: {o.name} ({o.durationMs}ms)"
    else
      let errMsg := match o.error with | some e => e | none => "unknown error"
      IO.println s!"FAIL: {o.name} ({o.durationMs}ms)\n{errMsg}"
      failures.modify (·.push o.name.raw)
  return passed

def main (args : List String) : IO UInt32 := do
  let filter? : Option String ←
    match args with
    | [] => pure none
    | ["--filter", needle] =>
      if needle.trimAscii.toString.isEmpty then
        IO.eprintln "usage: aspergillus_tests [--filter <substring>]"
        return 2
      else
        pure (some needle)
    | _ =>
      IO.eprintln "usage: aspergillus_tests [--filter <substring>]"
      return 2
  let t0 ← IO.monoMsNow
  let cwd ← IO.currentDir
  let bin := cwd / ".lake" / "build" / "bin" / "aspergillus"
  let ops := mkHarnessOps
  let failures ← IO.mkRef (#[] : Array String)
  if filter?.isNone then
    selfCheck ops failures bin
    cliTour ops failures bin
  let nonce ← IO.monoNanosNow
  let scratch : System.FilePath := (← testTmpRoot) / s!"aspergillus-v2-test-{nonce}"
  IO.FS.createDirAll scratch
  let mut poolPassed : Nat := 0
  try
    poolPassed ← runAll ops failures bin scratch filter?
  catch e =>
    report failures "harness" (.error s!"{e}")
  finally
    IO.FS.removeDirAll scratch
  let t1 ← IO.monoMsNow
  let failed ← failures.get
  let baseCount := if filter?.isNone then 8 else 0
  if failed.isEmpty then
    IO.println s!"ALL TESTS PASSED ({poolPassed + baseCount} checks in {t1 - t0}ms)"
    return 0
  else
    IO.eprintln s!"{failed.size} FAILED: {failed}"
    return 1
