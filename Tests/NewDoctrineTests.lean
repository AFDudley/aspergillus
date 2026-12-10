import Lean

/-!
  Standalone real-binary / real-`lake build` E2E test suite for the 4 new `AspergillusV2`
  architectural doctrine classes (`Tests.NewDoctrineTests`):
  1. `metaLib` & `testLib` build-graph confinement (positive + 8 negative mutations),
  2. Unhygienic string-spliced codegen (`stringSplicedCodegen`, positive + negative),
  3. Resource-budget overrides in source (`budgetOverrideInSource`, 2 negatives + false-positive control),
  4. Unanchored emitters (`unanchoredEmitter`) & dead parallel surfaces (`deadParallelSurface`)
     (negatives + proved-emitter / `emitterLibs` / theorem-caller / entrypoint-caller positives).

  Self-contained: depends only on `Lean` (for `Lean.Json` parsing of `aspergillus --json check`
  output) and invokes the compiled `.lake/build/bin/aspergillus` binary on real Lean 4.35.0
  scratch repositories built with `lake build`.

  Ready to be imported and wired in 1 line from `Tests/Main.lean` via:
  - `Tests.NewDoctrineTests.runNewDoctrineTests : IO (Nat × Nat)`, or
  - `Tests.NewDoctrineTests.runNewDoctrineTestsWith bin scratch lakeEnv : IO (Nat × Nat)`, or
  - `Tests.NewDoctrineTests.newDoctrineTestJobs bin scratch lakeEnv`.
-/

namespace Tests.NewDoctrineTests

open Lean (Json)

/-! ### Scratch repository & subprocess helpers (matching `Tests/Main.lean` conventions) -/

/-- One filesystem edit applied to a scratch repository (paths relative to the repository root). -/
inductive FileEdit where
  | write (path : String) (content : String)
  | prepend (path : String) (content : String)
  | append (path : String) (content : String)
  /-- Replace every occurrence of `needle`; an absent needle fails the test immediately. -/
  | replace (path : String) (needle : String) (replacement : String)

/-- Parsed `aspergillus --json check` verdict. -/
structure Verdict where
  exitCode : UInt32
  ok       : Bool
  tags     : List String
  error    : String
  raw      : String

private def scrubbedEnv : Array (String × Option String) :=
  #[("LEAN_PATH", none), ("LEAN_SYSROOT", none), ("LEAN_SRC_PATH", none), ("LAKE", none),
    ("LAKE_HOME", none), ("LAKE_OVERRIDE_LEAN", none), ("LAKE_PKG_URL_MAP", none)]

private def hasSub (s sub : String) : Bool := (s.splitOn sub).length > 1

private def failureText (what : String) (o : IO.Process.Output) : String :=
  s!"{what} (exit {o.exitCode})\nstdout: {o.stdout}\nstderr: {o.stderr}"

private def runIn (dir : System.FilePath) (cmd : String) (args : Array String)
    (extraEnv : Array (String × Option String) := #[]) : IO IO.Process.Output :=
  IO.Process.output { cmd, args, cwd := some dir, env := scrubbedEnv ++ extraEnv }

private def mustSucceed (what : String) (o : IO.Process.Output) : IO Unit :=
  if o.exitCode != 0 then throw (IO.userError (failureText what o)) else pure ()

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

/-- Write files, initialize git, and run `lake build` on a pristine template repository once. -/
private def mkTempRepo (dir : System.FilePath) (files : List (String × String))
    (lakeEnv : Array (String × Option String)) : IO Unit := do
  IO.FS.createDirAll dir
  for (path, content) in files do
    applyEdit dir (.write path content)
  mustSucceed "git init" (← runIn dir "git" #["init", "-q", "."])
  mustSucceed "git add" (← runIn dir "git" #["add", "-A"])
  mustSucceed "git commit"
    (← runIn dir "git" #["-c", "user.email=t@example.com", "-c", "user.name=t", "commit", "-q", "-m", "fixture"])
  mustSucceed "template lake build" (← runIn dir "lake" #["build"] lakeEnv)

private def freshCopy (template dest : System.FilePath) : IO Unit := do
  mustSucceed "cp -a template" (← runIn "/" "cp" #["-a", template.toString, dest.toString])

private def resolveLakeEnv (scratch : System.FilePath) : IO (Array (String × Option String)) := do
  let lakeCacheDir : System.FilePath ← do
    match ← IO.getEnv "LAKE_CACHE_DIR" with
    | some s =>
      let t := s.trimAscii.toString
      if !t.isEmpty then pure (System.FilePath.mk t)
      else pure (scratch / "lake-cache")
    | none => pure (scratch / "lake-cache")
  IO.FS.createDirAll lakeCacheDir
  return #[("LAKE_CACHE_DIR", some lakeCacheDir.toString)]

/-- Invoke `<bin> --json check <dir>` and decode its JSON verdict. -/
def runAspergillusCheck (bin dir : System.FilePath)
    (env : Array (String × Option String) := #[]) : IO (Except String Verdict) := do
  let out ← IO.Process.output { cmd := bin.toString, args := #["--json", "check", dir.toString], env }
  match Json.parse out.stdout.trimAscii.toString with
  | .error e => pure (.error s!"invalid JSON ({e})\n{failureText "check" out}")
  | .ok j =>
    match j.getObjValAs? Bool "ok", j.getObjValAs? (Array String) "violationTags" with
    | .ok ok, .ok tags =>
      let err := match j.getObjValAs? String "error" with | .ok s => s | .error _ => ""
      pure (.ok { exitCode := out.exitCode, ok, tags := tags.toList, error := err, raw := out.stdout })
    | _, _ => pure (.error s!"JSON lacks ok/violationTags\n{failureText "check" out}")

private def expectClean (v : Verdict) : Except String Unit :=
  if v.exitCode == 0 && v.ok && v.tags.isEmpty then .ok ()
  else .error s!"expected clean pass (exit 0, ok=true, violationTags=[]), got exit={v.exitCode}, ok={v.ok}, tags={v.tags}\n{v.raw}"

private def expectRefusalTag (expectedTag : String) (v : Verdict) : Except String Unit :=
  if v.exitCode == 0 then .error s!"binary exited 0 (expected refusal '{expectedTag}')\n{v.raw}"
  else if v.ok then .error s!"ok=true despite refusal (expected '{expectedTag}')\n{v.raw}"
  else if !v.tags.contains expectedTag then
    .error s!"violationTags {v.tags} does not contain expected tag '{expectedTag}'\n{v.raw}"
  else .ok ()

private def expectRefusalAnyTag (allowed : List String) (v : Verdict) : Except String Unit :=
  if v.exitCode == 0 then .error s!"binary exited 0 (expected one of {allowed})\n{v.raw}"
  else if v.ok then .error s!"ok=true despite refusal (expected one of {allowed})\n{v.raw}"
  else if !(allowed.any fun t => v.tags.contains t) then
    .error s!"violationTags {v.tags} contains none of expected tags {allowed}\n{v.raw}"
  else .ok ()

/-- Clone `template` into `scratch / slug`, apply `edits`, compile with `lake build`, run
    `aspergillus --json check`, and evaluate `assertVerdict`. Cleans up the clone on exit. -/
private def runCase (bin template scratch : System.FilePath)
    (lakeEnv : Array (String × Option String)) (slug : String)
    (edits : List FileEdit) (assertVerdict : Verdict → Except String Unit) :
    IO (Except String Unit) := do
  let dir := scratch / slug
  try
    freshCopy template dir
    for e in edits do
      applyEdit dir e
    unless edits.isEmpty do
      let built ← runIn dir "lake" #["build"] lakeEnv
      if built.exitCode != 0 then
        return .error (failureText s!"fixture '{slug}' does not compile cleanly" built)
    match ← runAspergillusCheck bin dir lakeEnv with
    | .error e => return .error e
    | .ok v => return assertVerdict v
  catch e => return .error s!"IO error in '{slug}': {e}"
  finally
    let _ ← (IO.FS.removeDirAll dir).toBaseIO

/-! ### Fixture 1: `metaLib` & `testLib` confinement + `stringSplicedCodegen` + `budgetOverrideInSource` -/

private def metaTestBaseFiles : List (String × String) := [
  ("lean-toolchain", "leanprover/lean4:v4.35.0\n"),
  (".gitignore", ".lake/\n"),
  ("lakefile.toml", r##"name = "meta_test_fixture"
defaultTargets = ["Core", "Meta", "Tests", "AppShell", "fixture_app", "fixture_tests"]
testDriver = "fixture_tests"
enableArtifactCache = true
restoreAllArtifacts = true

[leanOptions]
autoImplicit = false
relaxedAutoImplicit = false
warningAsError = true

[exophial]
shellLib = "AppShell"
metaLib = "Meta"
testLib = "Tests"

[[lean_lib]]
name = "Core"

[[lean_lib]]
name = "Meta"

[[lean_lib]]
name = "Tests"

[[lean_lib]]
name = "AppShell"

[[lean_exe]]
name = "fixture_app"
root = "FixtureMain"

[[lean_exe]]
name = "fixture_tests"
root = "Tests.Main"
"##),
  ("Core/Types.lean", r##"/-! Pure core domain types. -/

namespace Core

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

end Core
"##),
  ("Core.lean", r##"import Core.Types

/-! Pure core root module. -/

namespace Core

def defaultColor : Color := Color.next .red

end Core
"##),
  ("Meta/Leaf.lean", r##"import Core.Types

/-! Clean leaf module inside `metaLib` (no `Lean` import, isolates `Core -> Meta` checks). -/

namespace Meta

def metaDefaultColor : Core.Color := Core.Color.green

end Meta
"##),
  ("Meta.lean", r##"import Lean
import Core.Types
import Meta.Leaf

/-! Hygienic syntax/elaboration inside `metaLib`. -/

namespace Meta

open Lean Elab Command

syntax (name := defNextColorCmd) "def_next_color " ident : command

@[command_elab defNextColorCmd]
def elabDefNextColor : CommandElab
  | `(def_next_color $id:ident) => do
    let cmd ← `(def $id : Core.Color := Core.Color.next Core.Color.red)
    elabCommand cmd
  | _ => throwUnsupportedSyntax

end Meta
"##),
  ("Tests/Helper.lean", r##"/-! Pure helper inside `testLib` (isolates `Core/Meta -> Tests` import checks). -/

namespace Tests

def testTag : Nat := 1

end Tests
"##),
  ("Tests.lean", r##"import Core
import Tests.Helper

/-! Test library checks using `#guard`. -/

namespace Tests

#guard Core.Color.next .red == .green
#guard Core.Color.next .green == .red
#guard testTag == 1

def verifyColor : Bool := Core.Color.next .red == .green

end Tests
"##),
  ("Tests/Main.lean", r##"import Tests

def main : IO UInt32 :=
  if Tests.verifyColor then pure 0 else pure 1
"##),
  ("AppShell.lean", "import AppShell.ExternalTool\n"),
  ("AppShell/ExternalTool.lean", r##"namespace AppShell.ExternalTool

def runTrue : IO UInt32 := do
  let out ← IO.Process.output { cmd := "true" }
  pure out.exitCode

end AppShell.ExternalTool
"##),
  ("FixtureMain.lean", r##"import AppShell
import Core

def main : IO UInt32 := do
  let _ := Core.defaultColor
  pure 0
"##)
]

/-! ### Fixture 2: `unanchoredEmitter` & `deadParallelSurface` -/

private def emitterSurfaceBaseFiles : List (String × String) := [
  ("lean-toolchain", "leanprover/lean4:v4.35.0\n"),
  (".gitignore", ".lake/\n"),
  ("lakefile.toml", r##"name = "emitter_surface_fixture"
defaultTargets = ["Core", "AppShell", "fixture_app", "fixture_tests"]
testDriver = "fixture_tests"
enableArtifactCache = true
restoreAllArtifacts = true

[leanOptions]
autoImplicit = false
relaxedAutoImplicit = false
warningAsError = true

[exophial]
shellLib = "AppShell"

[[lean_lib]]
name = "Core"

[[lean_lib]]
name = "AppShell"

[[lean_exe]]
name = "fixture_app"
root = "FixtureMain"

[[lean_exe]]
name = "fixture_tests"
root = "Tests.Main"
"##),
  ("Core/Types/Values.lean", r##"/-! Validated value wrappers for pure core. -/

namespace Core.Types.Values

structure NonEmptyText where
  private mk ::
  raw : String
  nonEmpty : raw ≠ ""

def NonEmptyText.ofLiteral (s : String) (h : s ≠ "" := by decide) : NonEmptyText :=
  ⟨s, h⟩

end Core.Types.Values
"##),
  ("Core.lean", r##"import Core.Types.Values

/-! Pure core root module. -/

namespace Core

inductive Flag where
  | off
  | on

def Flag.toggle : Flag → Flag
  | .off => .on
  | .on => .off

@[simp]
theorem Flag.toggle_toggle (f : Flag) : f.toggle.toggle = f := by
  cases f <;> simp [Flag.toggle]

end Core
"##),
  ("AppShell.lean", "import AppShell.ExternalTool\n"),
  ("AppShell/ExternalTool.lean", r##"namespace AppShell.ExternalTool

def runTrue : IO UInt32 := do
  let out ← IO.Process.output { cmd := "true" }
  pure out.exitCode

end AppShell.ExternalTool
"##),
  ("FixtureMain.lean", r##"import AppShell
import Core

def main : IO UInt32 := do
  let _ := Core.Flag.toggle .off
  pure 0
"##),
  ("Tests/Main.lean", "def main : IO UInt32 := pure 0\n")
]

private def miniAstModuleSrc (withProof : Bool) : String :=
  let body := r##"import Core.Types.Values

namespace Core.Ast

open Core.Types.Values

inductive MiniAst where
  | lit (v : NonEmptyText)
  | pair (a b : MiniAst)

def MiniAst.emit : MiniAst → String
  | .lit v => v.raw
  | .pair a b => "(" ++ a.emit ++ "," ++ b.emit ++ ")"
"##
  let proof := r##"
theorem MiniAst.emit_nonempty (a : MiniAst) : a.emit ≠ "" := by
  cases a with
  | lit v => exact v.nonEmpty
  | pair x y =>
    intro h
    have hlen := congrArg String.length h
    simp [MiniAst.emit] at hlen
"##
  body ++ (if withProof then proof else "") ++ "\nend Core.Ast\n"

private def coreEmitLibSrc : String := r##"import Core.Types.Values

namespace CoreEmit

open Core.Types.Values

inductive MiniAst where
  | lit (v : NonEmptyText)
  | pair (a b : MiniAst)

def MiniAst.emit : MiniAst → String
  | .lit v => v.raw
  | .pair a b => "(" ++ a.emit ++ "," ++ b.emit ++ ")"

end CoreEmit
"##

private def miniConstructModuleSrc (withTheorem : Bool) : String :=
  let body := r##"namespace Core.Surface

inductive MiniConstruct where
  | a
  | b

def MiniConstruct.toSurface : MiniConstruct → String
  | .a => "alpha"
  | .b => "beta"
"##
  let thm := r##"
theorem MiniConstruct.toSurface_nonempty (c : MiniConstruct) : c.toSurface ≠ "" := by
  cases c with
  | a => decide
  | b => decide
"##
  body ++ (if withTheorem then thm else "") ++ "\nend Core.Surface\n"

private def stringSplicedElabSnippet : String := r##"
syntax (name := defSplicedCmd) "def_spliced " ident : command

@[command_elab defSplicedCmd]
def elabDefSpliced : CommandElab
  | `(def_spliced $id:ident) => do
    let env ← getEnv
    let src := s!"def {id.getId} : Core.Color := Core.Color.red"
    match Lean.Parser.runParserCategory env `command src "<spliced>" with
    | .ok stx => elabCommand stx
    | .error err => throwError err
  | _ => throwUnsupportedSyntax
"##

/-! ### Test case catalog (all 4 new doctrine classes) -/

private structure TestCase where
  slug    : String
  label   : String
  edits   : List FileEdit
  check   : Verdict → Except String Unit

private def metaAndBudgetCases : List TestCase := [
  -- 1. metaLib & testLib Build-Graph Confinement
  { slug  := "meta-test-pos"
    label := "metaLib & testLib / positive: Core + hygienic Meta + #guard Tests passes clean"
    edits := []
    check := expectClean },
  { slug  := "meta-neg1-core-imports-meta"
    label := "metaLib & testLib / negative 1: Core imports Meta refused with pureImportsShell"
    edits := [.prepend "Core.lean" "import Meta.Leaf\n"]
    check := expectRefusalTag "pureImportsShell" },
  { slug  := "meta-neg2a-core-imports-tests"
    label := "metaLib & testLib / negative 2a: Core imports Tests (testLib) refused with pureImportsShell / invalidBuildGraph"
    edits := [.prepend "Core.lean" "import Tests.Helper\n"]
    check := expectRefusalAnyTag ["pureImportsShell", "invalidBuildGraph"] },
  { slug  := "meta-neg2b-meta-imports-tests"
    label := "metaLib & testLib / negative 2b: Meta imports Tests (testLib) refused with pureImportsShell / invalidBuildGraph"
    edits := [.prepend "Meta.lean" "import Tests.Helper\n"]
    check := expectRefusalAnyTag ["pureImportsShell", "invalidBuildGraph"] },
  { slug  := "meta-neg3a-meta-subprocess"
    label := "metaLib & testLib / negative 3a: Meta calls IO.Process.output refused with unauthorizedSubprocess"
    edits := [
      .replace "Meta.lean" "end Meta"
        "def metaRogueProc : IO UInt32 := do\n  let out ← IO.Process.output { cmd := \"true\" }\n  pure out.exitCode\n\nend Meta"
    ]
    check := expectRefusalTag "unauthorizedSubprocess" },
  { slug  := "meta-neg3b-meta-escape-hatch"
    label := "metaLib & testLib / negative 3b: Meta uses Option.getD refused with forbiddenEscapeHatch"
    edits := [
      .replace "Meta.lean" "end Meta"
        "def metaEscapeHatch (o : Option Nat) : Nat := o.getD 0\n\nend Meta"
    ]
    check := expectRefusalTag "forbiddenEscapeHatch" },
  { slug  := "meta-neg4a-overlapping-roots"
    label := "metaLib & testLib / negative 4a: overlapping roots between metaLib and Core refused with invalidBuildGraph"
    edits := [
      .replace "lakefile.toml" "name = \"Meta\"" "name = \"Meta\"\nroots = [\"Meta\", \"Core\"]"
    ]
    check := expectRefusalTag "invalidBuildGraph" },
  { slug  := "meta-neg4b-nonexistent-metaLib"
    label := "metaLib & testLib / negative 4b: nonexistent metaLib name refused with invalidBuildGraph"
    edits := [
      .replace "lakefile.toml" "metaLib = \"Meta\"" "metaLib = \"NoSuchMetaLib\""
    ]
    check := expectRefusalTag "invalidBuildGraph" },
  { slug  := "meta-neg4c-nonexistent-testLib"
    label := "metaLib & testLib / negative 4c: nonexistent testLib name refused with invalidBuildGraph"
    edits := [
      .replace "lakefile.toml" "testLib = \"Tests\"" "testLib = \"NoSuchTestLib\""
    ]
    check := expectRefusalTag "invalidBuildGraph" },

  -- 2. Unhygienic String-Spliced Codegen (`stringSplicedCodegen`)
  { slug  := "codegen-pos-hygienic"
    label := "stringSplicedCodegen / positive: typed `(...)` syntax quotation + elabCommand passes clean"
    edits := [
      .replace "Meta.lean" "end Meta" (
        "syntax (name := defRedColorCmd) \"def_red_color \" ident : command\n\n" ++
        "@[command_elab defRedColorCmd]\n" ++
        "def elabDefRedColor : CommandElab\n" ++
        "  | `(def_red_color $id:ident) => do\n" ++
        "    elabCommand (← `(def $id : Core.Color := Core.Color.red))\n" ++
        "  | _ => throwUnsupportedSyntax\n\nend Meta")
    ]
    check := expectClean },
  { slug  := "codegen-neg-string-spliced"
    label := "stringSplicedCodegen / negative: String formatting + runParserCategory + elabCommand refused with stringSplicedCodegen"
    edits := [
      .replace "Meta.lean" "end Meta" (stringSplicedElabSnippet ++ "\nend Meta")
    ]
    check := expectRefusalTag "stringSplicedCodegen" },

  -- 3. Resource-Budget Overrides (`budgetOverrideInSource`)
  { slug  := "budget-neg1-pure-core"
    label := "budgetOverrideInSource / negative 1: set_option maxHeartbeats in pure core refused with budgetOverrideInSource"
    edits := [
      .replace "Core.lean" "end Core"
        "set_option maxHeartbeats 4000000 in\ndef budgetCoreX : Nat := 1\n\nend Core"
    ]
    check := expectRefusalTag "budgetOverrideInSource" },
  { slug  := "budget-neg2-meta-lib"
    label := "budgetOverrideInSource / negative 2: set_option maxRecDepth in metaLib refused with budgetOverrideInSource"
    edits := [
      .replace "Meta.lean" "end Meta"
        "set_option maxRecDepth 2000 in\ndef elabFoo : CommandElabM Unit := pure ()\n\nend Meta"
    ]
    check := expectRefusalTag "budgetOverrideInSource" },
  { slug  := "budget-pos-comments-and-strings"
    label := "budgetOverrideInSource / positive: comments & string literals mentioning set_option maxHeartbeats have 0 false positives"
    edits := [
      .replace "Core.lean" "end Core" (
        "-- set_option maxHeartbeats 4000000\n" ++
        "/- set_option maxRecDepth 2000 -/\n" ++
        "def budgetDocNote : String := \"set_option maxHeartbeats 4000000\"\n\nend Core"),
      .replace "Meta.lean" "end Meta" (
        "-- set_option maxHeartbeats 4000000\n" ++
        "/- set_option maxRecDepth 2000 -/\n" ++
        "def metaBudgetDocNote : String := \"set_option maxHeartbeats 4000000\"\n\nend Meta"),
      .replace "FixtureMain.lean" "let _ := Core.defaultColor"
        "let _ := Core.defaultColor\n  let _ := Core.budgetDocNote"
    ]
    check := expectClean }
]

private def emitterAndSurfaceCases : List TestCase := [
  -- 4a. Unanchored Emitters (`unanchoredEmitter`)
  { slug  := "emitter-neg1-unanchored"
    label := "unanchoredEmitter / negative 1: recursive MiniAst.emit without theorem or emitterLibs refused with unanchoredEmitter"
    edits := [
      .write "Core/Ast.lean" (miniAstModuleSrc false),
      .prepend "Core.lean" "import Core.Ast\n",
      .write "FixtureMain.lean" (
        "import AppShell\nimport Core\n\ndef main : IO UInt32 := do\n" ++
        "  let sample := Core.Ast.MiniAst.lit (Core.Types.Values.NonEmptyText.ofLiteral \"x\")\n" ++
        "  let _ := Core.Ast.MiniAst.emit sample\n" ++
        "  pure 0\n")
    ]
    check := expectRefusalTag "unanchoredEmitter" },
  { slug  := "emitter-pos1a-proved"
    label := "unanchoredEmitter / positive 1a: kernel theorem MiniAst.emit_nonempty clears unanchoredEmitter"
    edits := [
      .write "Core/Ast.lean" (miniAstModuleSrc true),
      .prepend "Core.lean" "import Core.Ast\n",
      .write "FixtureMain.lean" (
        "import AppShell\nimport Core\n\ndef main : IO UInt32 := do\n" ++
        "  let sample := Core.Ast.MiniAst.lit (Core.Types.Values.NonEmptyText.ofLiteral \"x\")\n" ++
        "  let _ := Core.Ast.MiniAst.emit sample\n" ++
        "  pure 0\n")
    ]
    check := expectClean },
  { slug  := "emitter-pos1b-emitterLibs"
    label := "unanchoredEmitter / positive 1b: declaring emitter library in [exophial].emitterLibs clears unanchoredEmitter"
    edits := [
      .replace "lakefile.toml"
        "defaultTargets = [\"Core\", \"AppShell\", \"fixture_app\", \"fixture_tests\"]"
        "defaultTargets = [\"Core\", \"CoreEmit\", \"AppShell\", \"fixture_app\", \"fixture_tests\"]",
      .replace "lakefile.toml"
        "shellLib = \"AppShell\""
        "shellLib = \"AppShell\"\nemitterLibs = [\"CoreEmit\"]",
      .replace "lakefile.toml"
        "[[lean_lib]]\nname = \"AppShell\""
        "[[lean_lib]]\nname = \"CoreEmit\"\n\n[[lean_lib]]\nname = \"AppShell\"",
      .write "CoreEmit.lean" coreEmitLibSrc,
      .write "FixtureMain.lean" (
        "import AppShell\nimport Core\nimport CoreEmit\n\ndef main : IO UInt32 := do\n" ++
        "  let sample := CoreEmit.MiniAst.lit (Core.Types.Values.NonEmptyText.ofLiteral \"x\")\n" ++
        "  let _ := CoreEmit.MiniAst.emit sample\n" ++
        "  pure 0\n")
    ]
    check := expectClean },

  -- 4b. Dead Parallel Surfaces (`deadParallelSurface`)
  { slug  := "surface-neg2-dead-table"
    label := "deadParallelSurface / negative 2: MiniConstruct.toSurface with zero callers refused with deadParallelSurface"
    edits := [
      .write "Core/Surface.lean" (miniConstructModuleSrc false),
      .prepend "Core.lean" "import Core.Surface\n"
    ]
    check := expectRefusalTag "deadParallelSurface" },
  { slug  := "surface-pos2a-used-by-theorem"
    label := "deadParallelSurface / positive 2a: MiniConstruct.toSurface referenced by theorem passes clean"
    edits := [
      .write "Core/Surface.lean" (miniConstructModuleSrc true),
      .prepend "Core.lean" "import Core.Surface\n"
    ]
    check := expectClean },
  { slug  := "surface-pos2b-used-by-entrypoint"
    label := "deadParallelSurface / positive 2b: MiniConstruct.toSurface called by shell/exe entrypoint passes clean"
    edits := [
      .write "Core/Surface.lean" (miniConstructModuleSrc false),
      .prepend "Core.lean" "import Core.Surface\n",
      .write "FixtureMain.lean" (
        "import AppShell\nimport Core\n\ndef main : IO UInt32 := do\n" ++
        "  let _ := Core.Surface.MiniConstruct.toSurface .a\n" ++
        "  pure 0\n")
    ]
    check := expectClean }
]

/-! ### Concurrent wave runner & public entrypoints -/

/-- Build the 2 reusable fixture templates under `scratch` and return all labeled E2E jobs. -/
def newDoctrineTestJobs (bin scratch : System.FilePath)
    (lakeEnv : Array (String × Option String)) : IO (List (String × IO (Except String Unit))) := do
  let metaTemplate := scratch / "nd-template-meta-test"
  let emitTemplate := scratch / "nd-template-emitter-surface"
  mkTempRepo metaTemplate metaTestBaseFiles lakeEnv
  mkTempRepo emitTemplate emitterSurfaceBaseFiles lakeEnv
  let jobs1 := metaAndBudgetCases.map fun tc =>
    (tc.label, runCase bin metaTemplate scratch lakeEnv tc.slug tc.edits tc.check)
  let jobs2 := emitterAndSurfaceCases.map fun tc =>
    (tc.label, runCase bin emitTemplate scratch lakeEnv tc.slug tc.edits tc.check)
  return jobs1 ++ jobs2

/-- Run all new-doctrine E2E tests using caller-supplied `bin`, `scratch`, and `lakeEnv`.
    Prints `PASS:` / `FAIL:` lines matching `Tests/Main.lean` and returns `(passed, failed)`. -/
def runNewDoctrineTestsWith (bin scratch : System.FilePath)
    (lakeEnv : Array (String × Option String)) : IO (Nat × Nat) := do
  let jobs ← newDoctrineTestJobs bin scratch lakeEnv
  let passedRef ← IO.mkRef (0 : Nat)
  let failedRef ← IO.mkRef (0 : Nat)
  let width := 8
  let mut rest := jobs
  while !rest.isEmpty do
    let wave := rest.take width
    rest := rest.drop width
    let tasks ← wave.mapM fun (label, action) => do
      let t ← IO.asTask (prio := .dedicated) action
      pure (label, t)
    for (label, t) in tasks do
      match ← IO.wait t with
      | .ok (.ok ()) =>
        IO.println s!"PASS: {label}"
        passedRef.modify (· + 1)
      | .ok (.error e) =>
        IO.println s!"FAIL: {label}\n{e}"
        failedRef.modify (· + 1)
      | .error e =>
        IO.println s!"FAIL: {label}\nIO error: {e}"
        failedRef.modify (· + 1)
  return (← passedRef.get, ← failedRef.get)

/-- Standalone 0-argument entrypoint for 1-line integration in `Tests/Main.lean`.
    Returns `(passed, failed)` after creating and cleaning up an isolated scratch workspace. -/
def runNewDoctrineTests : IO (Nat × Nat) := do
  let cwd ← IO.currentDir
  let bin := cwd / ".lake" / "build" / "bin" / "aspergillus"
  let nonce ← IO.monoNanosNow
  let scratch : System.FilePath := s!"/tmp/aspergillus-new-doctrine-{nonce}"
  IO.FS.createDirAll scratch
  try
    let lakeEnv ← resolveLakeEnv scratch
    runNewDoctrineTestsWith bin scratch lakeEnv
  finally
    let _ ← (IO.FS.removeDirAll scratch).toBaseIO

end Tests.NewDoctrineTests
