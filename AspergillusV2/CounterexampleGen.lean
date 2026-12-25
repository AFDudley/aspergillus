import AspergillusV2.Types.Values
import AspergillusV2.Types.Domain
import AspergillusV2.TypeDoctrine

/-!
  Pure programmatic `CounterexamplePlan` generator (`AspergillusV2.CounterexampleGen`).
  - Zero `IO`, zero `Lean.Json`, zero `partial`, zero `sorry`, zero `unsafe`, zero arbitrary fuel.
  - Zero raw primitives (`String`, `Nat`, `Bool`, `Option`, `ByteArray`, ...) in any `structure`
    or `inductive` field.
  - Zero `!`, `getD`, `headD`, `getLastD`, `getDM`, or `panic*`.
  - Derives every target module and file path structurally from `BuildGraphSnapshot` rather than
    hardcoding one fixture directory's names.
  - Exhaustive over every `ViolationTag` constructor (zero `_ =>` wildcard under
    `warningAsError = true`).
  - Standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace AspergillusV2.CounterexampleGen

open AspergillusV2.Types.Values
open AspergillusV2.Types.Domain
open AspergillusV2.TypeDoctrine

/-! ### Section 1: Closed Domain Types (Zero Raw Primitives) -/

/-- Closed filesystem edit operation emitted inside a `CounterexamplePlan`. -/
inductive CounterexampleEditKind where
  | appendFile
  | prependFile
  | writeFile
  | deleteFile
  deriving Repr, BEq, DecidableEq

/-- One relative-path filesystem edit inside a `CounterexamplePlan` (zero raw primitives). -/
structure CounterexampleEdit where
  relPath : NonEmptyText
  kind    : CounterexampleEditKind
  content : NonEmptyText
  deriving Repr, BEq, DecidableEq

/-- Closed execution expectation for a `CounterexamplePlan`. -/
inductive CounterexampleExpectation where
  | binary
  | environmentOnly (reason : NonEmptyText)
  deriving Repr, BEq, DecidableEq

/-- Complete declarative counterexample plan for a single `ViolationTag` (zero raw primitives). -/
structure CounterexamplePlan where
  tag         : ViolationTag
  label       : NonEmptyText
  expectation : CounterexampleExpectation
  edits       : List CounterexampleEdit
  deriving Repr, BEq, DecidableEq

/-- Tag-free payload returned by the exhaustive per-constructor table so
    `generateCounterexamplePlan` preserves `tag` by construction. -/
private structure CounterexamplePlanSpec where
  label       : NonEmptyText
  expectation : CounterexampleExpectation
  edits       : List CounterexampleEdit
  deriving Repr, BEq, DecidableEq

/-! ### Section 2: Structural Path & Snapshot Helpers -/

private def moduleToRelPath (modName : NonEmptyText) : NonEmptyText :=
  NonEmptyText.ofOr "Module.lean" (modName.raw.replace "." "/" ++ ".lean")

private def findLibByPkg (snap : BuildGraphSnapshot) (pkg : PackageName) :
    Option LibTargetSnapshot :=
  snap.libs.find? (fun l => l.name.raw == pkg.rawOrEmpty)

private def libRootModule (lib : LibTargetSnapshot) : NonEmptyText :=
  match lib.roots with
  | r :: _ => r
  | [] =>
    match lib.modules with
    | m :: _ => m
    | []     => lib.name

private def pureLib (snap : BuildGraphSnapshot) : Option LibTargetSnapshot :=
  let ex := snap.exophial
  let isDomainCandidate (l : LibTargetSnapshot) : Bool :=
    l.name.raw != ex.inspectionLib.rawOrEmpty &&
    l.name.raw != ex.shellLib.rawOrEmpty &&
    l.name.raw != ex.metaLib.rawOrEmpty &&
    l.name.raw != ex.testLib.rawOrEmpty
  match snap.libs.find? isDomainCandidate with
  | some l => some l
  | none =>
    match findLibByPkg snap ex.inspectionLib with
    | some l => some l
    | none   => snap.libs.head?

private def pureModName (snap : BuildGraphSnapshot) : NonEmptyText :=
  match pureLib snap with
  | some l => libRootModule l
  | none   => NonEmptyText.ofLiteral "PureCore"

private def pureFile (snap : BuildGraphSnapshot) : NonEmptyText :=
  moduleToRelPath (pureModName snap)

private def valuesFile (snap : BuildGraphSnapshot) : NonEmptyText :=
  let modName := NonEmptyText.prepend (pureModName snap) ".Types.Values"
  moduleToRelPath modName

private def inspectModName (snap : BuildGraphSnapshot) : NonEmptyText :=
  match findLibByPkg snap snap.exophial.inspectionLib with
  | some l => libRootModule l
  | none   => pureModName snap

private def inspectFile (snap : BuildGraphSnapshot) : NonEmptyText :=
  moduleToRelPath (inspectModName snap)

private def shellModName (snap : BuildGraphSnapshot) : NonEmptyText :=
  match findLibByPkg snap snap.exophial.shellLib with
  | some l => libRootModule l
  | none   => NonEmptyText.ofLiteral "AppShell"

private def shellFile (snap : BuildGraphSnapshot) : NonEmptyText :=
  moduleToRelPath (shellModName snap)

private def prodExe (snap : BuildGraphSnapshot) : Option ExeTargetSnapshot :=
  match snap.testDriver with
  | .unnamed  => snap.exes.head?
  | .named td => snap.exes.find? (fun e => e.name != td)

private def exeFile (snap : BuildGraphSnapshot) : NonEmptyText :=
  match prodExe snap with
  | some e => moduleToRelPath e.root
  | none   => NonEmptyText.ofLiteral "Main.lean"

private def testExe (snap : BuildGraphSnapshot) : Option ExeTargetSnapshot :=
  match snap.testDriver with
  | .unnamed  => none
  | .named td => snap.exes.find? (fun e => e.name == td)

private def testFile (snap : BuildGraphSnapshot) : NonEmptyText :=
  match testExe snap with
  | some e => moduleToRelPath e.root
  | none   => NonEmptyText.ofLiteral "Tests/Main.lean"

private def lakefileRel : NonEmptyText :=
  NonEmptyText.ofLiteral "lakefile.toml"

private def invariantsRel : NonEmptyText :=
  NonEmptyText.ofLiteral "docs/invariants.md"

private def mkEdit (relPath : NonEmptyText) (kind : CounterexampleEditKind) (content : String) :
    CounterexampleEdit :=
  { relPath := relPath
    kind    := kind
    content := NonEmptyText.ofOr "<edit>" content }

private def mkBinarySpec (label : String) (edits : List CounterexampleEdit) :
    CounterexamplePlanSpec :=
  { label       := NonEmptyText.ofOr "<counterexample>" label
    expectation := .binary
    edits       := edits }

private def mkEnvOnlySpec (label : String) (reason : String) : CounterexamplePlanSpec :=
  { label       := NonEmptyText.ofOr "<counterexample>" label
    expectation := .environmentOnly (NonEmptyText.ofOr "environment-only" reason)
    edits       := [] }

private def renderTomlStringList (items : List NonEmptyText) : String :=
  "[" ++ ", ".intercalate (items.map fun x => "\"" ++ x.raw ++ "\"") ++ "]"

private def renderOptionalTomlEntry (key : String) : PackageName → List String
  | .unnamed  => []
  | .named nm => [s!"{key} = \"{nm.raw}\""]

private def renderOptionalModEntry (key : String) : OptionalModuleName → List String
  | .none      => []
  | .some modN => [s!"{key} = \"{modN.raw}\""]

private def renderLakefileWithExtras (snap : BuildGraphSnapshot)
    (testDriverOverride : String) (warningAsErrorValue : String)
    (extraExoLines : List String := [])
    (extraLibs : List (String × List String) := [])
    (extraBoundaryEnums : List String := []) : String :=
  let pkgName :=
    match snap.packageName with
    | .named nm => nm.raw
    | .unnamed  => "pkg"
  let headerLines := [
    s!"name = \"{pkgName}\"",
    s!"defaultTargets = {renderTomlStringList snap.defaultTargets}"
  ] ++ (if testDriverOverride.isEmpty then [] else [s!"testDriver = \"{testDriverOverride}\""]) ++ [
    "enableArtifactCache = true",
    "restoreAllArtifacts = true"
  ]
  let leanOptBlock :=
    "[leanOptions]\n" ++
    "autoImplicit = false\n" ++
    "relaxedAutoImplicit = false\n" ++
    s!"warningAsError = {warningAsErrorValue}"
  let ex := snap.exophial
  let parseOpt (s : String) : Option NonEmptyText :=
    match NonEmptyText.parse s with
    | .ok ne   => some ne
    | .error _ => none
  let mergedBoundaryEnums :=
    ex.boundaryEnums ++ extraBoundaryEnums.filterMap parseOpt
  let exoLines :=
    renderOptionalTomlEntry "inspectionLib" ex.inspectionLib ++
    renderOptionalTomlEntry "shellLib" ex.shellLib ++
    renderOptionalTomlEntry "metaLib" ex.metaLib ++
    renderOptionalTomlEntry "testLib" ex.testLib ++
    renderOptionalModEntry "chartModule" ex.chartModule ++
    renderOptionalModEntry "trampolineModule" ex.trampolineModule ++
    renderOptionalModEntry "testHarnessModule" ex.testHarnessModule ++
    renderOptionalModEntry "canonicalCounterexampleDecl" ex.canonicalCounterexampleDecl ++
    (if ex.emitterLibs.isEmpty then [] else [s!"emitterLibs = {renderTomlStringList ex.emitterLibs}"]) ++
    (if mergedBoundaryEnums.isEmpty then [] else [s!"boundaryEnums = {renderTomlStringList mergedBoundaryEnums}"]) ++
    extraExoLines
  let exoBlocks := if exoLines.isEmpty then [] else ["[exophial]\n" ++ "\n".intercalate exoLines]
  let libBlocks :=
    (snap.libs.map fun l =>
      let rootsLine :=
        if l.roots.isEmpty then ""
        else s!"\nroots = {renderTomlStringList l.roots}"
      s!"[[lean_lib]]\nname = \"{l.name.raw}\"{rootsLine}") ++
    (extraLibs.map fun (libName, roots) =>
      let rootItems := roots.filterMap parseOpt
      let rootsLine :=
        if rootItems.isEmpty then ""
        else s!"\nroots = {renderTomlStringList rootItems}"
      s!"[[lean_lib]]\nname = \"{libName}\"{rootsLine}")
  let exeBlocks := snap.exes.map fun e =>
    s!"[[lean_exe]]\nname = \"{e.name.raw}\"\nroot = \"{e.root.raw}\""
  "\n\n".intercalate (["\n".intercalate headerLines, leanOptBlock] ++ exoBlocks ++ libBlocks ++ exeBlocks) ++ "\n"

private def renderLakefileFromSnapshot (snap : BuildGraphSnapshot)
    (testDriverOverride : String) (warningAsErrorValue : String) : String :=
  renderLakefileWithExtras snap testDriverOverride warningAsErrorValue

private def testDriverRaw (snap : BuildGraphSnapshot) : String :=
  match snap.testDriver with
  | .named td => td.raw
  | .unnamed  => ""

/-! ### Section 3: Exhaustive Programmatic Generator (Zero Wildcards) -/

private def counterexamplePlanSpec (snap : BuildGraphSnapshot) :
    ViolationTag → CounterexamplePlanSpec
  | .sorryInDeclaration =>
    mkEnvOnlySpec
      "sorryAx refused in environment-only probe"
      "strict warningAsError=true and closed leanOptions allowlist prevent sorryAx from compiling via lake build"
  | .unsafeInPureCore =>
    mkBinarySpec
      "unsafe def in pure core root module"
      [mkEdit (pureFile snap) .appendFile "\nunsafe def aspCeUnsafeZero : Nat := 0\n"]
  | .nonStandardAxiom =>
    mkBinarySpec
      "custom axiom in pure core root module"
      [mkEdit (pureFile snap) .appendFile "\naxiom aspCeCustomAxiom : False\n"]
  | .ioInPureCore =>
    mkBinarySpec
      "IO action in pure core root module"
      [mkEdit (pureFile snap) .appendFile "\ndef aspCeIoAction : IO Unit := pure ()\n"]
  | .jsonInPureCore =>
    mkBinarySpec
      "Lean.Json usage in inspection pure module"
      [mkEdit (inspectFile snap) .writeFile
        "import Lean.Data.Json\n\nnamespace AspCeJson\ndef jsonNull : Lean.Json := Lean.Json.null\nend AspCeJson\n"]
  | .rawPrimitiveInDomainType =>
    mkBinarySpec
      "raw Nat structure field in pure core root module"
      [mkEdit (pureFile snap) .appendFile "\nstructure AspCeRawNat where\n  n : Nat\n"]
  | .unvalidatedValueWrapper =>
    let valuesMod := NonEmptyText.prepend (pureModName snap) ".Types.Values"
    mkBinarySpec
      "public bare wrapper in Types.Values module"
      [mkEdit (valuesFile snap) .writeFile
        "structure AspCeBareWrapper where\n  raw : Nat\n",
       mkEdit (pureFile snap) .prependFile s!"import {valuesMod.raw}\n"]
  | .pureImportsShell =>
    mkBinarySpec
      "inspection pure module imports shell module"
      [mkEdit (inspectFile snap) .writeFile
        s!"import {(shellModName snap).raw}\n\nnamespace AspCePureImportsShell\ndef marker : Nat := 1\nend AspCePureImportsShell\n"]
  | .pureImportsLeanCompiler =>
    mkBinarySpec
      "pure core module imports Lean.Data.Json"
      [mkEdit (pureFile snap) .prependFile "import Lean.Data.Json\n"]
  | .unauthorizedSubprocess =>
    mkBinarySpec
      "IO.Process.output in production exe root module"
      [mkEdit (exeFile snap) .appendFile
        "\ndef aspCeRogueSubproc : IO UInt32 := do\n  let out ← IO.Process.output { cmd := \"true\" }\n  pure out.exitCode\n"]
  | .shellBypassesRegion =>
    let chartMod := NonEmptyText.prepend (pureModName snap) ".Chart"
    let trampMod := NonEmptyText.prepend (shellModName snap) ".Trampoline"
    mkBinarySpec
      "public IO UInt32 runner in shell module outside trampoline"
      [mkEdit lakefileRel .writeFile
        (renderLakefileWithExtras snap (testDriverRaw snap) "true"
          [s!"chartModule = \"{chartMod.raw}\"", s!"trampolineModule = \"{trampMod.raw}\""]),
       mkEdit (moduleToRelPath chartMod) .writeFile
        (s!"namespace {chartMod.raw}\n\n" ++
         "inductive Phase where\n  | ready\n  | done\n\n" ++
         "structure Region where\n  phase : Phase\n\n" ++
         "def step : Region → Region\n  | ⟨.ready⟩ => ⟨.done⟩\n  | ⟨.done⟩ => ⟨.done⟩\n\n" ++
         s!"end {chartMod.raw}\n"),
       mkEdit (pureFile snap) .prependFile s!"import {chartMod.raw}\n",
       mkEdit (moduleToRelPath trampMod) .writeFile
        (s!"import {chartMod.raw}\n\nnamespace {trampMod.raw}\n\n" ++
         "private def driveRegion : IO Bool := do\n" ++
         s!"  let r := {chartMod.raw}.step ⟨.ready⟩\n" ++
         "  match r.phase with\n" ++
         "  | .ready => pure false\n" ++
         "  | .done => pure true\n\n" ++
         "def run : IO UInt32 := do\n  let ok ← driveRegion\n  pure (if ok then 0 else 1)\n\n" ++
         s!"end {trampMod.raw}\n"),
       mkEdit (shellFile snap) .prependFile s!"import {trampMod.raw}\n",
       mkEdit (shellFile snap) .appendFile
        "\ndef aspCeShellBypassRunner : IO UInt32 := pure 0\n"]
  | .forbiddenEscapeHatch =>
    mkBinarySpec
      "List.head! escape hatch in pure core root module"
      [mkEdit (pureFile snap) .appendFile
        "\ndef aspCeHeadBang (xs : List Nat) : Nat := xs.head!\n"]
  | .unresolvedConstant =>
    mkEnvOnlySpec
      "ghost pure module absent from Lean.Environment"
      "lake build always imports every declared module; unresolvedConstant requires a mismatched Environment header"
  | .evalInPureSource =>
    mkBinarySpec
      "#eval command in pure core root module"
      [mkEdit (pureFile snap) .appendFile "\n#eval 1 + 1\n"]
  | .weakBuildOption =>
    mkBinarySpec
      "warningAsError weakened to false in lakefile.toml"
      [mkEdit lakefileRel .writeFile
        (renderLakefileFromSnapshot snap (testDriverRaw snap) "false")]
  | .invalidBuildGraph =>
    mkBinarySpec
      "testDriver points to missing executable in lakefile.toml"
      [mkEdit lakefileRel .writeFile
        (renderLakefileFromSnapshot snap "asp_ce_missing_exe" "true")]
  | .invalidConceptDocstring =>
    mkBinarySpec
      "Concept docstring subject mismatch in pure core root module"
      [mkEdit (pureFile snap) .appendFile
        "\n/-- Concept: Mismatch is a thing. -/\ndef aspCeWrongConcept : Nat := 1\n"]
  | .reexportWrapperTheorem =>
    mkBinarySpec
      "theorem wrapping core Nat.add_zero in pure core root module"
      [mkEdit (pureFile snap) .appendFile
        "\ntheorem aspCeReexportCore (n : Nat) : n + 0 = n := Nat.add_zero n\n"]
  | .trivialCasesRflRestatement =>
    mkBinarySpec
      "cases <;> rfl restatement in pure core root module"
      [mkEdit (pureFile snap) .appendFile
        ("\ninductive AspCeDir where\n  | left\n  | right\n\n" ++
         "def AspCeDir.flip : AspCeDir → AspCeDir\n  | .left => .right\n  | .right => .left\n\n" ++
         "theorem aspCeCasesRfl (d : AspCeDir) : d.flip.flip = d := by\n  cases d <;> rfl\n")]
  | .echoingOrHardcodedNegationHyp =>
    mkBinarySpec
      "echoing guard hypothesis in pure core root module"
      [mkEdit (pureFile snap) .appendFile
        ("\ndef aspCeGuardEcho (n : Nat) : Nat := if n > 5 then 1 else 0\n\n" ++
         "theorem aspCeEchoHyp (n : Nat) (h : n > 5) : aspCeGuardEcho n = 1 := by\n  simp [aspCeGuardEcho, h]\n")]
  | .rawScalarIfChain =>
    mkBinarySpec
      "Nat == if/else-if chain of depth 3 in pure core root module"
      [mkEdit (pureFile snap) .appendFile
        "\ndef aspCeScalarChain (n : Nat) : Nat :=\n  if n == 1 then 10 else if n == 2 then 20 else if n == 3 then 30 else 0\n"]
  | .anonymousNestedConjProp =>
    mkBinarySpec
      "recursive Prop built as A ∧ (B ∧ True) in pure core root module"
      [mkEdit (pureFile snap) .appendFile
        "\ndef AspCeNestedConj : Nat → Prop\n  | 0 => True\n  | n + 1 => AspCeNestedConj n ∧ (n < 5 ∧ True)\n"]
  | .manualBitBlastOrMissingSimpApi =>
    mkBinarySpec
      "Nat.eq_of_testBit_eq manual case split in pure core root module"
      [mkEdit (pureFile snap) .appendFile
        ("\ntheorem aspCeBitBlast (a b : Nat) (h : ∀ i, a.testBit i = b.testBit i) : b = a := by\n" ++
         "  apply Eq.symm\n  apply Nat.eq_of_testBit_eq\n  intro i\n" ++
         "  by_cases _h1 : i = 0 <;> by_cases _h2 : i = 1 <;> by_cases _h3 : i = 2 <;> exact h i\n")]
  | .duplicateDefinition =>
    mkBinarySpec
      "alpha-equivalent pattern-matching defs in pure core root module"
      [mkEdit (pureFile snap) .appendFile
        ("\ninductive AspCeTag where\n  | a\n  | b\n\n" ++
         "def aspCeScoreA (t : AspCeTag) (n : Nat) : Nat :=\n  match t with\n  | .a => n * 2 + 1\n  | .b => n * 3 + 2\n\n" ++
         "def aspCeScoreB (u : AspCeTag) (m : Nat) : Nat :=\n  match u with\n  | .a => m * 2 + 1\n  | .b => m * 3 + 2\n")]
  | .duplicateTheoremStatement =>
    mkBinarySpec
      "duplicate public theorem statements in pure core root module"
      [mkEdit (pureFile snap) .appendFile
        ("\ntheorem aspCePubDupA (n : Nat) : n + 1 > 0 := by omega\n\n" ++
         "theorem aspCePubDupB (k : Nat) : k + 1 > 0 := Nat.succ_pos k\n")]
  | .aliasHypothesis =>
    mkBinarySpec
      "signature alias binder in pure core root module"
      [mkEdit (pureFile snap) .appendFile
        "\ntheorem aspCeSigAlias (x v : Nat) (_hv : v = x + 1) : v = x + 1 := _hv\n"]
  | .stringSplicedCodegen =>
    mkBinarySpec
      "runParserCategory + elabCommand splice in production exe root module"
      [mkEdit (exeFile snap) .writeFile
        ("import Lean\n\n" ++
         "def aspCeSplicedElab (nm : String) : Lean.Elab.Command.CommandElabM Unit := do\n" ++
         "  let env ← Lean.getEnv\n" ++
         "  match Lean.Parser.runParserCategory env `command (\"def \" ++ nm ++ \" : Nat := 1\") \"<spliced>\" with\n" ++
         "  | .ok stx => Lean.Elab.Command.elabCommand stx\n" ++
         "  | .error err => Lean.throwError err\n\n" ++
         "def main : IO UInt32 := pure 0\n")]
  | .budgetOverrideInSource =>
    mkBinarySpec
      "set_option maxHeartbeats override in pure core root module"
      [mkEdit (pureFile snap) .appendFile
        "\nset_option maxHeartbeats 4000000 in\ndef aspCeBigBudget : Nat := 1\n"]
  | .compressedGolfSyntax =>
    mkBinarySpec "same-line semicolon-chained let in pure core root module"
      [mkEdit (pureFile snap) .appendFile
        "\ndef aspCeGolfLet (n : Nat) : Nat :=\n  let x := n + 1; let y := x + 2; x + y\n"]
  | .unanchoredEmitter =>
    mkBinarySpec
      "unproved recursive AST emitter in pure core root module"
      [mkEdit (pureFile snap) .appendFile
        ("\ninductive AspCeExpr where\n  | leaf\n  | node (a b : AspCeExpr)\n\n" ++
         "def AspCeExpr.emit : AspCeExpr → String\n  | .leaf => \"x\"\n  | .node a b => \"(\" ++ a.emit ++ \",\" ++ b.emit ++ \")\"\n"),
       mkEdit (exeFile snap) .writeFile
        (s!"import {(pureModName snap).raw}\nimport {(shellModName snap).raw}\n\n" ++
         "def main : IO UInt32 := do\n  let _ := AspCeExpr.emit .leaf\n  pure 0\n")]
  | .deadParallelSurface =>
    mkBinarySpec
      "uncalled surface table over multi-constructor inductive in pure core"
      [mkEdit (pureFile snap) .appendFile
        ("\ninductive AspCeMode where\n  | fast\n  | slow\n\n" ++
         "def AspCeMode.label : AspCeMode → String\n  | .fast => \"fast\"\n  | .slow => \"slow\"\n")]
  | .testBypassesHarness =>
    mkBinarySpec
      "direct IO.Process.output in test driver root module"
      [mkEdit (testFile snap) .writeFile
        ("def aspCeRogueSubproc : IO UInt32 := do\n" ++
         "  let out ← IO.Process.output { cmd := \"true\" }\n" ++
         "  pure out.exitCode\n\n" ++
         "def main : IO UInt32 := aspCeRogueSubproc\n")]
  | .pureLogicInRuntimeTest =>
    mkBinarySpec
      "IO test running pure domain computation without runtime boundary"
      [mkEdit (pureFile snap) .appendFile
        "\ndef aspCePureStep (n : Nat) : Nat := n + 1\n",
       mkEdit (testFile snap) .writeFile
        (s!"import {(pureModName snap).raw}\n\n" ++
         "def aspCePureInIO : IO Bool := pure (aspCePureStep 1 == 2)\n\n" ++
         "def main : IO UInt32 := do\n  let _ ← aspCePureInIO\n  pure 0\n")]
  | .duplicateViolationWitness =>
    mkBinarySpec
      "two test functions witnessing the same ViolationTag code"
      [mkEdit lakefileRel .writeFile
        (renderLakefileWithExtras snap (testDriverRaw snap) "true"
          ["testLib = \"Tests\"", "testHarnessModule = \"Tests.Harness\""]
          [("Tests", ["Tests.Harness"])]),
       mkEdit (NonEmptyText.ofLiteral "Tests/Harness.lean") .writeFile
        ("namespace Tests.Harness\n\n" ++
         "def runTrue : IO UInt32 := do\n" ++
         "  let out ← IO.Process.output { cmd := \"true\" }\n" ++
         "  pure out.exitCode\n\n" ++
         "end Tests.Harness\n"),
       mkEdit (testFile snap) .writeFile
        ("import Tests.Harness\n\n" ++
         "def aspCeDupWitnessA : IO UInt32 := do\n  let _ := \"sorryInDeclaration\"\n  Tests.Harness.runTrue\n\n" ++
         "def aspCeDupWitnessB : IO UInt32 := do\n  let _ := \"sorryInDeclaration\"\n  Tests.Harness.runTrue\n\n" ++
         "def main : IO UInt32 := do\n  let _ ← aspCeDupWitnessA\n  aspCeDupWitnessB\n")]
  | .subsumedByKernelProof =>
    mkBinarySpec
      "ground example test in test driver root module"
      [mkEdit (pureFile snap) .appendFile
        ("\ninductive AspCeBit where\n  | zero\n  | one\n  deriving BEq, DecidableEq\n\n" ++
         "def AspCeBit.flip : AspCeBit → AspCeBit\n  | .zero => .one\n  | .one => .zero\n\n" ++
         "@[simp]\ntheorem AspCeBit.flip_flip (b : AspCeBit) : b.flip.flip = b := by\n  cases b <;> simp [AspCeBit.flip]\n"),
       mkEdit (testFile snap) .writeFile
        (s!"import {(pureModName snap).raw}\n\n" ++
         "theorem aspCeGroundExample : AspCeBit.flip .zero = .one := rfl\n\n" ++
         "def main : IO UInt32 := pure 0\n")]
  | .untestedBoundaryConstructor =>
    mkBinarySpec
      "boundary enum tested with only one constructor in test driver"
      [mkEdit lakefileRel .writeFile
        (renderLakefileWithExtras snap (testDriverRaw snap) "true" [] [] ["AspCeBoundaryCmd"]),
       mkEdit (pureFile snap) .appendFile
        "\ninductive AspCeBoundaryCmd where\n  | first\n  | second\n  deriving BEq, DecidableEq\n",
       mkEdit (testFile snap) .writeFile
        (s!"import {(pureModName snap).raw}\n\n" ++
         "def aspCeTestFirstOnly : IO UInt32 := do\n  let _ := AspCeBoundaryCmd.first\n  let _ ← IO.getEnv \"HOME\"\n  pure 0\n\n" ++
         "def main : IO UInt32 := aspCeTestFirstOnly\n")]
  | .disallowedFormForModuleRole =>
    mkBinarySpec
      "pure helper def in production exe root module"
      [mkEdit (exeFile snap) .appendFile
        "\ndef aspCeExePureHelper (n : Nat) : Nat := n + 1\n"]
  | .unreachableRuntimeDecl =>
    mkBinarySpec
      "uncalled private runtime def in pure core root module"
      [mkEdit (pureFile snap) .appendFile
        "\nprivate def aspCeDeadPrivate (n : Nat) : Nat := n + 1\n"]
  | .incompleteInvariantLedger =>
    mkBinarySpec
      "declared machine-clause in docs/invariants.md with zero Enforces bindings"
      [mkEdit invariantsRel .writeFile
        "# Invariants\n\n- **INV-CE-01** (`machine-clause`, rung: `Construction`): counterexample invariant.\n"]

/-- Generate a closed, structurally-derived `CounterexamplePlan` for any `ViolationTag`.
    Preserves `tag` by construction via `counterexamplePlanSpec`. -/
def generateCounterexamplePlan (snap : BuildGraphSnapshot) (tag : ViolationTag) :
    CounterexamplePlan :=
  let spec := counterexamplePlanSpec snap tag
  { tag         := tag
    label       := spec.label
    expectation := spec.expectation
    edits       := spec.edits }

/-- Generate `CounterexamplePlan` values for every constructor in `ViolationTag.all`. -/
def generateAllCounterexamplePlans (snap : BuildGraphSnapshot) : List CounterexamplePlan :=
  ViolationTag.all.map (generateCounterexamplePlan snap)

/-! ### Section 4: Kernel Completeness & Tag-Preservation Proofs -/

/-- Every generated plan carries the exact `ViolationTag` requested. -/
theorem generateCounterexamplePlan_tag_eq (snap : BuildGraphSnapshot) (tag : ViolationTag) :
    (generateCounterexamplePlan snap tag).tag = tag := rfl

/-- Every `ViolationTag` constructor has a generated plan in `generateAllCounterexamplePlans`. -/
theorem generateAllCounterexamplePlans_complete (snap : BuildGraphSnapshot) (tag : ViolationTag) :
    ∃ p ∈ generateAllCounterexamplePlans snap, p.tag = tag :=
  ⟨generateCounterexamplePlan snap tag,
    List.mem_map_of_mem (ViolationTag.mem_all tag),
    generateCounterexamplePlan_tag_eq snap tag⟩

/-- `generateAllCounterexamplePlans` produces exactly one plan per `ViolationTag.all` entry. -/
theorem generateAllCounterexamplePlans_length (snap : BuildGraphSnapshot) :
    (generateAllCounterexamplePlans snap).length = ViolationTag.all.length := by
  simp [generateAllCounterexamplePlans]

/-- Tags in `generateAllCounterexamplePlans` contain no duplicates. -/
theorem generateAllCounterexamplePlans_nodup_tags (snap : BuildGraphSnapshot) :
    ((generateAllCounterexamplePlans snap).map CounterexamplePlan.tag).Nodup := by
  unfold generateAllCounterexamplePlans
  rw [List.map_map]
  have hcomp : (CounterexamplePlan.tag ∘ generateCounterexamplePlan snap) = id := by
    funext tag
    exact generateCounterexamplePlan_tag_eq snap tag
  rw [hcomp, List.map_id]
  exact ViolationTag.all_nodup

end AspergillusV2.CounterexampleGen
