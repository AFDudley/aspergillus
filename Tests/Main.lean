import Lean
import AspergillusV2.Types.NonEmpty
import AspergillusV2.Types.Values
import AspergillusV2.Types.Domain
import AspergillusV2.TypeDoctrine

/-!
  Real-surface end-to-end test suite for `aspergillus` v2 (`Tests.Main`).
  Design: `docs/the-mutation-check.md` Part 1.

  Every check runs the compiled `aspergillus` binary against a real Lean 4.35.0 scratch repository:
  * `counterexample : ViolationTag → Counterexample` is matched WITHOUT a wildcard, so adding a
    `ViolationTag` constructor without a counterexample breaks `lake build`
    (`warningAsError = true`); the loop iterates `ViolationTag.all` (kernel-proved complete).
  * A template repository is built once; each mutation runs on a fresh `cp -a` of it, so stale
    `.olean` / `.setup.json` state cannot leak between mutations.
  * Each mutated repository must pass `lake build` (exit 0), and the binary must then refuse with
    exactly `"violationTags" == [tag.code]`.
-/

open Lean (Json)
open AspergillusV2.Types
open AspergillusV2.Types.Values
open AspergillusV2.Types.Domain
open AspergillusV2.TypeDoctrine

/-! ### Mutation vocabulary (test-only; never part of `AspergillusV2`) -/

/-- One filesystem edit applied to a scratch repository (paths relative to the repository root). -/
inductive FileEdit where
  /-- Create or overwrite a file. -/
  | write (path : String) (content : String)
  | prepend (path : String) (content : String)
  | append (path : String) (content : String)
  /-- Replace every occurrence of `needle`; an absent needle is a harness bug and fails the run. -/
  | replace (path : String) (needle : String) (replacement : String)

/-- A minimal, labelled multi-file edit that must still compile and trip exactly one tag. -/
structure MutationPatch where
  label : String
  edits : NonEmpty FileEdit

/-- How a `ViolationTag` is demonstrated. -/
inductive Counterexample where
  /-- Every patch must compile and make the real binary report exactly this tag. -/
  | binary (patches : NonEmpty MutationPatch)
  /-- The tag is unreachable from any repository that `lake build` can produce, so it is
      demonstrated on a real `Lean.Environment` against the pure checker instead. -/
  | environmentOnly (why : String) (probe : IO (List ViolationKind))

private def one (label : String) (e : FileEdit) : MutationPatch :=
  { label, edits := NonEmpty.singleton e }

private def two (label : String) (e1 e2 : FileEdit) : MutationPatch :=
  { label, edits := ⟨e1, [e2]⟩ }

private def three (label : String) (e1 e2 e3 : FileEdit) : MutationPatch :=
  { label, edits := ⟨e1, [e2, e3]⟩ }

private def domainFile : String := "FixtureDomain.lean"
private def inspectFile : String := "FixtureInspect.lean"
private def mainFile : String := "FixtureMain.lean"
private def lakefile : String := "lakefile.toml"
private def valuesFile : String := "FixtureDomain/Types/Values.lean"

private def lakefileEdit (needle replacement : String) : MutationPatch :=
  one s!"lakefile.toml: {needle.replace "\n" "\\n"} → {replacement.replace "\n" "\\n"}"
    (.replace lakefile needle replacement)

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
    { name := NonEmptyText.ofLiteral "Ghost", roots := [ghost], modules := [ghost]
      leanOptions := [], moreLeanArgs := [], weakLeanArgs := [] }
  let snap : BuildGraphSnapshot :=
    { packageName := .unnamed, defaultTargets := [], testDriver := .unnamed
      inspectionLib := .unnamed, shellLib := .unnamed
      pkgLeanOptions := [strict "autoImplicit" "false", strict "relaxedAutoImplicit" "false",
                         strict "warningAsError" "true"]
      pkgMoreLeanArgs := [], pkgWeakLeanArgs := [], libs := [lib], exes := [] }
  pure (analyzeBuildGraphFromEnv snap env).violations

/-- Exhaustive (no wildcard): one explicit arm per `ViolationTag`. -/
def counterexample : ViolationTag → Counterexample
  | .sorryInDeclaration => .binary ⟨
      -- Lean warns on any declaration containing `sorryAx` (an error under `warningAsError`);
      -- `warn.sorry=false` lets the fixture elaborate so the doctrine check is what refuses it.
      two "sorryAx in pure theorem"
        (.replace lakefile "name = \"FixtureDomain\""
          "name = \"FixtureDomain\"\nmoreLeanArgs = [\"-Dwarn.sorry=false\"]")
        (.append domainFile "\ntheorem sorryTheorem : False := sorryAx False false\n"),
      [ one "sorryAx in production exe"
          (.append mainFile "\nset_option warn.sorry false in\ndef sorryDef : Nat := sorryAx Nat false\n") ]⟩
  | .unsafeInPureCore =>
    -- `@[csimp]` makes the compiler swap one definition for another: executed ≠ verified.
    let csimp :=
      "\ndef csimpSlow (n : Nat) : Nat := n\n\ndef csimpFast (n : Nat) : Nat := n\n\n" ++
      "@[csimp]\ntheorem csimpSlow_eq_csimpFast : @csimpSlow = @csimpFast := by\n  funext n\n  rfl\n"
    .binary ⟨
      one "unsafe def" (.append domainFile "\nunsafe def unsafeZero : Nat := 0\n"),
      [ one "@[extern]"
          (.append domainFile "\n@[extern \"lean_nat_add\"]\ndef externAdd (a b : Nat) : Nat := a + b\n"),
        one "@[implemented_by]"
          (.append domainFile "\ndef implZero : Nat := 0\n\n@[implemented_by implZero]\ndef implTarget : Nat := 1\n"),
        one "unsafe def in production exe" (.append mainFile "\nunsafe def unsafeZero : Nat := 0\n"),
        one "local @[csimp] in pure core" (.append domainFile csimp),
        one "local @[csimp] in production exe" (.append mainFile csimp) ]⟩
  | .nonStandardAxiom => .binary ⟨
      one "custom axiom in pure core" (.append domainFile "\naxiom customAxiom : False\n"),
      [ one "native_decide (Lean.ofReduceBool) in pure core"
          (.append domainFile "\ntheorem nativeFact : 2 + 2 = 4 := by native_decide\n"),
        one "custom axiom in production exe" (.append mainFile "\naxiom exeAxiom : False\n") ]⟩
  | .ioInPureCore => .binary ⟨
      one "IO action" (.append domainFile "\ndef ioAction : IO Unit := pure ()\n"),
      [ one "BaseIO action"
          (.append domainFile "\ndef baseAction : BaseIO Unit := pure ()\n"),
        one "EIO action in inspection lib"
          (.append inspectFile "\ndef eioAction : EIO String Nat := pure 1\n") ]⟩
  | .jsonInPureCore => .binary ⟨
      two "Lean.Json constant in inspection lib"
        (.prepend inspectFile "import Lean.Data.Json\n")
        (.append inspectFile "\ndef jsonNull : Lean.Json := Lean.Json.null\n"),
      [ two "Lean.toJson in inspection lib"
          (.prepend inspectFile "import Lean.Data.Json\n")
          (.append inspectFile "\ndef jsonNum : Lean.Json := Lean.toJson (1 : Nat)\n") ]⟩
  | .rawPrimitiveInDomainType => .binary ⟨
      one "Nat field" (.append domainFile "\nstructure RawNat where\n  n : Nat\n"),
      [ one "String constructor argument"
          (.append domainFile "\ninductive RawStr where\n  | mk (s : String)\n"),
        one "Option field"
          (.append domainFile "\nstructure RawOpt where\n  o : Option FixtureDomain.Color\n"),
        one "Bool field in inspection lib" (.append inspectFile "\nstructure RawBool where\n  b : Bool\n"),
        one "ByteArray field" (.append domainFile "\nstructure RawBytes where\n  bytes : ByteArray\n"),
        one "FloatArray field" (.append domainFile "\nstructure RawFloats where\n  xs : FloatArray\n"),
        one "String.Pos.Raw field" (.append domainFile "\nstructure RawPos where\n  pos : String.Pos.Raw\n"),
        one "value parameter of a structure" (.append domainFile "\nstructure Indexed (n : Nat) where\n  u : Unit\n"),
        one "value index of an inductive family"
          (.append domainFile "\ninductive IndexedFam : Nat → Type where\n  | mk : IndexedFam 0\n") ]⟩
  | .unvalidatedValueWrapper =>
    let valuesPatch (label body : String) : MutationPatch :=
      two label (.write valuesFile body) (.prepend domainFile "import FixtureDomain.Types.Values\n")
    .binary ⟨
      valuesPatch "Types.Values wrapper with public constructor" "structure BareWrapper where\n  raw : Nat\n",
      [ valuesPatch "Types.Values wrapper with private mk but no Prop invariant"
          "structure NoInvariant where\n  private mk ::\n  raw : Nat\n",
        valuesPatch "invariant `raw = raw`"
          "structure Refl where\n  private mk ::\n  raw : Nat\n  ok : raw = raw\n",
        valuesPatch "invariant `raw ≤ raw`"
          "structure Le where\n  private mk ::\n  raw : Nat\n  ok : raw ≤ raw\n",
        valuesPatch "invariant `raw.length < raw.length + 1`"
          "structure Succ where\n  private mk ::\n  raw : String\n  ok : raw.length < raw.length + 1\n",
        valuesPatch "invariant that reduces to True through a helper def"
          "def Triv (_ : Nat) : Prop := True\n\nstructure ViaHelper where\n  private mk ::\n  raw : Nat\n  ok : Triv raw\n",
        valuesPatch "excluded-middle invariant"
          "structure Middle where\n  private mk ::\n  raw : Nat\n  ok : raw = 0 ∨ raw ≠ 0\n",
        valuesPatch "invariant padded with `∧ True`"
          "structure Padded where\n  private mk ::\n  raw : Nat\n  ok : raw ≠ 0 ∧ True\n",
        valuesPatch "constant ∀ around a trivial invariant"
          "structure Forall where\n  private mk ::\n  raw : Nat\n  ok : ∀ _ : Unit, raw = raw\n",
        valuesPatch "second carrier field without any invariant"
          "structure Unreferenced where\n  private mk ::\n  raw : Nat\n  other : Nat\n  ok : other ≠ 0\n" ]⟩
  | .pureImportsShell => .binary ⟨
      one "inspection lib imports shell module"
        (.prepend inspectFile "import FixtureShell.ExternalTool\n"),
      [ one "domain lib imports production exe module" (.prepend domainFile "import FixtureMain\n"),
        one "inspection lib imports Lake" (.prepend inspectFile "import Lake\n") ]⟩
  | .pureImportsLeanCompiler => .binary ⟨
      one "domain lib imports Lean.Data.Json" (.prepend domainFile "import Lean.Data.Json\n"),
      [ one "domain lib imports Lean" (.prepend domainFile "import Lean\n") ]⟩
  | .unauthorizedSubprocess =>
    let rogueModule (label body : String) : MutationPatch :=
      two label (.write "FixtureShell/Rogue.lean" body) (.prepend "FixtureShell.lean" "import FixtureShell.Rogue\n")
    .binary ⟨
      rogueModule "IO.Process.output in unauthorized shell module"
        "def rogue : IO UInt32 := do\n  let out ← IO.Process.output { cmd := \"true\" }\n  pure out.exitCode\n",
      [ one "IO.Process.spawn in production exe"
          (.append mainFile "\ndef spawnRogue : IO Unit := do\n  let _ ← IO.Process.spawn { cmd := \"true\" }\n  pure ()\n"),
        two "Lean.findSysroot in production exe"
          (.prepend mainFile "import Lean\n")
          (.append mainFile "\ndef sysrootRogue : IO System.FilePath := Lean.findSysroot\n"),
        rogueModule "transitive Lake.captureProc in unauthorized shell module"
          "import Lake\n\ndef rogue : IO Unit := do\n  let _ ← (Lake.captureProc { cmd := \"true\" } : Lake.LogIO String).run?\n  pure ()\n",
        two "transitive Lake.captureProc in production exe"
          (.prepend mainFile "import Lake\n")
          (.append mainFile "\ndef rogue : IO Unit := do\n  let _ ← (Lake.captureProc { cmd := \"true\" } : Lake.LogIO String).run?\n  pure ()\n"),
        rogueModule "local @[extern] binding of the spawn primitive in shell module"
          "@[extern \"lean_io_process_spawn\"]\nopaque spawnRaw (args : IO.Process.SpawnArgs) : IO (IO.Process.Child args.toStdioConfig)\n\ndef rogue : IO Unit := do\n  let _ ← spawnRaw { cmd := \"true\" }\n  pure ()\n" ]⟩
  | .forbiddenEscapeHatch => .binary ⟨
      one "head!" (.append domainFile "\ndef headBang (xs : List Nat) : Nat := xs.head!\n"),
      [ one "getD" (.append domainFile "\ndef withDefault (o : Option Nat) : Nat := o.getD 0\n"),
        one "Array.get!Internal"
          (.append domainFile "\ndef getInternal (xs : Array Nat) : Nat := Array.get!Internal xs 0\n"),
        one "List.headD" (.append domainFile "\ndef headFallback (xs : List Nat) : Nat := xs.headD 0\n"),
        one "List.getLastD" (.append domainFile "\ndef lastFallback (xs : List Nat) : Nat := xs.getLastD 0\n"),
        one "panic! in production exe" (.append mainFile "\ndef panics : Nat := panic! \"boom\"\n"),
        one "panicWithPos in production exe"
          (.append mainFile "\ndef panicsPos : Nat := panicWithPos \"M\" 1 1 \"boom\"\n"),
        one "Array.get!Internal in production exe"
          (.append mainFile "\ndef getInternal (xs : Array Nat) : Nat := Array.get!Internal xs 0\n"),
        one "pathExists in production exe"
          (.append mainFile "\ndef pathProbe : IO Bool := System.FilePath.pathExists \"x\"\n"),
        one "head! in production exe"
          (.append mainFile "\ndef headBang (xs : List Nat) : Nat := xs.head!\n") ]⟩
  | .unresolvedConstant => .environmentOnly
      "pure module named by the build graph is absent from the imported Lean.Environment header"
      ghostModuleProbe
  | .evalInPureSource => .binary ⟨
      one "#eval" (.append domainFile "\n#eval 1 + 1\n"),
      [ one "#print" (.append domainFile "\n#print Nat\n"),
        one "#check" (.append domainFile "\n#check Nat\n"),
        one "set_option" (.append domainFile "\nset_option maxRecDepth 1024\n"),
        one "#print in inspection lib" (.append inspectFile "\n#print Nat\n"),
        one "#guard (unparseable under loadExts := false)"
          (.append domainFile "\n#guard true\n\ndef afterGuard : Nat := 1\n"),
        one "#reduce (unparseable under loadExts := false)"
          (.append domainFile "\n#reduce 1 + 1\n\ndef afterReduce : Nat := 1\n"),
        one "#guard swallowed by error recovery after an unregistered term syntax"
          (.append domainFile "\ndef interpolated (n : Nat) : String := s!\"n={n}\"\n\n#guard true\n"),
        two "run_cmd with build-time IO in inspection lib"
          (.prepend inspectFile "import Lean\n")
          (.append inspectFile "\nrun_cmd Lean.logInfo \"x\"\n\ndef afterRunCmd : Nat := 1\n"),
        two "run_meta in inspection lib"
          (.prepend inspectFile "import Lean\n")
          (.append inspectFile "\nrun_meta pure ()\n"),
        one "open … in #eval" (.append domainFile "\nopen Nat in\n#eval 1\n"),
        one "open … in open … in #eval" (.append domainFile "\nopen Nat in\nopen List in\n#eval 1\n"),
        one "set_option … in #eval" (.append domainFile "\nset_option maxRecDepth 100 in\n#eval 1\n"),
        one "open … in macro" (.append domainFile "\nopen Nat in\nmacro \"foo\" : term => `(1)\n"),
        one "open … in #guard" (.append domainFile "\nopen Nat in\n#guard 1 + 1 == 2\n") ]⟩
  | .weakBuildOption =>
    let weakArg (needle : String) (file : String) : MutationPatch :=
      two s!"moreLeanArgs -Dweak.warningAsError=false on {needle}"
        (.replace lakefile s!"name = \"{needle}\"" s!"name = \"{needle}\"\nmoreLeanArgs = [\"-Dweak.warningAsError=false\"]")
        (.append file "\ndef unusedVar (x : Nat) : Nat := 1\n")
    .binary ⟨
      lakefileEdit "warningAsError = true" "warningAsError = false",
      [ lakefileEdit "autoImplicit = false" "autoImplicit = true",
        lakefileEdit "relaxedAutoImplicit = false" "relaxedAutoImplicit = true",
        lakefileEdit "relaxedAutoImplicit = false\n" "",
        lakefileEdit "name = \"FixtureDomain\"" "name = \"FixtureDomain\"\nleanOptions = {warningAsError = false}",
        lakefileEdit "name = \"FixtureInspect\"" "name = \"FixtureInspect\"\nmoreLeanArgs = [\"-DwarningAsError=false\"]",
        weakArg "FixtureDomain" domainFile,
        weakArg "FixtureShell" "FixtureShell/ExternalTool.lean",
        weakArg "fixture_app" mainFile ]⟩
  | .invalidBuildGraph => .binary ⟨
      lakefileEdit "testDriver = \"fixture_tests\"" "testDriver = \"missing_exe\"",
      [ lakefileEdit "inspectionLib = \"FixtureInspect\"" "inspectionLib = \"NoSuchLib\"",
        lakefileEdit "shellLib = \"FixtureShell\"" "shellLib = \"FixtureInspect\"" ]⟩
  | .invalidConceptDocstring => .binary ⟨
      one "subject does not match declaration"
        (.append domainFile "\n/-- Concept: Mismatch is a thing. -/\ndef conceptWrongSubject : Nat := 1\n"),
      [ one "empty Concept sentence" (.append domainFile "\n/-- Concept: -/\ndef emptyConcept : Nat := 1\n"),
        one "sentence without trailing period"
          (.append domainFile "\n/-- Concept: Undotted is a thing -/\ndef undotted : Nat := 1\n"),
        one "duplicate subject across declarations"
          (.append domainFile
            "\n/-- Concept: Dup is a thing. -/\ndef Left.dup : Nat := 1\n\n/-- Concept: Dup is another thing. -/\ndef Right.dup : Nat := 2\n") ]⟩
  | .reexportWrapperTheorem =>
    let base := "\ntheorem reexportBase (n : Nat) : n + 0 = n := by omega\n"
    .binary ⟨
      one "theorem restating another theorem of identical type"
        (.append domainFile (base ++ "\ntheorem reexportWrap (n : Nat) : n + 0 = n := reexportBase n\n")),
      [ one "wrapper of a core library theorem"
          (.append domainFile "\ntheorem reexportCore (n : Nat) : n + 0 = n := Nat.add_zero n\n"),
        one "have h := base; exact h"
          (.append domainFile (base ++ "\ntheorem reexportHave (n : Nat) : n + 0 = n := by\n  have h := reexportBase n\n  exact h\n")),
        one "id (base n)"
          (.append domainFile (base ++ "\ntheorem reexportId (n : Nat) : n + 0 = n := id (reexportBase n)\n")),
        one "Eq.mp rfl (base n)"
          (.append domainFile (base ++ "\ntheorem reexportMp (n : Nat) : n + 0 = n := Eq.mp rfl (reexportBase n)\n")),
        one "(base n).symm.symm"
          (.append domainFile (base ++ "\ntheorem reexportSymm (n : Nat) : n + 0 = n := (reexportBase n).symm.symm\n")) ]⟩
  | .trivialCasesRflRestatement => .binary ⟨
      one "cases <;> rfl"
        (.append domainFile "\ntheorem casesRfl (c : FixtureDomain.Color) : c.next.next = c := by\n  cases c <;> rfl\n"),
      [ one "match whose branches are all rfl"
          (.append domainFile
            "\ntheorem matchRfl : (c : FixtureDomain.Color) → c.next.next = c\n  | .red => rfl\n  | .green => rfl\n"),
        one "Nat cases <;> rfl (Nat.casesAuxOn)"
          (.append domainFile "\ntheorem natCasesRfl (n : Nat) : n + 0 = n := by\n  cases n <;> rfl\n"),
        one "cases <;> exact Or.inl rfl"
          (.append domainFile
            "\ntheorem casesOrInl (c : FixtureDomain.Color) : c.next.next = c ∨ c = c := by\n  cases c <;> exact Or.inl rfl\n") ]⟩
  | .echoingOrHardcodedNegationHyp => .binary ⟨
      one "hypothesis echoing the if-guard of the function in the conclusion"
        (.append domainFile
          "\ndef guardEcho (n : Nat) : Nat := if n > 5 then 1 else 0\n\ntheorem echoHyp (n : Nat) (h : n > 5) : guardEcho n = 1 := by\n  simp [guardEcho, h]\n"),
      [ one "three x ≠ literal hypotheses on one variable"
          (.append domainFile
            "\ntheorem negChain (n : Nat) (_h1 : n ≠ 1) (_h2 : n ≠ 2) (_h3 : n ≠ 3) : True := trivial\n") ]⟩
  | .duplicatedPrivateHelperLemma => .binary ⟨
      three "alpha-equivalent private theorems in two modules"
        (.write "FixtureDomain/DupA.lean" "private theorem dupHelper (n : Nat) : n + 0 = n := by omega\n")
        (.write "FixtureDomain/DupB.lean" "private theorem dupHelperCopy (m : Nat) : m + 0 = m := by omega\n")
        (.prepend domainFile "import FixtureDomain.DupA\nimport FixtureDomain.DupB\n"),
      [] ⟩
  | .rawScalarIfChain => .binary ⟨
      one "Nat == if/else-if chain of depth 3"
        (.append domainFile
          "\ndef scalarChain (n : Nat) : Nat :=\n  if n == 1 then 10 else if n == 2 then 20 else if n == 3 then 30 else 0\n"),
      [ one "String == if/else-if chain of depth 3"
          (.append domainFile
            "\ndef stringChain (s : String) : Nat :=\n  if s == \"a\" then 1 else if s == \"b\" then 2 else if s == \"c\" then 3 else 0\n") ]⟩
  | .anonymousNestedConjProp => .binary ⟨
      one "recursive Prop built as A ∧ (B ∧ True)"
        (.append domainFile
          "\ndef NestedConj : Nat → Prop\n  | 0 => True\n  | n + 1 => NestedConj n ∧ (n < 5 ∧ True)\n"),
      [] ⟩
  | .manualBitBlastOrMissingSimpApi =>
    let facts :=
      "theorem fact1 (n : Nat) : n + 0 = n := by omega\n\ntheorem fact2 (n : Nat) : 0 + n = n := by omega\n\ntheorem fact3 (n : Nat) : n * 1 = n := by omega\n\ntheorem fact4 (n : Nat) : 1 * n = n := by omega\n\ntheorem fact5 (n : Nat) : n - 0 = n := by omega\n"
    let factsModule (suffix : String) (label : String) : MutationPatch :=
      two label (.write "FixtureDomain/Facts.lean" (facts ++ suffix)) (.prepend domainFile "import FixtureDomain.Facts\n")
    .binary ⟨
      one "Nat.eq_of_testBit_eq with three case splits"
        (.append domainFile
          "\ntheorem bitBlast (a b : Nat) (h : ∀ i, a.testBit i = b.testBit i) : b = a := by\n  apply Eq.symm\n  apply Nat.eq_of_testBit_eq\n  intro i\n  by_cases _h1 : i = 0 <;> by_cases _h2 : i = 1 <;> by_cases _h3 : i = 2 <;> exact h i\n"),
      [ one "BitVec.eq_of_getElem_eq with three case splits"
          (.append domainFile
            "\ntheorem bitBlastBv (a b : BitVec 8) (h : ∀ i (hi : i < 8), a[i] = b[i]) : a = b := by\n  apply BitVec.eq_of_getElem_eq\n  intro i hi\n  by_cases _h1 : i = 0 <;> by_cases _h2 : i = 1 <;> by_cases _h3 : i = 2 <;> exact h i hi\n"),
        factsModule "" "module with five theorems and no simp/grind lemma",
        factsModule "\n@[simp] def simpDef : Nat := 1\n" "five theorems whose only @[simp] is on a def",
        factsModule "\nattribute [simp] Nat.add_comm\n" "five theorems whose only simp is `attribute [simp]` of a foreign theorem" ]⟩

/-! ### Scratch repository plumbing -/

private def scrubbedEnv : Array (String × Option String) :=
  #[("LEAN_PATH", none), ("LEAN_SYSROOT", none), ("LEAN_SRC_PATH", none), ("LAKE", none),
    ("LAKE_HOME", none), ("LAKE_OVERRIDE_LEAN", none), ("LAKE_PKG_URL_MAP", none)]

private def runIn (dir : System.FilePath) (cmd : String) (args : Array String) : IO IO.Process.Output :=
  IO.Process.output { cmd, args, cwd := some dir, env := scrubbedEnv }

private def hasSub (s sub : String) : Bool := (s.splitOn sub).length > 1

private def failureText (what : String) (o : IO.Process.Output) : String :=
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
  (lakefile, r##"name = "fixture"
defaultTargets = ["FixtureDomain", "FixtureInspect", "FixtureShell", "fixture_app", "fixture_tests"]
testDriver = "fixture_tests"

[leanOptions]
autoImplicit = false
relaxedAutoImplicit = false
warningAsError = true

[exophial]
inspectionLib = "FixtureInspect"
shellLib = "FixtureShell"

[[lean_lib]]
name = "FixtureDomain"

[[lean_lib]]
name = "FixtureInspect"

[[lean_lib]]
name = "FixtureShell"

[[lean_exe]]
name = "fixture_app"
root = "FixtureMain"

[[lean_exe]]
name = "fixture_tests"
root = "FixtureTests"
"##),
  (domainFile, r##"/-! Fixture domain pure core. -/

namespace FixtureDomain

/-- Closed fixture sum. -/
inductive Color where
  | red
  | green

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
  ("FixtureShell/ExternalTool.lean", r##"/-! Fixture authorized subprocess module. -/

namespace FixtureShell.ExternalTool

def runTrue : IO UInt32 := do
  let out ← IO.Process.output { cmd := "true" }
  pure out.exitCode

end FixtureShell.ExternalTool
"##),
  (mainFile, "import FixtureShell\n\ndef main : IO UInt32 := pure 0\n"),
  ("FixtureTests.lean", "def main : IO UInt32 := pure 0\n")]

private def mustSucceed (what : String) (o : IO.Process.Output) : IO Unit :=
  if o.exitCode != 0 then throw (IO.userError (failureText what o)) else pure ()

/-- Write, `git init`, and `lake build` the pristine fixture exactly once. -/
private def buildTemplate (dir : System.FilePath) : IO Unit := do
  for (path, content) in templateFiles do
    applyEdit dir (.write path content)
  mustSucceed "git init" (← runIn dir "git" #["init", "-q", "."])
  mustSucceed "git add" (← runIn dir "git" #["add", "-A"])
  mustSucceed "git commit"
    (← runIn dir "git" #["-c", "user.email=t@example.com", "-c", "user.name=t", "commit", "-q", "-m", "fixture"])
  mustSucceed "baseline lake build" (← runIn dir "lake" #["build"])

private def freshCopy (template dest : System.FilePath) : IO Unit := do
  mustSucceed "cp -a template" (← runIn "/" "cp" #["-a", template.toString, dest.toString])

/-- Parsed `aspergillus --json check` result. -/
private structure Verdict where
  exitCode : UInt32
  ok       : Bool
  tags     : List String
  error    : String
  raw      : String

private def runCheck (bin dir : System.FilePath) (env : Array (String × Option String) := #[]) :
    IO (Except String Verdict) := do
  let out ← IO.Process.output { cmd := bin.toString, args := #["--json", "check", dir.toString], env }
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

/-- Run one patch on a fresh copy of the template. -/
private def runPatch (bin template scratch : System.FilePath) (tag : ViolationTag) (idx : Nat)
    (p : MutationPatch) : IO (Except String Unit) := do
  let dir := scratch / s!"{tag.code}-{idx}"
  try
    freshCopy template dir
    for e in p.edits.toList do applyEdit dir e
    let built ← runIn dir "lake" #["build"]
    if built.exitCode != 0 then
      return .error (failureText "mutated fixture does not compile cleanly" built)
    match ← runCheck bin dir with
    | .error e => return .error e
    | .ok v => return expectRefusal tag v
  catch e => return .error s!"IO error: {e}"
  finally
    IO.FS.removeDirAll dir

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
    "\nopen Nat in\ntheorem addZeroOpen (n : Nat) : n + 0 = n := by omega\n" ++
    "\nopen Nat in\nopen List in\ntheorem openTwice (xs : List Nat) : xs.length = xs.length := rfl\n" ++
    "\nnamespace FixtureIdioms\n\n" ++
    "structure Pick where\n  idx : Fin 5\n\n" ++
    "structure Box (α : Type) where\n  val : α\n\n" ++
    "inductive Tree (α : Type) where\n  | leaf\n  | node (l : Tree α) (v : α) (r : Tree α)\n\n" ++
    "def greeting (n : Nat) : String := s!\"hello {n}\"\n\n" ++
    "/-- Documentation may mention `#eval greeting 1` and `run_cmd` without being a command. -/\n" ++
    "def documented : String := \"#guard #reduce run_cmd\"\n\n" ++
    "-- #reduce 1 + 1 inside a line comment\n" ++
    "/- block /- nested #print Nat -/ still a comment #eval 1 -/\n" ++
    "def bits : BitVec 8 := 5#8\n\n" ++
    "def rawLiteral : String := r#\"#eval \"quoted\" run_meta\"#\n\n" ++
    "def charHash : Char := '#'\n\n" ++
    "theorem greetingLen (n : Nat) : (greeting n).length = (greeting n).length := rfl\n\n" ++
    "end FixtureIdioms\n\n" ++
    "/-- Last command of the file: infix operators and tactics are unknown to the `loadExts := false` parser. -/\n" ++
    "theorem lastLe (a b : Nat) (h : a ≤ b) : a ≤ b + 1 := by omega\n"),
  .write "FixtureDomain/Types/Values.lean" (
    "def NonZero (n : Nat) : Prop := n ≠ 0\n\n" ++
    "structure Pos where\n  private mk ::\n  raw : Nat\n  valid : raw ≠ 0\n\n" ++
    "structure ViaHelper where\n  private mk ::\n  raw : Nat\n  valid : NonZero raw\n\n" ++
    "structure Ordered where\n  private mk ::\n  lo : Nat\n  hi : Nat\n  valid : lo ≤ hi\n"),
  .prepend domainFile "import FixtureDomain.Types.Values\n",
  .write "FixtureShell/Reader.lean" (
    "import FixtureShell.ExternalTool\n\n" ++
    "def readIt (p : System.FilePath) : IO String := do\n  IO.println \"reading\"\n  IO.FS.readFile p\n\n" ++
    "def viaTool : IO UInt32 := FixtureShell.ExternalTool.runTrue\n"),
  .prepend "FixtureShell.lean" "import FixtureShell.Reader\n"]

private def runIdiomCorpus (bin template scratch : System.FilePath) : IO (Except String Unit) := do
  let dir := scratch / "idiom-corpus"
  try
    freshCopy template dir
    for e in idiomEdits do applyEdit dir e
    let built ← runIn dir "lake" #["build"]
    if built.exitCode != 0 then
      return .error (failureText "idiom corpus does not compile cleanly" built)
    match ← runCheck bin dir with
    | .error e => return .error e
    | .ok v =>
      if v.exitCode == 0 && v.ok && v.tags.isEmpty then return .ok ()
      else return .error s!"legitimate idiom refused (false positive)\n{v.raw}"
  catch e => return .error s!"IO error: {e}"
  finally
    IO.FS.removeDirAll dir

/-! ### Shell-edge refusals (outside `ViolationKind`; asserted on the real binary) -/

private structure ShellEdge where
  label    : String
  /-- Applied to a fresh built copy before checking. -/
  prepare  : System.FilePath → IO Unit
  expected : String
  /-- Applied to the fresh copy and then built (`lake build` must exit 0) before `prepare`. -/
  sourceEdits : List FileEdit := []

private def tamperSetupJson (dir : System.FilePath) : IO Unit := do
  let path := dir / ".lake" / "build" / "ir" / "FixtureDomain.setup.json"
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
    prepare := fun dir => IO.FS.writeFile (dir / "lakefile.lean") "import Lake\nopen Lake DSL\npackage decoy\n"
    expected := "lakefile.lean is forbidden" },
  { label := "missing lean-toolchain"
    prepare := fun dir => IO.FS.removeFile (dir / "lean-toolchain")
    expected := "missing required lean-toolchain" },
  { label := "stale .olean (source edited after lake build)"
    prepare := fun dir => applyEdit dir (.append domainFile "\ndef afterBuild : Nat := 1\n")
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
    prepare := fun _ => pure ()
    expected := "kernel-replay:" }]

private def runShellEdge (bin template scratch : System.FilePath) (idx : Nat) (edge : ShellEdge) :
    IO (Except String Unit) := do
  let dir := scratch / s!"shell-edge-{idx}"
  try
    freshCopy template dir
    unless edge.sourceEdits.isEmpty do
      for e in edge.sourceEdits do applyEdit dir e
      let built ← runIn dir "lake" #["build"]
      if built.exitCode != 0 then
        return .error (failureText "shell-edge fixture does not compile cleanly" built)
    edge.prepare dir
    match ← runCheck bin dir with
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

/-! ### Ambient-environment isolation and custom `buildDir` -/

private def expectClean (v : Verdict) : Except String Unit :=
  if v.exitCode == 0 && v.ok && v.tags.isEmpty then .ok () else .error v.raw

/-- `buildDir` comes from Lake's decoded configuration, not from a hardcoded `.lake/build`. -/
private def runCustomBuildDir (bin template scratch : System.FilePath) : IO (Except String Unit) := do
  let dir := scratch / "custom-build-dir"
  try
    freshCopy template dir
    applyEdit dir (.replace lakefile "name = \"fixture\"" "name = \"fixture\"\nbuildDir = \".lake/custom-build\"")
    IO.FS.removeDirAll (dir / ".lake" / "build")
    let built ← runIn dir "lake" #["build"]
    if built.exitCode != 0 then
      return .error (failureText "custom buildDir fixture does not compile" built)
    match ← runCheck bin dir with
    | .error e => return .error e
    | .ok v => return expectClean v
  catch e => return .error s!"IO error: {e}"
  finally
    IO.FS.removeDirAll dir

/-- A hostile ambient `LEAN_PATH` pointing at the clean template's `.olean` files must not shadow the
    broken fixture's own `.olean` files. -/
private def runLeanPathShadow (bin template scratch : System.FilePath) : IO (Except String Unit) := do
  let dir := scratch / "lean-path-shadow"
  try
    freshCopy template dir
    applyEdit dir (.append domainFile "\nstructure RawNat where\n  n : Nat\n")
    let built ← runIn dir "lake" #["build"]
    if built.exitCode != 0 then
      return .error (failureText "shadowed fixture does not compile cleanly" built)
    let shadow := (template / ".lake" / "build" / "lib" / "lean").toString
    match ← runCheck bin dir (env := #[("LEAN_PATH", some shadow)]) with
    | .error e => return .error e
    | .ok v => return expectRefusal .rawPrimitiveInDomainType v
  catch e => return .error s!"IO error: {e}"
  finally
    IO.FS.removeDirAll dir

/-- A `LEAN_PATH` naming nothing must not break a clean repository either. -/
private def runLeanPathNonexistent (bin template : System.FilePath) : IO (Except String Unit) := do
  match ← runCheck bin template (env := #[("LEAN_PATH", some "/nonexistent-shadow-path")]) with
  | .error e => return .error e
  | .ok v => return expectClean v

/-! ### Driver -/

private def report (failures : IO.Ref (Array String)) (label : String) (r : Except String Unit) : IO Unit :=
  match r with
  | .ok () => IO.println s!"PASS: {label}"
  | .error e => do
    IO.println s!"FAIL: {label}\n{e}"
    failures.modify (·.push label)

private def selfCheck (failures : IO.Ref (Array String)) (bin : System.FilePath) :
    IO Unit := do
  match ← runCheck bin "." with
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
private def cliTour (failures : IO.Ref (Array String)) (bin : System.FilePath) : IO Unit := do
  let run (args : Array String) : IO IO.Process.Output :=
    IO.Process.output { cmd := bin.toString, args }
  let help ← run #["--help"]
  report failures "aspergillus --help: exit 0, mentions check and --json"
    (if help.exitCode == 0 && hasSub help.stdout "check" && hasSub help.stdout "--json" then .ok ()
     else .error (failureText "help" help))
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

/-- One independent check: its label and the action that produces its verdict. -/
private structure Job where
  label : String
  run   : IO (Except String Unit)

private def patchJobs (bin template scratch : System.FilePath) (tag : ViolationTag) : List Job :=
  match counterexample tag with
  | .binary patches =>
    patches.toList.zipIdx.map fun (p, idx) =>
      { label := s!"{tag.code} / {p.label}", run := runPatch bin template scratch tag idx p }
  | .environmentOnly why probe =>
    [{ label := s!"{tag.code} / environment-only ({why})", run := runEnvironmentProbe tag probe }]

/-- Jobs run concurrently in waves; every job owns its scratch directory. -/
private def runJobs (failures : IO.Ref (Array String)) (jobs : List Job) : IO Unit := do
  let width := 8
  let mut rest := jobs
  while !rest.isEmpty do
    let wave := rest.take width
    rest := rest.drop width
    let tasks ← wave.mapM fun j => do
      let t ← IO.asTask (prio := .dedicated) j.run
      pure (j.label, t)
    for (label, t) in tasks do
      match ← IO.wait t with
      | .ok r => report failures label r
      | .error e => report failures label (.error s!"IO error: {e}")

private def runAll (failures : IO.Ref (Array String)) (bin scratch : System.FilePath) : IO Unit := do
  let template := scratch / "template"
  IO.FS.createDirAll template
  buildTemplate template
  match ← runCheck bin template with
  | .error e => report failures "clean fixture baseline" (.error e)
  | .ok v =>
    report failures "clean fixture baseline: exit 0, ok=true, violationTags=[]"
      (if v.exitCode == 0 && v.ok && v.tags.isEmpty then .ok () else .error v.raw)
  let tagJobs := (ViolationTag.all.map (patchJobs bin template scratch)).flatten
  let edgeJobs := shellEdges.zipIdx.map fun (edge, idx) =>
    { label := s!"shell edge / {edge.label}", run := runShellEdge bin template scratch idx edge : Job }
  let isolationJobs : List Job := [
    { label := "isolation / custom buildDir builds under .lake/custom-build and checks clean"
      run := runCustomBuildDir bin template scratch : Job },
    { label := "isolation / hostile LEAN_PATH cannot shadow a broken .olean with the clean template's"
      run := runLeanPathShadow bin template scratch : Job },
    { label := "isolation / nonexistent LEAN_PATH still checks the clean template"
      run := runLeanPathNonexistent bin template : Job }]
  let corpusJobs : List Job := [
    { label := "negative control / legitimate pure idiom corpus builds and checks clean"
      run := runIdiomCorpus bin template scratch : Job }]
  runJobs failures (tagJobs ++ edgeJobs ++ isolationJobs ++ corpusJobs)

def main : IO UInt32 := do
  let cwd ← IO.currentDir
  let bin := cwd / ".lake" / "build" / "bin" / "aspergillus"
  let failures ← IO.mkRef (#[] : Array String)
  selfCheck failures bin
  cliTour failures bin
  let nonce ← IO.monoNanosNow
  let scratch : System.FilePath := s!"/tmp/aspergillus-v2-test-{nonce}"
  IO.FS.createDirAll scratch
  try
    runAll failures bin scratch
  catch e =>
    report failures "harness" (.error s!"{e}")
  finally
    IO.FS.removeDirAll scratch
  let failed ← failures.get
  if failed.isEmpty then
    IO.println "ALL TESTS PASSED"
    return 0
  else
    IO.eprintln s!"{failed.size} FAILED: {failed}"
    return 1
