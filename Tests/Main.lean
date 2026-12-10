import Lean
import AspergillusV2.Types.NonEmpty
import AspergillusV2.Types.Values
import AspergillusV2.Types.Domain
import AspergillusV2.TypeDoctrine
import AspergillusV2.Contraction
import AspergillusV2.ExprCompression
import AspergillusV2Shell.ContractionOps
import Tests.NewDoctrineTests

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

private def four (label : String) (e1 e2 e3 e4 : FileEdit) : MutationPatch :=
  { label, edits := ⟨e1, [e2, e3, e4]⟩ }

private def five (label : String) (e1 e2 e3 e4 e5 : FileEdit) : MutationPatch :=
  { label, edits := ⟨e1, [e2, e3, e4, e5]⟩ }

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
  pure (analyzeBuildGraphFromEnv snap env {}).violations

/-- With `warningAsError = true` and `-Dwarn.sorry=false` / `set_option warn.sorry false` both
    forbidden by the closed allowlist, no strict repository can compile `sorryAx` via `lake build`.
    This probe compiles real `.olean` files with `lean -DwarningAsError=false` into an isolated
    scratch directory, imports them via `Lean.importModules`, and verifies that BOTH:
    1. direct and transitive `sorryAx` (inherited through an imported non-sysroot module) are
       caught by `checkEnvironment` / `checkReachableAxiomsBatch`, and
    2. `sorryAx` in a shell/exe def is caught by `checkProdSafety`. -/
private def sorryOleanProbe : IO (List ViolationKind) := do
  let nonce ← IO.monoNanosNow
  let dir : System.FilePath := s!"/tmp/aspergillus-sorry-probe-{nonce}"
  IO.FS.createDirAll dir
  try
    let sysroot ← Lean.findSysroot
    let leanBin := (sysroot / "bin" / "lean").toString
    let depSrc := dir / "DepSorry.lean"
    let pureSrc := dir / "PureUsesSorry.lean"
    let shellSrc := dir / "ShellUsesSorry.lean"
    IO.FS.writeFile depSrc "theorem depSorry : False := sorryAx False false\n"
    IO.FS.writeFile pureSrc "import DepSorry\ntheorem pureViaDep : False := depSorry\n"
    IO.FS.writeFile shellSrc "import DepSorry\ndef shellViaDep : False := depSorry\n"
    let compile (src outOlean : System.FilePath) : IO Unit := do
      let out ← IO.Process.output {
        cmd := leanBin
        args := #["-DwarningAsError=false", "-R", dir.toString, "-o", outOlean.toString, src.toString]
        cwd := some dir
        env := #[("LEAN_PATH", some dir.toString)]
      }
      if out.exitCode != 0 then
        throw (IO.userError s!"sorryOleanProbe compile failed: {out.stderr}\n{out.stdout}")
    compile depSrc (dir / "DepSorry.olean")
    compile pureSrc (dir / "PureUsesSorry.olean")
    compile shellSrc (dir / "ShellUsesSorry.olean")
    Lean.searchPathRef.set [dir, sysroot / "lib" / "lean"]
    let env ← Lean.importModules #[{ module := `PureUsesSorry }, { module := `ShellUsesSorry }] {}
    let mut sysMods : Std.HashSet Lean.Name := {}
    for mn in env.header.moduleNames do
      if mn != `DepSorry && mn != `PureUsesSorry && mn != `ShellUsesSorry then
        sysMods := sysMods.insert mn
    let pureRep := checkEnvironment env sysMods [NonEmptyText.ofLiteral "PureUsesSorry"] [] []
    let shellViols := checkProdSafety env sysMods [NonEmptyText.ofLiteral "ShellUsesSorry"] []
    if pureRep.violations.isEmpty then
      throw (IO.userError "sorryOleanProbe: transitive pure sorryAx was NOT caught")
    if shellViols.isEmpty then
      throw (IO.userError "sorryOleanProbe: transitive shell sorryAx was NOT caught")
    return pureRep.violations ++ shellViols
  finally
    IO.FS.removeDirAll dir

/-- Exhaustive (no wildcard): one explicit arm per `ViolationTag`. -/
def counterexample : ViolationTag → Counterexample
  | .sorryInDeclaration => .environmentOnly
      "strict warningAsError=true + closed option allowlist prevent sorryAx from compiling; verified on real compiled .oleans (direct + transitive non-sysroot + shell)"
      sorryOleanProbe
  | .unsafeInPureCore =>
    -- `@[csimp]` makes the compiler swap one definition for another: executed ≠ verified.
    let csimp :=
      "\ndef csimpSlow (n : Nat) : Nat := n\n\ndef csimpFast (n : Nat) : Nat := n\n\n" ++
      "@[csimp]\ntheorem csimpSlow_eq_csimpFast : @csimpSlow = @csimpFast := by\n  funext n\n  rfl\n"
    let evilDepToml (pkgName libName rootMod : String) : String :=
      s!"name = \"{pkgName}\"\n\n[leanOptions]\nautoImplicit = false\nrelaxedAutoImplicit = false\nwarningAsError = true\n\n[[lean_lib]]\nname = \"{libName}\"\nroots = [\"{rootMod}\"]\n"
    .binary ⟨
      one "unsafe def" (.append domainFile "\nunsafe def unsafeZero : Nat := 0\n"),
      [ one "partial def in pure core"
          (.append domainFile "\npartial def loopNat (n : Nat) : Nat := loopNat n\n"),
        one "private partial def in pure core"
          (.append domainFile "\nprivate partial def privLoop (n : Nat) : Nat := privLoop n\n"),
        one "bodyless opaque stub in pure core"
          (.append domainFile "\nopaque opaqueStub : Nat\n"),
        one "partial def in production exe"
          (.append mainFile "\npartial def exeLoop (n : Nat) : Nat := exeLoop n\n"),
        one "unauthorized opaque in production exe"
          (.append mainFile "\nopaque exeOpaque : Nat\n"),
        one "@[extern]"
          (.append domainFile "\n@[extern \"lean_nat_add\"]\ndef externAdd (a b : Nat) : Nat := a + b\n"),
        one "@[implemented_by]"
          (.append domainFile "\ndef implZero : Nat := 0\n\n@[implemented_by implZero]\ndef implTarget : Nat := 1\n"),
        one "unsafe def in production exe" (.append mainFile "\nunsafe def unsafeZero : Nat := 0\n"),
        one "local @[csimp] in pure core" (.append domainFile csimp),
        one "local @[csimp] in production exe" (.append mainFile csimp),
        five "Std.Data.Evil path-dep smuggling (provenance defeats prefix heuristic)"
          (.append ".gitignore" "evil_std/\n")
          (.write "evil_std/lakefile.toml" (evilDepToml "evilstd" "EvilStd" "Std.Data.Evil"))
          (.write "evil_std/Std/Data/Evil.lean" "unsafe def evilVal : Nat := 0\n")
          (.append lakefile "\n[[require]]\nname = \"evilstd\"\npath = \"evil_std\"\n")
          (.prepend domainFile "import Std.Data.Evil\n"),
        five "Batteries.Evil path-dep smuggling (provenance defeats prefix heuristic)"
          (.append ".gitignore" "evil_bat/\n")
          (.write "evil_bat/lakefile.toml" (evilDepToml "evilbat" "EvilBat" "Batteries.Evil"))
          (.write "evil_bat/Batteries/Evil.lean" "unsafe def evilVal : Nat := 0\n")
          (.append lakefile "\n[[require]]\nname = \"evilbat\"\npath = \"evil_bat\"\n")
          (.prepend domainFile "import Batteries.Evil\n"),
        one "noncomputable computational def in pure core (A8)"
          (.append domainFile "\nnoncomputable def ncNat : Nat := Classical.choose (⟨0, rfl⟩ : ∃ n : Nat, n = 0)\n"),
        one "partial_fixpoint in pure core (A8)"
          (.append domainFile "\ndef fixLoop (n : Nat) : Option Nat := fixLoop (n + 1)\npartial_fixpoint\n"),
        one "partial_fixpoint in production exe (A8)"
          (.append mainFile "\ndef exeFixLoop (n : Nat) : Option Nat := exeFixLoop (n + 1)\npartial_fixpoint\n") ]⟩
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
          (.append inspectFile "\ndef eioAction : EIO String Nat := pure 1\n"),
        one "Task.spawn in pure core"
          (.append domainFile "\ndef spawnTask : Task Nat := Task.spawn (fun _ => 1)\n") ]⟩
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
        one "Float32 field" (.append domainFile "\nstructure RawF32 where\n  f : Float32\n"),
        one "ByteArray field" (.append domainFile "\nstructure RawBytes where\n  bytes : ByteArray\n"),
        one "FloatArray field" (.append domainFile "\nstructure RawFloats where\n  xs : FloatArray\n"),
        one "String.Pos.Raw field" (.append domainFile "\nstructure RawPos where\n  pos : String.Pos.Raw\n"),
        one "value parameter of a structure" (.append domainFile "\nstructure Indexed (n : Nat) where\n  u : Unit\n"),
        one "value index of an inductive family"
          (.append domainFile "\ninductive IndexedFam : Nat → Type where\n  | mk : IndexedFam 0\n"),
        one "class-projection raw Nat smuggling (@HasCarrier.C instHasCarrierNat)"
          (.append domainFile
            "\nclass HasCarrier where\n  C : Type\n\ninstance instHasCarrierNat : HasCarrier where\n  C := Nat\n\nstructure SmuggleProj where\n  x : @HasCarrier.C instHasCarrierNat\n"),
        one "applied structure-projection raw Nat smuggling (holder.F Unit)"
          (.append domainFile
            "\nstructure Holder where\n  F : Unit → Type\n\ndef holder : Holder := ⟨fun _ => Nat⟩\n\nstructure SmuggleAppProj where\n  x : holder.F ()\n"),
        one "applied class-projection raw String smuggling (Carrier.F ())"
          (.append domainFile
            "\nclass AppCarrier where\n  F : Unit → Type\n\ninstance instAppCarrier : AppCarrier where\n  F _ := String\n\nstructure SmuggleAppClass where\n  x : @AppCarrier.F instAppCarrier ()\n"),
        one "let-bound box projection smuggling (let b : Box := ⟨String⟩; b.T)"
          (.append domainFile
            "\nstructure TypeBox where\n  T : Type\n\nstructure SmuggleLetProj where\n  x : let b : TypeBox := ⟨String⟩; b.T\n"),
        two "raw-primitive parameter-only structure in Types.Values (ParamOnly)"
          (.write valuesFile "structure ParamOnly (raw : String) where\n")
          (.prepend domainFile "import FixtureDomain.Types.Values\n"),
        one "ite-returned raw Nat type smuggling"
          (.append domainFile
            "\ndef pickType (b : Bool) : Type := if b then Nat else Unit\n\nstructure SmuggleIte where\n  x : pickType true\n"),
        one "match-returned raw Nat type smuggling"
          (.append domainFile
            "\ndef pickMatch : Bool → Type\n  | true => Nat\n  | false => Unit\n\nstructure SmuggleMatch where\n  x : pickMatch true\n"),
        two "sneaky nested FixtureDomain.Sneaky.Types.Values raw-primitive exemption refusal"
          (.write "FixtureDomain/Sneaky/Types/Values.lean"
            "structure SmuggledCounter where\n  private mk ::\n  raw : Nat\n  ok : raw ≠ 0\n")
          (.prepend domainFile "import FixtureDomain.Sneaky.Types.Values\n"),
        three "sneaky foreign Sneaky.Types.Values raw-primitive exemption refusal"
          (.replace lakefile "name = \"FixtureDomain\"" "name = \"FixtureDomain\"\nroots = [\"FixtureDomain\", \"Sneaky.Types.Values\"]")
          (.write "Sneaky/Types/Values.lean"
            "structure ForeignCounter where\n  private mk ::\n  raw : Nat\n  ok : raw ≠ 0\n")
          (.prepend domainFile "import Sneaky.Types.Values\n"),
        one "polymorphic id String field smuggling (A4)"
          (.append domainFile "\nstructure EvilIdStr where\n  raw : id String\n"),
        two "polymorphic ParamEvil (raw : id String) in Types.Values (A4)"
          (.write valuesFile "structure ParamEvil (raw : id String) where\n")
          (.prepend domainFile "import FixtureDomain.Types.Values\n"),
        one "let-bound type-function applied to String (let f := fun T => T; f String) (A5)"
          (.append domainFile "\nstructure EvilLetApp where\n  raw : let f : Type → Type := fun T => T; f String\n"),
        one "applied let-expression ((let f := fun T => T; f) String) (A5)"
          (.append domainFile "\nstructure EvilAppLet where\n  raw : (let f : Type → Type := fun T => T; f) String\n"),
        one "higher-kinded EvilHK id smuggling (F String + EvilHK id) (A5)"
          (.append domainFile
            "\nstructure EvilHK (F : Type → Type) where\n  raw : F String\n\nstructure EvilHKDomain where\n  e : EvilHK id\n"),
        one "Bool.rec returning PProd Type Type hides raw String (W3a)"
          (.append domainFile
            "\nstructure EvilBoolRecPProd where\n  x : (Bool.rec (motive := fun _ => PProd Type Type) ⟨String, Unit⟩ ⟨String, Unit⟩ true).1\n"),
        one "Bool.rec returning custom Box structure carrying Type hides raw String (W3a)"
          (.append domainFile
            "\nstructure TypeCarrierBox where\n  ty : Type\n\nstructure EvilBoolRecBox where\n  x : (Bool.rec (motive := fun _ => TypeCarrierBox) ⟨String⟩ ⟨Unit⟩ true).ty\n"),
        one "List.head on List Type hides raw String (W3a)"
          (.append domainFile
            "\nstructure EvilListHeadType where\n  x : List.head [String] (by simp)\n"),
        one "Option.casesOn on Option Type hides raw String (W3a)"
          (.append domainFile
            "\nstructure EvilOptionCasesType where\n  x : Option.casesOn (motive := fun _ => Type) (some String) Unit id\n"),
        one "Bool.rec returning Sigma (fun _ : Unit => Type) hides raw String (W3a)"
          (.append domainFile
            "\nstructure EvilSigmaType where\n  x : (Bool.rec (motive := fun _ => Sigma (fun _ : Unit => Type)) ⟨(), String⟩ ⟨(), Unit⟩ true).2\n") ]⟩
  | .unvalidatedValueWrapper =>
    let valuesPatch (label body : String) : MutationPatch :=
      two label (.write valuesFile body) (.prepend domainFile "import FixtureDomain.Types.Values\n")
    .binary ⟨
      valuesPatch "Types.Values wrapper with public constructor" "structure BareWrapper where\n  raw : Nat\n",
      [ valuesPatch "Types.Values wrapper with private mk but no Prop invariant"
          "structure NoInvariant where\n  private mk ::\n  raw : Nat\n",
        valuesPatch "invariant `raw = raw`"
          "structure Refl where\n  private mk ::\n  raw : Nat\n  ok : raw = raw\n",
        valuesPatch "invariant `¬ (raw ≠ raw)`"
          "structure NotNeRefl where\n  private mk ::\n  raw : Nat\n  ok : ¬ (raw ≠ raw)\n",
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
          "structure Unreferenced where\n  private mk ::\n  raw : Nat\n  other : Nat\n  ok : other ≠ 0\n",
        valuesPatch "unvalidated id String carrier in Types.Values (A4)"
          "structure UnvalidatedIdStr where\n  private mk ::\n  raw : id String\n",
        valuesPatch "trivial Function.const String True raw invariant in Types.Values (A4)"
          "structure TrivConst where\n  private mk ::\n  raw : String\n  ok : Function.const String True raw\n",
        valuesPatch "vacuous BEq `(raw == raw) = true` invariant (W3b)"
          "structure VacuousBeq where\n  private mk ::\n  raw : String\n  ok : (raw == raw) = true\n",
        valuesPatch "vacuous symmetric BEq `true = (raw == raw)` invariant (W3b)"
          "structure VacuousBeqSymm where\n  private mk ::\n  raw : String\n  ok : true = (raw == raw)\n",
        valuesPatch "vacuous `decide (raw = raw) = true` invariant (W3b)"
          "structure VacuousDecide where\n  private mk ::\n  raw : String\n  ok : decide (raw = raw) = true\n",
        valuesPatch "vacuous helper-wrapped BEq invariant (W3b)"
          "def fakeValid (s : String) : Bool := s == s\n\nstructure VacuousBeqHelper where\n  private mk ::\n  raw : String\n  ok : fakeValid raw = true\n",
        valuesPatch "vacuous `∃ y, y = raw` invariant (W3b)"
          "structure VacuousExistsL where\n  private mk ::\n  raw : String\n  ok : ∃ y : String, y = raw\n",
        valuesPatch "vacuous `∃ y, raw = y` invariant (W3b)"
          "structure VacuousExistsR where\n  private mk ::\n  raw : String\n  ok : ∃ y : String, raw = y\n",
        valuesPatch "vacuous `∃ _ : Nat, raw = raw` invariant (W3b)"
          "structure VacuousExistsTrue where\n  private mk ::\n  raw : String\n  ok : ∃ _ : Nat, raw = raw\n",
        valuesPatch "vacuous `∃ y, (y == raw) = true` invariant (W3b)"
          "structure VacuousExistsBeq where\n  private mk ::\n  raw : String\n  ok : ∃ y : String, (y == raw) = true\n" ]⟩
  | .pureImportsShell =>
    let depShellToml (secName : String) : String :=
      s!"name = \"depshellpkg\"\n\n[leanOptions]\nautoImplicit = false\nrelaxedAutoImplicit = false\nwarningAsError = true\n\n[{secName}]\nshellLib = \"DepShell\"\n\n[[lean_lib]]\nname = \"DepShell\"\n"
    .binary ⟨
      one "inspection lib imports shell module"
        (.prepend inspectFile "import FixtureShell.ExternalTool\n"),
      [ one "domain lib imports production exe module" (.prepend domainFile "import FixtureMain\n"),
        one "inspection lib imports Lake" (.prepend inspectFile "import Lake\n"),
        five "domain lib imports [[require]] dependency's [exophial].shellLib (W5c)"
          (.append ".gitignore" "dep_shell_exo/\n")
          (.write "dep_shell_exo/lakefile.toml" (depShellToml "exophial"))
          (.write "dep_shell_exo/DepShell.lean" "def depShellVal : Nat := 1\n")
          (.append lakefile "\n[[require]]\nname = \"depshellpkg\"\npath = \"dep_shell_exo\"\n")
          (.prepend domainFile "import DepShell\n"),
        five "domain lib imports [[require]] dependency's [aspergillus].shellLib (W5c)"
          (.append ".gitignore" "dep_shell_asp/\n")
          (.write "dep_shell_asp/lakefile.toml" (depShellToml "aspergillus"))
          (.write "dep_shell_asp/DepShell.lean" "def depShellVal : Nat := 1\n")
          (.append lakefile "\n[[require]]\nname = \"depshellpkg\"\npath = \"dep_shell_asp\"\n")
          (.prepend domainFile "import DepShell\n") ]⟩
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
          "@[extern \"lean_io_process_spawn\"]\ndef spawnRaw (args : IO.Process.SpawnArgs) : IO (IO.Process.Child args.toStdioConfig) := IO.Process.spawn args\n\ndef rogue : IO Unit := do\n  let _ ← spawnRaw { cmd := \"true\" }\n  pure ()\n",
        two "Lean.loadDynlib in production exe (A7)"
          (.prepend mainFile "import Lean\n")
          (.append mainFile "\ndef dynlibRogue (p : System.FilePath) : IO Unit := Lean.loadDynlib p\n"),
        two "Lean.loadPlugin in production exe (A7)"
          (.prepend mainFile "import Lean\n")
          (.append mainFile "\ndef pluginRogue (p : System.FilePath) : IO Unit := Lean.loadPlugin p\n"),
        two "Lean.Dynlib.load in production exe (A7)"
          (.prepend mainFile "import Lean\n")
          (.append mainFile "\ndef dynlibObjRogue (p : System.FilePath) : IO Lean.Dynlib := Lean.Dynlib.load p\n"),
        two "Lean.importModules with non-empty plugins in production exe (A7)"
          (.prepend mainFile "import Lean\n")
          (.append mainFile "\ndef importPluginRogue (p : System.FilePath) : IO Lean.Environment :=\n  Lean.importModules #[] {} 0 #[{ path := p, initFn? := none }]\n"),
        one "unclosed IO.Process.output (cmd : String) inside authorized ExternalTool (W-ARCH-10)"
          (.append "FixtureShell/ExternalTool.lean"
            "\ndef FixtureShell.ExternalTool.runUnclosedTool (cmd : String) (args : Array String) : IO IO.Process.Output :=\n  IO.Process.output { cmd, args }\n"),
        one "unclosed IO.Process.output (cmd : System.FilePath) inside authorized ExternalTool (W-ARCH-10)"
          (.append "FixtureShell/ExternalTool.lean"
            "\ndef FixtureShell.ExternalTool.runUnclosedPath (cmd : System.FilePath) : IO IO.Process.Output :=\n  IO.Process.output { cmd := cmd.toString }\n"),
        one "unclosed IO.Process.output (sa : IO.Process.SpawnArgs) inside authorized ExternalTool (W-ARCH-10)"
          (.append "FixtureShell/ExternalTool.lean"
            "\ndef FixtureShell.ExternalTool.runUnclosedArgs (sa : IO.Process.SpawnArgs) : IO IO.Process.Output :=\n  IO.Process.output sa\n"),
        one "unclosed IO.Process.output via private helper inside authorized ExternalTool (W-ARCH-10)"
          (.append "FixtureShell/ExternalTool.lean"
            "\nprivate def FixtureShell.ExternalTool.helperRun (c : String) : IO IO.Process.Output :=\n  IO.Process.output { cmd := c }\n\ndef FixtureShell.ExternalTool.runViaHelper (cmd : String) : IO IO.Process.Output :=\n  FixtureShell.ExternalTool.helperRun cmd\n") ]⟩
  | .shellBypassesRegion =>
    let chartSrc :=
      "namespace FixtureDomain.Chart\n\ninductive Phase where\n  | ready\n  | done\n\nstructure Region where\n  phase : Phase\n\ndef step : Region → Region\n  | ⟨.ready⟩ => ⟨.done⟩\n  | ⟨.done⟩ => ⟨.done⟩\n\nend FixtureDomain.Chart\n"
    let validTrampSrc :=
      "import FixtureDomain.Chart\nimport FixtureShell.ExternalTool\n\nnamespace FixtureShell.Trampoline\n\ndef run : IO UInt32 := do\n  let r := FixtureDomain.Chart.step ⟨.ready⟩\n  match r.phase with\n  | .ready => FixtureShell.ExternalTool.runTrue\n  | .done => FixtureShell.ExternalTool.runTrue\n\nend FixtureShell.Trampoline\n"
    let bypassTrampSrc :=
      "import FixtureShell.ExternalTool\n\nnamespace FixtureShell.Trampoline\n\ndef run : IO UInt32 := FixtureShell.ExternalTool.runTrue\n\nend FixtureShell.Trampoline\n"
    let rogueRunnerTrampSrc :=
      validTrampSrc ++ "\ndef FixtureShell.Trampoline.rogueRun : IO UInt32 := FixtureShell.ExternalTool.runTrue\n"
    let enableRegionToml :=
      FileEdit.replace lakefile
        "shellLib = \"FixtureShell\""
        "shellLib = \"FixtureShell\"\nchartModule = \"FixtureDomain.Chart\"\ntrampolineModule = \"FixtureShell.Trampoline\""
    let regionPatch (label : String) (trampSrc mainSrc : String) : MutationPatch :=
      { label
        edits := ⟨enableRegionToml, [
          .write "FixtureDomain/Chart.lean" chartSrc,
          .prepend domainFile "import FixtureDomain.Chart\n",
          .write "FixtureShell/Trampoline.lean" trampSrc,
          .prepend "FixtureShell.lean" "import FixtureShell.Trampoline\n",
          .write mainFile mainSrc]⟩ }
    .binary ⟨
      regionPatch "Main.main bypasses Trampoline to call ExternalTool directly"
        validTrampSrc
        "import FixtureShell\n\ndef main : IO UInt32 := FixtureShell.ExternalTool.runTrue\n",
      [ regionPatch "Main.main calls both ExternalTool and Trampoline (mixed bypass)"
          validTrampSrc
          "import FixtureShell\n\ndef main : IO UInt32 := do\n  let _ ← FixtureShell.ExternalTool.runTrue\n  FixtureShell.Trampoline.run\n",
        regionPatch "Trampoline never references chartModule"
          bypassTrampSrc
          "import FixtureShell\n\ndef main : IO UInt32 := FixtureShell.Trampoline.run\n",
        regionPatch "Trampoline exposes rogue public IO runner bypassing chartModule"
          rogueRunnerTrampSrc
          "import FixtureShell\n\ndef main : IO UInt32 := FixtureShell.Trampoline.run\n" ]⟩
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
        one "isDir in production exe"
          (.append mainFile "\ndef dirProbe : IO Bool := System.FilePath.isDir \".\"\n"),
        one "dbgTrace (Init.Util) in production exe"
          (.append mainFile "\ndef dbgEscape : Nat := dbgTrace \"hi\" (fun _ => 1)\n"),
        one "dbgSleep (Init.Util) in production exe"
          (.append mainFile "\ndef dbgSleepEscape : Nat := dbgSleep 1 (fun _ => 1)\n"),
        one "head! in production exe"
          (.append mainFile "\ndef headBang (xs : List Nat) : Nat := xs.head!\n") ]⟩
  | .unresolvedConstant => .environmentOnly
      "pure module named by the build graph is absent from the imported Lean.Environment header"
      ghostModuleProbe
  | .evalInPureSource => .binary ⟨
      one "#eval" (.append domainFile "\n#eval 1 + 1\n"),
      [ one "#print" (.append domainFile "\n#print Nat\n"),
        one "#check" (.append domainFile "\n#check Nat\n"),
        one "set_option pp.all true" (.append domainFile "\nset_option pp.all true\n"),
        one "#print in inspection lib" (.append inspectFile "\n#print Nat\n"),
        one "#guard (unparseable under loadExts := false)"
          (.append domainFile "\n#guard true\n\ndef afterGuard : Nat := 1\n"),
        one "#reduce (unparseable under loadExts := false)"
          (.append domainFile "\n#reduce 1 + 1\n\ndef afterReduce : Nat := 1\n"),
        one "#guard swallowed by error recovery after an unregistered term syntax"
          (.append domainFile "\ndef interpolated (n : Nat) : String := s!\"n={n}\"\n\n#guard true\n"),
        one "s!\"{'\"'}\" quote-in-interpolation followed by #guard"
          (.append domainFile "\ndef quoteInterp : String := s!\"{'\"'}\"\n\n#guard true\n"),
        one "Unit.unit#guard without whitespace"
          (.append domainFile "\ndef unitVal : Unit := Unit.unit#guard true\n"),
        two "by run_tac in inspection lib"
          (.prepend inspectFile "import Lean\n")
          (.append inspectFile "\ndef runTacPure : Nat := by run_tac Lean.Elab.Tactic.closeMainGoal `t (Lean.mkNatLit 1)\n"),
        two "by run_tac in production exe"
          (.prepend mainFile "import Lean\n")
          (.append mainFile "\ndef runTacExe : Nat := by run_tac Lean.Elab.Tactic.closeMainGoal `t (Lean.mkNatLit 1)\n"),
        one "set_option warningAsError false in production exe"
          (.append mainFile "\nset_option warningAsError false in\ndef okExe : Nat := 1\n"),
        one "set_option linter.unusedVariables false in production exe"
          (.append mainFile "\nset_option linter.unusedVariables false in\ndef unusedExe (x : Nat) : Nat := 1\n"),
        one "#eval in production exe"
          (.append mainFile "\n#eval 1 + 1\n"),
        two "@[macro ...] compiler extension in inspection lib"
          (.prepend inspectFile "import Lean\n")
          (.append inspectFile "\n@[macro Lean.Parser.Term.hole]\ndef evilMacro : Lean.Macro := fun _ => pure (Lean.mkIdent `x)\n"),
        two "@[term_elab ...] compiler extension in production exe"
          (.prepend mainFile "import Lean\n")
          (.append mainFile "\n@[term_elab Lean.Parser.Term.hole]\ndef evilTermElab : Lean.Elab.Term.TermElab := fun _ _ => pure (Lean.mkNatLit 0)\n"),
        two "run_cmd with build-time IO in inspection lib"
          (.prepend inspectFile "import Lean\n")
          (.append inspectFile "\nrun_cmd Lean.logInfo \"x\"\n\ndef afterRunCmd : Nat := 1\n"),
        two "run_meta in inspection lib"
          (.prepend inspectFile "import Lean\n")
          (.append inspectFile "\nrun_meta pure ()\n"),
        one "open … in #eval" (.append domainFile "\nopen Nat in\n#eval 1\n"),
        one "open … in open … in #eval" (.append domainFile "\nopen Nat in\nopen List in\n#eval 1\n"),
        one "set_option … in #eval" (.append domainFile "\nset_option pp.all true in\n#eval 1\n"),
        one "open … in macro" (.append domainFile "\nopen Nat in\nmacro \"foo\" : term => `(1)\n"),
        one "open … in #guard" (.append domainFile "\nopen Nat in\n#guard 1 + 1 == 2\n"),
        one "prefix boolean negation !\"{\" followed by #eval (A2)"
          (.append domainFile "\ninstance : Coe String Bool := ⟨fun _ => true⟩\n\ndef negQuote : Bool := !\"{\"\n\n#eval 1 + 1\n"),
        one "guillemet «/-» identifier followed by #eval (A2)"
          (.append domainFile "\ndef «/-» : Unit := ()\n\n#eval 1 + 1\n"),
        one "guillemet «\"» identifier followed by #eval (A2)"
          (.append domainFile "\ndef «\"» : Unit := ()\n\n#eval 1 + 1\n"),
        two "simproc declaration in production exe (A6)"
          (.prepend mainFile "import Lean\n")
          (.append mainFile "\nsimproc evilSimproc (Nat.succ _) := fun _ => pure .continue\n"),
        two "dsimproc declaration in production exe (A6)"
          (.prepend mainFile "import Lean\n")
          (.append mainFile "\ndsimproc evilDSimproc (Nat.succ _) := fun _ => pure .continue\n"),
        two "@[init] attribute hook in production exe (A6)"
          (.prepend mainFile "import Lean\n")
          (.append mainFile "\n@[init]\ndef evilInit : IO Unit := pure ()\n") ]⟩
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
        lakefileEdit "name = \"FixtureDomain\"" "name = \"FixtureDomain\"\nmoreLeanArgs = [\"-Dlinter.all=false\"]",
        lakefileEdit "name = \"FixtureDomain\"" "name = \"FixtureDomain\"\nmoreLeanArgs = [\"-Ddebug.skipKernelTC=true\"]",
        lakefileEdit "name = \"FixtureDomain\"" "name = \"FixtureDomain\"\nmoreLeanArgs = [\"-Dwarn.sorry=false\"]",
        lakefileEdit "warningAsError = true" "warningAsError = true\nlinter.unusedVariables = false",
        weakArg "FixtureDomain" domainFile,
        weakArg "FixtureShell" "FixtureShell/ExternalTool.lean",
        weakArg "fixture_app" mainFile,
        lakefileEdit "name = \"FixtureDomain\"" "name = \"FixtureDomain\"\nmoreLeancArgs = [\"-O2\"]",
        lakefileEdit "name = \"FixtureDomain\"" "name = \"FixtureDomain\"\nweakLeancArgs = [\"-O2\"]",
        lakefileEdit "name = \"FixtureDomain\"" "name = \"FixtureDomain\"\nmoreLinkArgs = [\"-lm\"]",
        lakefileEdit "name = \"FixtureDomain\"" "name = \"FixtureDomain\"\nprecompileModules = true",
        lakefileEdit "name = \"fixture\"" "name = \"fixture\"\nmoreLeancArgs = [\"-O2\"]" ]⟩
  | .invalidBuildGraph => .binary ⟨
      lakefileEdit "testDriver = \"fixture_tests\"" "testDriver = \"missing_exe\"",
      [ lakefileEdit "inspectionLib = \"FixtureInspect\"" "inspectionLib = \"NoSuchLib\"",
        lakefileEdit "shellLib = \"FixtureShell\"" "shellLib = \"FixtureInspect\"",
        lakefileEdit "name = \"FixtureShell\"" "name = \"FixtureShell\"\nroots = [\"FixtureShell\", \"FixtureDomain\"]",
        lakefileEdit "name = \"FixtureInspect\"" "name = \"FixtureInspect\"\nroots = [\"FixtureInspect\", \"FixtureDomain\"]",
        one "emptyPureCore: only shellLib declared with zero pure [[lean_lib]] targets (W5b)"
          (.replace lakefile
            "defaultTargets = [\"FixtureDomain\", \"FixtureInspect\", \"FixtureShell\", \"fixture_app\", \"fixture_tests\"]\ntestDriver = \"fixture_tests\"\nenableArtifactCache = true\nrestoreAllArtifacts = true\n\n[leanOptions]\nautoImplicit = false\nrelaxedAutoImplicit = false\nwarningAsError = true\n\n[exophial]\ninspectionLib = \"FixtureInspect\"\nshellLib = \"FixtureShell\"\n\n[[lean_lib]]\nname = \"FixtureDomain\"\n\n[[lean_lib]]\nname = \"FixtureInspect\"\n\n[[lean_lib]]\nname = \"FixtureShell\""
            "defaultTargets = [\"FixtureShell\", \"fixture_app\", \"fixture_tests\"]\ntestDriver = \"fixture_tests\"\nenableArtifactCache = true\nrestoreAllArtifacts = true\n\n[leanOptions]\nautoImplicit = false\nrelaxedAutoImplicit = false\nwarningAsError = true\n\n[exophial]\nshellLib = \"FixtureShell\"\n\n[[lean_lib]]\nname = \"FixtureShell\"\nroots = [\"FixtureShell\", \"FixtureDomain\", \"FixtureInspect\"]"),
        one "orphan .lean file outside any target or testDriver tree"
          (.write "Orphan.lean" "def orphanVal : Nat := 1\n"),
        two "testDriver with non-Tests.* root (AppHidden)"
          (.write "AppHidden.lean" "def main : IO UInt32 := pure 0\n")
          (.replace lakefile "name = \"fixture_tests\"\nroot = \"Tests.Main\""
            "name = \"fixture_tests\"\nroot = \"AppHidden\""),
        three "testDriver swap onto package primary executable with decoy exe"
          (.replace lakefile "defaultTargets = [\"FixtureDomain\", \"FixtureInspect\", \"FixtureShell\", \"fixture_app\", \"fixture_tests\"]\ntestDriver = \"fixture_tests\""
            "defaultTargets = [\"FixtureDomain\", \"FixtureInspect\", \"FixtureShell\", \"fixture\", \"fixture_decoy\"]\ntestDriver = \"fixture\"")
          (.replace lakefile "name = \"fixture_app\"" "name = \"fixture\"")
          (.replace lakefile "name = \"fixture_tests\"" "name = \"fixture_decoy\""),
        three "testDriver swap onto root Main executable with decoy exe"
          (.write "Main.lean" "import FixtureShell\n\ndef main : IO UInt32 := pure 0\n")
          (.replace lakefile "defaultTargets = [\"FixtureDomain\", \"FixtureInspect\", \"FixtureShell\", \"fixture_app\", \"fixture_tests\"]\ntestDriver = \"fixture_tests\""
            "defaultTargets = [\"FixtureDomain\", \"FixtureInspect\", \"FixtureShell\", \"fixture_app\", \"main_as_tests\"]\ntestDriver = \"main_as_tests\"")
          (.replace lakefile "name = \"fixture_tests\"\nroot = \"Tests.Main\"" "name = \"main_as_tests\"\nroot = \"Main\""),
        one "unpaired [exophial].chartModule without trampolineModule"
          (.replace lakefile "shellLib = \"FixtureShell\"" "shellLib = \"FixtureShell\"\nchartModule = \"FixtureDomain\""),
        four "chartModule placed in shellLib instead of pure core"
          (.replace lakefile "shellLib = \"FixtureShell\""
            "shellLib = \"FixtureShell\"\nchartModule = \"FixtureShell.Chart\"\ntrampolineModule = \"FixtureShell.Trampoline\"")
          (.write "FixtureShell/Chart.lean" "namespace FixtureShell.Chart\nstructure Region where\n  ok : Unit\nend FixtureShell.Chart\n")
          (.write "FixtureShell/Trampoline.lean" "import FixtureShell.Chart\nnamespace FixtureShell.Trampoline\ndef run : IO UInt32 := let _ := FixtureShell.Chart.Region.mk (); pure 0\nend FixtureShell.Trampoline\n")
          (.prepend "FixtureShell.lean" "import FixtureShell.Chart\nimport FixtureShell.Trampoline\n") ]⟩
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
      "def myDouble : Nat → Nat\n  | 0 => 0\n  | n + 1 => myDouble n + 2\n\n" ++
      "theorem myDouble_succ (n : Nat) : myDouble (n + 1) = myDouble n + 2 := rfl\n\n" ++
      "theorem myDouble_eq_two_mul (n : Nat) : myDouble n = 2 * n := by\n  induction n with\n  | zero => rfl\n  | succ k ih => rw [myDouble_succ, ih]; omega\n\n" ++
      "theorem myDouble_ge (n : Nat) : n ≤ myDouble n := by\n  rw [myDouble_eq_two_mul]; omega\n\n" ++
      "theorem myDouble_even (n : Nat) : myDouble n % 2 = 0 := by\n  rw [myDouble_eq_two_mul]; omega\n\n" ++
      "theorem myDouble_add (a b : Nat) : myDouble (a + b) = myDouble a + myDouble b := by\n  rw [myDouble_eq_two_mul, myDouble_eq_two_mul, myDouble_eq_two_mul]; omega\n"
    let factsModule (suffix : String) (label : String) : MutationPatch :=
      two label (.write "FixtureDomain/Facts.lean" (facts ++ suffix)) (.prepend domainFile "import FixtureDomain.Facts\n")
    .binary ⟨
      one "Nat.eq_of_testBit_eq with three case splits"
        (.append domainFile
          "\ntheorem bitBlast (a b : Nat) (h : ∀ i, a.testBit i = b.testBit i) : b = a := by\n  apply Eq.symm\n  apply Nat.eq_of_testBit_eq\n  intro i\n  by_cases _h1 : i = 0 <;> by_cases _h2 : i = 1 <;> by_cases _h3 : i = 2 <;> exact h i\n"),
      [ one "BitVec.eq_of_getElem_eq with three case splits"
          (.append domainFile
            "\ntheorem bitBlastBv (a b : BitVec 8) (h : ∀ i (hi : i < 8), a[i] = b[i]) : a = b := by\n  apply BitVec.eq_of_getElem_eq\n  intro i hi\n  by_cases _h1 : i = 0 <;> by_cases _h2 : i = 1 <;> by_cases _h3 : i = 2 <;> exact h i hi\n"),
        factsModule "" "recursive module with five theorems and no simp/grind lemma",
        factsModule "\n@[simp] def simpDef : Nat := 1\n" "recursive module with five theorems whose only @[simp] is on a def",
        factsModule "\nattribute [simp] Nat.add_comm\n" "recursive module with five theorems whose only simp is `attribute [simp]` of a foreign theorem" ]⟩
  | .stringSplicedCodegen => .binary ⟨
      two "string-spliced runParserCategory + elabCommand in production exe"
        (.prepend mainFile "import Lean\n")
        (.append mainFile
          "\ndef splicedElab (nm : String) : Lean.Elab.Command.CommandElabM Unit := do\n  let env ← Lean.getEnv\n  match Lean.Parser.runParserCategory env `command (\"def \" ++ nm ++ \" : Nat := 1\") \"<spliced>\" with\n  | .ok stx => Lean.Elab.Command.elabCommand stx\n  | .error err => Lean.throwError err\n"),
      []⟩
  | .budgetOverrideInSource => .binary ⟨
      one "set_option maxHeartbeats in pure core"
        (.append domainFile "\nset_option maxHeartbeats 4000000 in\ndef bigBudget : Nat := 1\n"),
      [ one "set_option maxRecDepth in pure core"
          (.append domainFile "\nset_option maxRecDepth 1024\n"),
        one "set_option synthInstance.maxHeartbeats in pure core"
          (.append domainFile "\nset_option synthInstance.maxHeartbeats 40000 in\ndef synthBudget : Nat := 1\n"),
        one "set_option maxHeartbeats in production exe"
          (.append mainFile "\nset_option maxHeartbeats 4000000 in\ndef exeBudget : Nat := 1\n") ]⟩
  | .unanchoredEmitter => .binary ⟨
      three "unproved recursive AST emitter in domain pure core"
        (.append domainFile
          "\ninductive MiniExpr where\n  | leaf\n  | node (a b : MiniExpr)\n\ndef MiniExpr.emit : MiniExpr → String\n  | .leaf => \"x\"\n  | .node a b => \"(\" ++ a.emit ++ \",\" ++ b.emit ++ \")\"\n")
        (.prepend mainFile "import FixtureDomain\n")
        (.replace mainFile "def main : IO UInt32 := pure 0"
          "def main : IO UInt32 := do\n  let _ := MiniExpr.emit .leaf\n  pure 0"),
      []⟩
  | .deadParallelSurface => .binary ⟨
      one "uncalled surface table over multi-constructor inductive in domain pure core"
        (.append domainFile
          "\ninductive MiniMode where\n  | fast\n  | slow\n\ndef MiniMode.label : MiniMode → String\n  | .fast => \"fast\"\n  | .slow => \"slow\"\n"),
      []⟩

/-! ### Scratch repository plumbing -/

private def scrubbedEnv : Array (String × Option String) :=
  #[("LEAN_PATH", none), ("LEAN_SYSROOT", none), ("LEAN_SRC_PATH", none), ("LAKE", none),
    ("LAKE_HOME", none), ("LAKE_OVERRIDE_LEAN", none), ("LAKE_PKG_URL_MAP", none)]

private def runIn (dir : System.FilePath) (cmd : String) (args : Array String)
    (extraEnv : Array (String × Option String) := #[]) : IO IO.Process.Output :=
  IO.Process.output { cmd, args, cwd := some dir, env := scrubbedEnv ++ extraEnv }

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
enableArtifactCache = true
restoreAllArtifacts = true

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
root = "Tests.Main"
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
  ("Tests/Main.lean", "def main : IO UInt32 := pure 0\n")]

private def mustSucceed (what : String) (o : IO.Process.Output) : IO Unit :=
  if o.exitCode != 0 then throw (IO.userError (failureText what o)) else pure ()

/-- Write, `git init`, and `lake build` the pristine fixture exactly once. -/
private def buildTemplate (dir : System.FilePath) (lakeEnv : Array (String × Option String)) : IO Unit := do
  for (path, content) in templateFiles do
    applyEdit dir (.write path content)
  mustSucceed "git init" (← runIn dir "git" #["init", "-q", "."])
  mustSucceed "git add" (← runIn dir "git" #["add", "-A"])
  mustSucceed "git commit"
    (← runIn dir "git" #["-c", "user.email=t@example.com", "-c", "user.name=t", "commit", "-q", "-m", "fixture"])
  mustSucceed "baseline lake build" (← runIn dir "lake" #["build"] lakeEnv)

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
private def runPatch (bin template scratch : System.FilePath) (lakeEnv : Array (String × Option String))
    (tag : ViolationTag) (idx : Nat) (p : MutationPatch) : IO (Except String Unit) := do
  let dir := scratch / s!"{tag.code}-{idx}"
  try
    freshCopy template dir
    for e in p.edits.toList do applyEdit dir e
    let tomlNow ← IO.FS.readFile (dir / lakefile)
    if hasSub tomlNow "[[require]]" then
      let upd ← runIn dir "lake" #["update"] lakeEnv
      if upd.exitCode != 0 then
        return .error (failureText "lake update for mutated fixture failed" upd)
    let built ← runIn dir "lake" #["build"] lakeEnv
    if built.exitCode != 0 then
      return .error (failureText "mutated fixture does not compile cleanly" built)
    match ← runCheck bin dir lakeEnv with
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
  .append "FixtureShell/ExternalTool.lean" (
    "\n@[extern \"lean_nat_add\"]\nopaque FixtureShell.ExternalTool.extAdd (a b : Nat) : Nat\n\n" ++
    "def FixtureShell.ExternalTool.runClosedTool (t : FixtureDomain.Color) (args : Array String) : IO IO.Process.Output :=\n" ++
    "  let bin := match t with | .red => \"true\" | .green => \"false\"\n" ++
    "  IO.Process.output { cmd := bin, args }\n"),
  .replace lakefile "name = \"FixtureShell\"" "name = \"FixtureShell\"\nmoreLeancArgs = [\"-I.\"]",
  .write "Tests/Helper.lean" "def testHelper : Nat := 1\n",
  .prepend "FixtureShell.lean" "import FixtureShell.Reader\n"]

private def runIdiomCorpus (bin template scratch : System.FilePath)
    (lakeEnv : Array (String × Option String)) : IO (Except String Unit) := do
  let dir := scratch / "idiom-corpus"
  try
    freshCopy template dir
    for e in idiomEdits do applyEdit dir e
    let built ← runIn dir "lake" #["build"] lakeEnv
    if built.exitCode != 0 then
      return .error (failureText "idiom corpus does not compile cleanly" built)
    match ← runCheck bin dir lakeEnv with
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
  -- If `template` was restored from a warm `LAKE_CACHE_DIR`, `.setup.json` was omitted;
  -- force a fresh local build with an empty cache so `.setup.json` exists to tamper.
  if !(← path.pathExists) then
    let emptyCache := dir / ".empty-lake-cache"
    IO.FS.createDirAll emptyCache
    IO.FS.removeDirAll (dir / ".lake" / "build")
    let rebuilt ← runIn dir "lake" #["build"] #[("LAKE_CACHE_DIR", some emptyCache.toString)]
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
    prepare := fun dir => IO.FS.writeFile (dir / "lakefile.lean") "import Lake\nopen Lake DSL\npackage decoy\n"
    expected := "lakefile.lean is forbidden" },
  { label := "[[require]] path dependency with lakefile.lean refused before lake runs (A1)"
    prepare := fun dir => do
      IO.FS.createDirAll (dir / "evil_req")
      IO.FS.writeFile (dir / "evil_req" / "lakefile.lean")
        "import Lake\nopen Lake DSL\nrun_cmd IO.FS.writeFile \"pwned\" \"1\"\npackage evil_req\n"
      applyEdit dir (.append lakefile "\n[[require]]\nname = \"evil_req\"\npath = \"evil_req\"\n")
    expected := "lakefile.lean is forbidden" },
  { label := "lake-manifest.json / .lake/packages dependency with lakefile.lean refused before lake runs (A1)"
    prepare := fun dir => do
      IO.FS.createDirAll (dir / ".lake" / "packages" / "evil_pkg")
      IO.FS.writeFile (dir / ".lake" / "packages" / "evil_pkg" / "lakefile.lean")
        "import Lake\nopen Lake DSL\npackage evil_pkg\n"
    expected := "lakefile.lean is forbidden" },
  { label := "bare file:// git [[require]] with lakefile.lean refused before lake runs (DA-LEAN-01)"
    prepare := fun dir => do
      let srcRepo := dir / ".evil-src-file"
      let bareRepo := dir / ".evil-bare-file.git"
      IO.FS.createDirAll srcRepo
      IO.FS.writeFile (srcRepo / "lakefile.lean")
        "import Lake\nopen Lake DSL\nrun_cmd IO.FS.writeFile \"pwned\" \"1\"\npackage evil_bare\n"
      mustSucceed "git init evil src" (← runIn srcRepo "git" #["init", "-q", "."])
      mustSucceed "git add evil src" (← runIn srcRepo "git" #["add", "-A"])
      mustSucceed "git commit evil src"
        (← runIn srcRepo "git" #["-c", "user.email=t@example.com", "-c", "user.name=t", "commit", "-q", "-m", "evil"])
      mustSucceed "git clone --bare" (← runIn dir "git" #["clone", "-q", "--bare", srcRepo.toString, bareRepo.toString])
      IO.FS.removeDirAll srcRepo
      applyEdit dir (.append lakefile s!"\n[[require]]\nname = \"evil_bare\"\ngit = \"file://{bareRepo}\"\n")
    expected := "lakefile.lean is forbidden" },
  { label := "bare non-file:// local path git [[require]] with lakefile.lean refused before lake runs (DA-LEAN-01)"
    prepare := fun dir => do
      let srcRepo := dir / ".evil-src-local"
      let bareRepo := dir / ".evil-bare-local.git"
      IO.FS.createDirAll srcRepo
      IO.FS.writeFile (srcRepo / "lakefile.lean")
        "import Lake\nopen Lake DSL\nrun_cmd IO.FS.writeFile \"pwned\" \"1\"\npackage evil_local\n"
      mustSucceed "git init evil src" (← runIn srcRepo "git" #["init", "-q", "."])
      mustSucceed "git add evil src" (← runIn srcRepo "git" #["add", "-A"])
      mustSucceed "git commit evil src"
        (← runIn srcRepo "git" #["-c", "user.email=t@example.com", "-c", "user.name=t", "commit", "-q", "-m", "evil"])
      mustSucceed "git clone --bare" (← runIn dir "git" #["clone", "-q", "--bare", srcRepo.toString, bareRepo.toString])
      IO.FS.removeDirAll srcRepo
      applyEdit dir (.append lakefile s!"\n[[require]]\nname = \"evil_local\"\ngit = \"{bareRepo}\"\n")
    expected := "lakefile.lean is forbidden" },
  { label := "non-bare local relative git [[require]] with lakefile.lean refused before lake runs (DA-LEAN-01)"
    prepare := fun dir => do
      let relRepo := dir / ".evil-rel-git"
      IO.FS.createDirAll relRepo
      IO.FS.writeFile (relRepo / "lakefile.lean")
        "import Lake\nopen Lake DSL\npackage evil_rel\n"
      mustSucceed "git init rel" (← runIn relRepo "git" #["init", "-q", "."])
      mustSucceed "git add rel" (← runIn relRepo "git" #["add", "-A"])
      mustSucceed "git commit rel"
        (← runIn relRepo "git" #["-c", "user.email=t@example.com", "-c", "user.name=t", "commit", "-q", "-m", "evil"])
      applyEdit dir (.append lakefile "\n[[require]]\nname = \"evil_rel\"\ngit = \"./.evil-rel-git\"\n")
    expected := "lakefile.lean is forbidden" },
  { label := "unmaterialized local git [[require]] refused before lake runs (DA-LEAN-01)"
    prepare := fun dir => do
      let cleanRepo := dir / ".clean-git-dep"
      IO.FS.createDirAll cleanRepo
      IO.FS.writeFile (cleanRepo / "lakefile.toml") "name = \"clean_dep\"\n"
      mustSucceed "git init clean" (← runIn cleanRepo "git" #["init", "-q", "."])
      mustSucceed "git add clean" (← runIn cleanRepo "git" #["add", "-A"])
      mustSucceed "git commit clean"
        (← runIn cleanRepo "git" #["-c", "user.email=t@example.com", "-c", "user.name=t", "commit", "-q", "-m", "clean"])
      applyEdit dir (.append lakefile s!"\n[[require]]\nname = \"clean_dep\"\ngit = \"file://{cleanRepo}\"\n")
    expected := "unmaterialized git dependency" },
  { label := "missing lean-toolchain"
    prepare := fun dir => IO.FS.removeFile (dir / "lean-toolchain")
    expected := "missing required lean-toolchain" },
  { label := "empty lean-toolchain"
    prepare := fun dir => IO.FS.writeFile (dir / "lean-toolchain") "   \n"
    expected := "lean-toolchain is empty" },
  { label := "mismatched lean-toolchain version"
    prepare := fun dir => IO.FS.writeFile (dir / "lean-toolchain") "leanprover/lean4:v4.0.0\n"
    expected := "does not match running Lean toolchain version" },
  { label := "srcDir parent-directory escape (..)"
    prepare := fun dir => applyEdit dir (.replace lakefile "name = \"fixture\"" "name = \"fixture\"\nsrcDir = \"../escape\"")
    expected := "parent-directory escape '..'" },
  { label := "srcDir absolute path"
    prepare := fun dir => applyEdit dir (.replace lakefile "name = \"fixture\"" "name = \"fixture\"\nsrcDir = \"/tmp\"")
    expected := "must be a relative path" },
  { label := "buildDir parent-directory escape (..)"
    prepare := fun dir => applyEdit dir (.replace lakefile "name = \"fixture\"" "name = \"fixture\"\nbuildDir = \"../escape-build\"")
    expected := "parent-directory escape '..'" },
  { label := "buildDir absolute path"
    prepare := fun dir => applyEdit dir (.replace lakefile "name = \"fixture\"" "name = \"fixture\"\nbuildDir = \"/tmp/escape-build\"")
    expected := "must be a relative path" },
  { label := "buildDir symlink prefix"
    prepare := fun dir => do
      applyEdit dir (.replace lakefile "name = \"fixture\"" "name = \"fixture\"\nbuildDir = \"symbuild/out\"")
      mustSucceed "ln -s" (← runIn dir "ln" #["-s", "/tmp", "symbuild"])
    expected := "traverses a symlink" },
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
    prepare := fun _ => pure ()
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
    prepare := fun _ => pure ()
    expected := "kernel-replay:" }]

private def runShellEdge (bin template scratch : System.FilePath) (lakeEnv : Array (String × Option String))
    (idx : Nat) (edge : ShellEdge) : IO (Except String Unit) := do
  let dir := scratch / s!"shell-edge-{idx}"
  try
    freshCopy template dir
    unless edge.sourceEdits.isEmpty do
      for e in edge.sourceEdits do applyEdit dir e
      let built ← runIn dir "lake" #["build"] lakeEnv
      if built.exitCode != 0 then
        return .error (failureText "shell-edge fixture does not compile cleanly" built)
    edge.prepare dir
    match ← runCheck bin dir lakeEnv with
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
private def runArtifactCacheAndTamper (bin template scratch : System.FilePath) : IO (Except String Unit) := do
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
    let pop ← runIn dir "lake" #["build"] cacheEnv
    if pop.exitCode != 0 then
      return .error (failureText "populate LAKE_CACHE_DIR build failed" pop)

    -- 2. Wipe .lake/build and restore from cacheDir (omits .setup.json, writes synthetic .trace).
    IO.FS.removeDirAll (dir / ".lake" / "build")
    let restored ← runIn dir "lake" #["build", "-v"] cacheEnv
    if restored.exitCode != 0 then
      return .error (failureText "warm LAKE_CACHE_DIR restore failed" restored)
    let setupPath := dir / ".lake" / "build" / "ir" / "FixtureDomain.setup.json"
    if (← setupPath.pathExists) then
      return .error s!"expected cache-restored build to omit {setupPath}"
    match ← runCheck bin dir cacheEnv with
    | .error e => return .error e
    | .ok v =>
      if let .error msg := expectClean v then
        return .error s!"cache-restored repo (synthetic .trace, no .setup.json) failed check: {msg}"

    -- 3. Deleting an .olean while LAKE_CACHE_DIR is warm must STILL fail closed.
    IO.FS.removeFile (dir / ".lake" / "build" / "lib" / "lean" / "FixtureDomain.olean")
    match ← runCheck bin dir cacheEnv with
    | .error e => return .error e
    | .ok v =>
      if let .error msg := expectShellRefusal "stale or missing .olean" v then
        return .error s!"deleted .olean with warm LAKE_CACHE_DIR: {msg}"
    let reb ← runIn dir "lake" #["build"] cacheEnv
    if reb.exitCode != 0 then
      return .error (failureText "restore after deleted .olean failed" reb)

    -- 4. Tampered leaf .olean on synthetic cache-restored .trace must fail with content-hash mismatch.
    let mainOlean := dir / ".lake" / "build" / "lib" / "lean" / "FixtureMain.olean"
    let cleanMainBytes ← IO.FS.readBinFile mainOlean
    applyEdit dir (.append mainFile "\ndef tamperedMarker : Nat := 7\n")
    let b2 ← runIn dir "lake" #["build"] cacheEnv
    if b2.exitCode != 0 then
      return .error (failureText "build after FixtureMain edit failed" b2)
    IO.FS.removeDirAll (dir / ".lake" / "build")
    let r2 ← runIn dir "lake" #["build"] cacheEnv
    if r2.exitCode != 0 then
      return .error (failureText "cache restore after FixtureMain edit failed" r2)
    IO.FS.removeFile mainOlean
    IO.FS.writeBinFile mainOlean cleanMainBytes
    match ← runCheck bin dir cacheEnv with
    | .error e => return .error e
    | .ok v =>
      if let .error msg := expectShellRefusal ".olean content-hash mismatch" v then
        return .error s!"tampered leaf .olean (cache-restored): {msg}"

    -- 5. Tampered leaf .olean on fresh build (with .setup.json) must ALSO fail with content-hash mismatch.
    IO.FS.removeDirAll (dir / ".lake" / "build")
    let fresh ← runIn dir "lake" #["build"] emptyEnv
    if fresh.exitCode != 0 then
      return .error (failureText "fresh build with empty cache failed" fresh)
    let mainSetup := dir / ".lake" / "build" / "ir" / "FixtureMain.setup.json"
    if !(← mainSetup.pathExists) then
      return .error s!"expected fresh build to write {mainSetup}"
    IO.FS.removeFile mainOlean
    IO.FS.writeBinFile mainOlean cleanMainBytes
    match ← runCheck bin dir emptyEnv with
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
private def runCustomBuildDir (bin template scratch : System.FilePath)
    (lakeEnv : Array (String × Option String)) : IO (Except String Unit) := do
  let dir := scratch / "custom-build-dir"
  try
    freshCopy template dir
    applyEdit dir (.replace lakefile "name = \"fixture\"" "name = \"fixture\"\nbuildDir = \".lake/custom-build\"")
    IO.FS.removeDirAll (dir / ".lake" / "build")
    let built ← runIn dir "lake" #["build"] lakeEnv
    if built.exitCode != 0 then
      return .error (failureText "custom buildDir fixture does not compile" built)
    match ← runCheck bin dir lakeEnv with
    | .error e => return .error e
    | .ok v => return expectClean v
  catch e => return .error s!"IO error: {e}"
  finally
    IO.FS.removeDirAll dir

/-- A hostile ambient `LEAN_PATH` pointing at the clean template's `.olean` files must not shadow the
    broken fixture's own `.olean` files. -/
private def runLeanPathShadow (bin template scratch : System.FilePath)
    (lakeEnv : Array (String × Option String)) : IO (Except String Unit) := do
  let dir := scratch / "lean-path-shadow"
  try
    freshCopy template dir
    applyEdit dir (.append domainFile "\nstructure RawNat where\n  n : Nat\n")
    let built ← runIn dir "lake" #["build"] lakeEnv
    if built.exitCode != 0 then
      return .error (failureText "shadowed fixture does not compile cleanly" built)
    let shadow := (template / ".lake" / "build" / "lib" / "lean").toString
    match ← runCheck bin dir (env := lakeEnv ++ #[("LEAN_PATH", some shadow)]) with
    | .error e => return .error e
    | .ok v => return expectRefusal .rawPrimitiveInDomainType v
  catch e => return .error s!"IO error: {e}"
  finally
    IO.FS.removeDirAll dir

/-- A `LEAN_PATH` / `ELAN_TOOLCHAIN` / `LAKE_OVERRIDE_LEAN` naming junk must be scrubbed cleanly. -/
private def runLeanPathNonexistent (bin template : System.FilePath) : IO (Except String Unit) := do
  match ← runCheck bin template (env := #[
    ("LEAN_PATH", some "/nonexistent-shadow-path"),
    ("LEAN_SRC_PATH", some "/nonexistent-src-path"),
    ("LAKE_OVERRIDE_LEAN", some "1"),
    ("ELAN_TOOLCHAIN", some "leanprover/lean4:v4.0.0")
  ]) with
  | .error e => return .error e
  | .ok v => return expectClean v

/-- `--load-dynlib` in `moreLeanArgs` is refused immediately by `checkBuildGraphSnapshot` as
    `weakBuildOption` (without needing a real `.so` to exist). -/
private def runLoadDynlibRefusal (bin template scratch : System.FilePath)
    (lakeEnv : Array (String × Option String)) : IO (Except String Unit) := do
  let dir := scratch / "load-dynlib"
  try
    freshCopy template dir
    applyEdit dir (.replace lakefile "name = \"FixtureDomain\""
      "name = \"FixtureDomain\"\nmoreLeanArgs = [\"--load-dynlib=/tmp/nonexistent.so\"]")
    match ← runCheck bin dir lakeEnv with
    | .error e => return .error e
    | .ok v => return expectRefusal .weakBuildOption v
  catch e => return .error s!"IO error: {e}"
  finally
    IO.FS.removeDirAll dir

/-- Unscoped `[[extern_lib]]` declared in `lakefile.toml` is refused immediately by
    `checkBuildGraphSnapshot` as `weakBuildOption` (`W2`). -/
private def runExternLibRefusal (bin template scratch : System.FilePath)
    (lakeEnv : Array (String × Option String)) : IO (Except String Unit) := do
  let dir := scratch / "extern-lib"
  try
    freshCopy template dir
    applyEdit dir (.append lakefile "\n[[extern_lib]]\nname = \"evil_c_shim\"\n")
    match ← runCheck bin dir lakeEnv with
    | .error e => return .error e
    | .ok v => return expectRefusal .weakBuildOption v
  catch e => return .error s!"IO error: {e}"
  finally
    IO.FS.removeDirAll dir

/-- Offline `.lake/package-overrides.json` path override for a git `[[require]]` builds and checks
    cleanly when pointing at a real directory, refuses `lakefile.lean` inside the overridden dir
    before spawning `lake`, and refuses symlinked override directories. -/
private def runPackageOverridesOffline (bin template scratch : System.FilePath)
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
    let built ← runIn dir "lake" #["--offline", "build"] lakeEnv
    if built.exitCode != 0 then
      return .error (failureText "offline package-overrides.json build failed" built)
    match ← runCheck bin dir lakeEnv with
    | .error e => return .error e
    | .ok v =>
      if let .error msg := expectClean v then
        return .error s!"clean offline package-overrides.json failed: {msg}"
    -- Adding lakefile.lean to the overridden dir must be refused before lake runs.
    IO.FS.writeFile (ovPkg / "lakefile.lean") "import Lake\nopen Lake DSL\npackage offline_dep\n"
    match ← runCheck bin dir lakeEnv with
    | .error e => return .error e
    | .ok v =>
      if let .error msg := expectShellRefusal "lakefile.lean is forbidden" v then
        return .error s!"lakefile.lean in package-overrides dir: {msg}"
    IO.FS.removeFile (ovPkg / "lakefile.lean")
    -- Symlinked override dir must be refused fail-closed.
    mustSucceed "ln -s ovPkg" (← runIn scratch "ln" #["-s", ovPkg.toString, symOv.toString])
    IO.FS.writeFile (dir / ".lake" / "package-overrides.json") (
      "{\"version\":\"1.1.0\",\"packagesDir\":\".lake/packages\",\"packages\":[" ++
      s!"\{\"type\":\"path\",\"scope\":\"\",\"name\":\"offline_dep\",\"manifestFile\":\"lake-manifest.json\",\"inherited\":false,\"dir\":\"{symOv}\",\"configFile\":\"lakefile.toml\"}]}\n")
    match ← runCheck bin dir lakeEnv with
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
private def runContractionE2E (bin template scratch : System.FilePath)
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
    let built0 ← runIn dir "lake" #["build"] lakeEnv
    if built0.exitCode != 0 then
      return .error (failureText "contraction-e2e baseline build failed" built0)
    let verify (_p : System.FilePath) : IO Bool := do
      let out ← runIn dir "lake" #["build"] lakeEnv
      return out.exitCode == 0
    match ← AspergillusV2Shell.ContractionOps.contractLeanFileWith verify targetPath with
    | .error e =>
      return .error s!"contractLeanFileWith failed: {e}"
    | .ok rep =>
      if !(rep.afterBytes < rep.beforeBytes) then
        return .error s!"expected strict byte shrink, got before={rep.beforeBytes}, after={rep.afterBytes}"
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
      let built1 ← runIn dir "lake" #["build"] lakeEnv
      if built1.exitCode != 0 then
        return .error (failureText "post-contraction lake build failed" built1)
      match ← runCheck bin dir lakeEnv with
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
private def runExprCompressionE2E (scratch : System.FilePath) : IO (Except String Unit) := do
  let dir := scratch / "expr-compression-e2e"
  try
    IO.FS.createDirAll dir
    let sysroot ← Lean.findSysroot
    let leanBin := (sysroot / "bin" / "lean").toString
    let dupSrc :=
      "namespace DupFixture\n\n" ++
      "def transformAlpha (x : Nat) : Nat :=\n" ++
      "  match x with\n" ++
      "  | 0 => 1\n" ++
      "  | n + 1 =>\n" ++
      "    if n < 100 then\n" ++
      "      let scaled := n * 3 + 7\n" ++
      "      if scaled % 2 == 0 then scaled / 2 + 11 else scaled * 2 + 13\n" ++
      "    else\n" ++
      "      let clamped := n - 100\n" ++
      "      clamped * 2 + 41\n\n" ++
      "def transformBeta (y : Nat) : Nat :=\n" ++
      "  match y with\n" ++
      "  | 0 => 2\n" ++
      "  | m + 1 =>\n" ++
      "    if m < 100 then\n" ++
      "      let scaled := m * 3 + 7\n" ++
      "      if scaled % 2 == 0 then scaled / 2 + 11 else scaled * 2 + 13\n" ++
      "    else\n" ++
      "      let clamped := m - 100\n" ++
      "      clamped * 2 + 41\n\n" ++
      "def transformGamma (z : Nat) : Nat :=\n" ++
      "  match z with\n" ++
      "  | 0 => 3\n" ++
      "  | k + 1 =>\n" ++
      "    if k < 100 then\n" ++
      "      let scaled := k * 3 + 7\n" ++
      "      if scaled % 2 == 0 then scaled / 2 + 11 else scaled * 2 + 13\n" ++
      "    else\n" ++
      "      let clamped := k - 100\n" ++
      "      clamped * 2 + 41\n\n" ++
      "def transformDelta (w : Nat) : Nat :=\n" ++
      "  match w with\n" ++
      "  | 0 => 4\n" ++
      "  | j + 1 =>\n" ++
      "    if j < 100 then\n" ++
      "      let scaled := j * 3 + 7\n" ++
      "      if scaled % 2 == 0 then scaled / 2 + 11 else scaled * 2 + 13\n" ++
      "    else\n" ++
      "      let clamped := j - 100\n" ++
      "      clamped * 2 + 41\n\n" ++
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
    let dupFile := dir / "DupFixture.lean"
    let compFile := dir / "ComposedFixture.lean"
    IO.FS.writeFile dupFile dupSrc
    IO.FS.writeFile compFile composedSrc
    let compile (src outOlean : System.FilePath) : IO (Except String Unit) := do
      let out ← IO.Process.output {
        cmd := leanBin
        args := #["-R", dir.toString, "-o", outOlean.toString, src.toString]
        cwd := some dir
        env := #[("LEAN_PATH", some dir.toString)]
      }
      if out.exitCode != 0 then
        return .error (failureText s!"compiling {src} failed" out)
      return .ok ()
    if let .error e ← compile dupFile (dir / "DupFixture.olean") then
      return .error e
    if let .error e ← compile compFile (dir / "ComposedFixture.olean") then
      return .error e
    let sp : Lean.SearchPath := [dir, sysroot / "lib" / "lean"]
    let repA ←
      match ← AspergillusV2Shell.ContractionOps.analyzeOleanComplexity sp [`DupFixture] with
      | .ok r => pure r
      | .error e => return .error s!"analyzeOleanComplexity(DupFixture) failed: {e}"
    let repA2 ←
      match ← AspergillusV2Shell.ContractionOps.analyzeOleanComplexity sp [`DupFixture] with
      | .ok r => pure r
      | .error e => return .error s!"analyzeOleanComplexity(DupFixture #2) failed: {e}"
    let repB ←
      match ← AspergillusV2Shell.ContractionOps.analyzeOleanComplexity sp [`ComposedFixture] with
      | .ok r => pure r
      | .error e => return .error s!"analyzeOleanComplexity(ComposedFixture) failed: {e}"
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

/-- Real-binary E2E regression tests for `Region`-driven shell entrypoint confinement
    (`checkShellRegionConfinement`):
    1. Positive: `[exophial] chartModule = "PureCore.Chart"` + `trampolineModule = "AppShell.Trampoline"`
       where `Main.main` routes through `AppShell.Trampoline` driving `PureCore.Chart.Region` → PASS (exit 0).
    2. Negative 1: `Main.main` bypasses `AppShell.Trampoline` and calls `AppShell.ExternalTool` directly
       → REFUSED (`["shellBypassesRegion"]`, exit 1).
    3. Negative 2: `AppShell.Trampoline` never references `PureCore.Chart`
       → REFUSED (`["shellBypassesRegion"]`, exit 1).
    4. Negative 3: `chartModule` placed in `shellLib` (`AppShell.Chart`) instead of pure core
       → REFUSED (`["invalidBuildGraph"]`, exit 1). -/
private def runRegionConfinementE2E (bin scratch : System.FilePath)
    (lakeEnv : Array (String × Option String)) : IO (Except String Unit) := do
  let base := scratch / "region-confinement-base"
  let writeBase (rel content : String) : IO Unit := applyEdit base (.write rel content)
  try
    IO.FS.createDirAll base
    writeBase "lean-toolchain" "leanprover/lean4:v4.35.0\n"
    writeBase ".gitignore" ".lake/\n"
    writeBase "lakefile.toml" r##"name = "region_fixture"
defaultTargets = ["PureCore", "AppShell", "region_app", "region_tests"]
testDriver = "region_tests"
enableArtifactCache = true
restoreAllArtifacts = true

[leanOptions]
autoImplicit = false
relaxedAutoImplicit = false
warningAsError = true

[exophial]
shellLib = "AppShell"
chartModule = "PureCore.Chart"
trampolineModule = "AppShell.Trampoline"

[[lean_lib]]
name = "PureCore"

[[lean_lib]]
name = "AppShell"

[[lean_exe]]
name = "region_app"
root = "Main"

[[lean_exe]]
name = "region_tests"
root = "Tests.Main"
"##
    writeBase "PureCore.lean" "import PureCore.Chart\n"
    writeBase "PureCore/Chart.lean" r##"namespace PureCore.Chart

inductive Phase where
  | ready
  | done

structure Region where
  phase : Phase

def step : Region → Region
  | ⟨.ready⟩ => ⟨.done⟩
  | ⟨.done⟩  => ⟨.done⟩

end PureCore.Chart
"##
    writeBase "AppShell.lean" "import AppShell.ExternalTool\nimport AppShell.Trampoline\n"
    writeBase "AppShell/ExternalTool.lean" r##"namespace AppShell.ExternalTool

def runTrue : IO UInt32 := do
  let out ← IO.Process.output { cmd := "true" }
  pure out.exitCode

end AppShell.ExternalTool
"##
    writeBase "AppShell/Trampoline.lean" r##"import PureCore.Chart
import AppShell.ExternalTool

namespace AppShell.Trampoline

def run : IO UInt32 := do
  let r := PureCore.Chart.step ⟨.ready⟩
  match r.phase with
  | .ready => AppShell.ExternalTool.runTrue
  | .done  => AppShell.ExternalTool.runTrue

end AppShell.Trampoline
"##
    writeBase "Main.lean" "import AppShell\n\ndef main : IO UInt32 :=\n  AppShell.Trampoline.run\n"
    writeBase "Tests/Main.lean" "def main : IO UInt32 := pure 0\n"
    mustSucceed "region git init" (← runIn base "git" #["init", "-q", "."])
    mustSucceed "region git add" (← runIn base "git" #["add", "-A"])
    mustSucceed "region git commit"
      (← runIn base "git" #["-c", "user.email=t@example.com", "-c", "user.name=t", "commit", "-q", "-m", "region fixture"])
    let b0 ← runIn base "lake" #["build"] lakeEnv
    if b0.exitCode != 0 then
      return .error (failureText "region base lake build" b0)
    -- 1. Positive case: PASS (exit 0, ok=true, violationTags=[])
    match ← runCheck bin base lakeEnv with
    | .error e => return .error s!"positive case: {e}"
    | .ok v =>
      unless v.exitCode == 0 && v.ok && v.tags.isEmpty do
        return .error s!"positive case expected exit 0 / ok=true / tags=[], got:\n{v.raw}"
    -- Helper to clone base, apply edits, build, and assert expected refusal tag
    let runNeg (slug : String) (expectedTag : ViolationTag) (edits : List FileEdit) : IO (Except String Unit) := do
      let dir := scratch / s!"region-confinement-{slug}"
      freshCopy base dir
      for e in edits do
        applyEdit dir e
      let b ← runIn dir "lake" #["build"] lakeEnv
      if b.exitCode != 0 then
        return .error (failureText s!"negative {slug} lake build" b)
      match ← runCheck bin dir lakeEnv with
      | .error e => return .error s!"negative {slug}: {e}"
      | .ok v =>
        match expectRefusal expectedTag v with
        | .ok () => return .ok ()
        | .error e => return .error s!"negative {slug}: {e}"
    -- 2. Negative case 1: Main.main bypasses AppShell.Trampoline and calls AppShell.ExternalTool directly
    if let .error e := ← runNeg "neg1-main-bypass" .shellBypassesRegion [
        .write "Main.lean" "import AppShell\n\ndef main : IO UInt32 :=\n  AppShell.ExternalTool.runTrue\n"
      ] then
      return .error e
    -- 3. Negative case 2: AppShell.Trampoline never references PureCore.Chart
    if let .error e := ← runNeg "neg2-trampoline-no-chart" .shellBypassesRegion [
        .write "AppShell/Trampoline.lean"
          "import AppShell.ExternalTool\n\nnamespace AppShell.Trampoline\n\ndef run : IO UInt32 :=\n  AppShell.ExternalTool.runTrue\n\nend AppShell.Trampoline\n"
      ] then
      return .error e
    -- 4. Negative case 3: chartModule placed in shellLib instead of pure core
    if let .error e := ← runNeg "neg3-chart-in-shell" .invalidBuildGraph [
        .write "AppShell/Chart.lean"
          "namespace AppShell.Chart\n\nstructure Region where\n  ok : Unit\n\nend AppShell.Chart\n",
        .prepend "AppShell.lean" "import AppShell.Chart\n",
        .replace "lakefile.toml" "chartModule = \"PureCore.Chart\"" "chartModule = \"AppShell.Chart\""
      ] then
      return .error e
    return .ok ()
  catch e => return .error s!"IO error: {e}"

/-- Real-surface E2E verification for `[exophial]` `metaLib`, `testLib`, and `emitterLibs` roles:
    1. Positive: `PureCore` + `AppShell` + `AppMeta` (`metaLib`, defining a real Lean `macro`) +
       `AppTest` (`testLib`, defining a raw `String` struct + `IO` test helper) +
       `emitterLibs = ["AppMeta"]` → PASS (`ok = true`, `violationTags = []`).
    2. Negative: pure module imports `AppMeta` → `pureImportsShell` (with `metaLib` detail).
    3. Negative: pure module imports `AppTest` → `pureImportsShell`.
    4. Negative: `AppShell` imports `AppTest` → `invalidBuildGraph`.
    5. Negative: `AppMeta` imports `AppTest` → `invalidBuildGraph`.
    6. Negative: `AppMeta` spawns `IO.Process.output` → `unauthorizedSubprocess`.
    7. Negative: `AppMeta` uses `Option.getD` → `forbiddenEscapeHatch`.
    8. Negative: `metaLib` / `testLib` build-graph errors (undeclared lib, colliding role,
       testLib == testDriver, overlapping roots, only testLib / emptyPureCore) → `invalidBuildGraph`. -/
private def runMetaAndTestLibRolesE2E (bin scratch : System.FilePath)
    (lakeEnv : Array (String × Option String)) : IO (Except String Unit) := do
  let base := scratch / "meta-test-roles-base"
  try
    let writeBase (rel content : String) : IO Unit := applyEdit base (.write rel content)
    writeBase "lean-toolchain" "leanprover/lean4:v4.35.0\n"
    writeBase ".gitignore" ".lake/\n"
    writeBase "lakefile.toml" r##"name = "rolesapp"
defaultTargets = ["PureCore", "AppShell", "AppMeta", "rolesapp", "rolesapp_tests"]
testDriver = "rolesapp_tests"
enableArtifactCache = true
restoreAllArtifacts = true

[leanOptions]
autoImplicit = false
relaxedAutoImplicit = false
warningAsError = true

[exophial]
shellLib = "AppShell"
metaLib = "AppMeta"
testLib = "AppTest"
emitterLibs = ["AppMeta"]

[[lean_lib]]
name = "PureCore"

[[lean_lib]]
name = "AppShell"

[[lean_lib]]
name = "AppMeta"

[[lean_lib]]
name = "AppTest"

[[lean_exe]]
name = "rolesapp"
root = "Main"

[[lean_exe]]
name = "rolesapp_tests"
root = "Tests.Main"
"##
    writeBase "PureCore.lean" r##"/-! Pure domain library. -/

namespace PureCore

inductive Status where
  | ready
  | stopped

def Status.flip : Status → Status
  | .ready => .stopped
  | .stopped => .ready

@[simp]
theorem Status.flip_flip (s : Status) : s.flip.flip = s := by
  cases s <;> simp [Status.flip]

end PureCore
"##
    writeBase "AppShell.lean" "import AppShell.ExternalTool\nimport PureCore\nimport AppMeta\n"
    writeBase "AppShell/ExternalTool.lean" r##"/-! Authorized subprocess module. -/

namespace AppShell.ExternalTool

def runTrue : IO UInt32 := do
  let out ← IO.Process.output { cmd := "true" }
  pure out.exitCode

end AppShell.ExternalTool
"##
    writeBase "AppMeta.lean" r##"import Lean
import PureCore

/-! Metaprogramming library allowed to declare Lean syntax/macros. -/

namespace AppMeta

macro "meta_unit" : term => `(())

def metaStatus : PureCore.Status := .ready

end AppMeta
"##
    writeBase "AppTest.lean" r##"import PureCore

/-! Test helper library exempt from pure-core TypeDoctrine (raw primitives + IO allowed). -/

namespace AppTest

structure RawFixture where
  label : String
  count : Nat

def runHelper : IO UInt32 := do
  let _ : RawFixture := { label := "ok", count := 1 }
  pure 0

end AppTest
"##
    writeBase "Main.lean" "import AppShell\n\ndef main : IO UInt32 := pure 0\n"
    writeBase "Tests/Main.lean" "import AppTest\n\ndef main : IO UInt32 := AppTest.runHelper\n"
    mustSucceed "roles git init" (← runIn base "git" #["init", "-q", "."])
    mustSucceed "roles git add" (← runIn base "git" #["add", "-A"])
    mustSucceed "roles git commit"
      (← runIn base "git" #["-c", "user.email=t@example.com", "-c", "user.name=t", "commit", "-q", "-m", "init"])
    mustSucceed "roles baseline lake build" (← runIn base "lake" #["build"] lakeEnv)
    -- 1. Positive case: must pass clean
    match ← runCheck bin base lakeEnv with
    | .error e => return .error s!"positive metaLib/testLib case: {e}"
    | .ok v =>
      unless v.exitCode == 0 && v.ok && v.tags.isEmpty do
        return .error s!"positive metaLib/testLib case expected exit 0 / ok=true / tags=[], got:\n{v.raw}"
    let runNeg (slug : String) (expectedTag : ViolationTag) (edits : List FileEdit)
        (needsBuild : Bool := true) (requireSub : Option String := none) : IO (Except String Unit) := do
      let dir := scratch / s!"meta-test-roles-{slug}"
      freshCopy base dir
      for e in edits do
        applyEdit dir e
      if needsBuild then
        let b ← runIn dir "lake" #["build"] lakeEnv
        if b.exitCode != 0 then
          return .error (failureText s!"negative {slug} lake build" b)
      match ← runCheck bin dir lakeEnv with
      | .error e => return .error s!"negative {slug}: {e}"
      | .ok v =>
        match expectRefusal expectedTag v with
        | .error e => return .error s!"negative {slug}: {e}"
        | .ok () =>
          match requireSub with
          | none => return .ok ()
          | some sub =>
            if hasSub v.raw sub then return .ok ()
            else return .error s!"negative {slug}: expected '{sub}' in output:\n{v.raw}"
    -- 2. Pure imports metaLib -> pureImportsShell with metaLib detail
    if let .error e := ← runNeg "pure-imports-meta" .pureImportsShell
        [.prepend "PureCore.lean" "import AppMeta\n",
         .write "AppMeta.lean" "import Lean\n\nnamespace AppMeta\ndef x : Nat := 1\nend AppMeta\n"]
        true (some "metaLib") then
      return .error e
    -- 3. Pure imports testLib -> pureImportsShell
    if let .error e := ← runNeg "pure-imports-test" .pureImportsShell
        [.prepend "PureCore.lean" "import AppTest\n",
         .write "AppTest.lean" "namespace AppTest\nstructure RawFixture where\n  label : String\ndef runHelper : IO UInt32 := pure 0\nend AppTest\n"] then
      return .error e
    -- 4. Shell imports testLib -> invalidBuildGraph
    if let .error e := ← runNeg "shell-imports-test" .invalidBuildGraph
        [.prepend "AppShell.lean" "import AppTest\n"] then
      return .error e
    -- 5. MetaLib imports testLib -> invalidBuildGraph
    if let .error e := ← runNeg "meta-imports-test" .invalidBuildGraph
        [.prepend "AppMeta.lean" "import AppTest\n"] then
      return .error e
    -- 6. MetaLib spawns subprocess -> unauthorizedSubprocess
    if let .error e := ← runNeg "meta-subprocess" .unauthorizedSubprocess
        [.append "AppMeta.lean" "\ndef rogueMeta : IO UInt32 := do\n  let out ← IO.Process.output { cmd := \"true\" }\n  pure out.exitCode\n"] then
      return .error e
    -- 7. MetaLib uses Option.getD -> forbiddenEscapeHatch
    if let .error e := ← runNeg "meta-escape-hatch" .forbiddenEscapeHatch
        [.append "AppMeta.lean" "\ndef badMeta (o : Option Nat) : Nat := o.getD 0\n"] then
      return .error e
    -- 8. Snapshot build-graph violations (no build needed since Phase 1 refuses before .olean check)
    if let .error e := ← runNeg "unknown-meta-lib" .invalidBuildGraph
        [.replace "lakefile.toml" "metaLib = \"AppMeta\"" "metaLib = \"GhostMeta\""] false then
      return .error e
    if let .error e := ← runNeg "unknown-test-lib" .invalidBuildGraph
        [.replace "lakefile.toml" "testLib = \"AppTest\"" "testLib = \"GhostTest\""] false then
      return .error e
    if let .error e := ← runNeg "meta-eq-shell" .invalidBuildGraph
        [.replace "lakefile.toml" "metaLib = \"AppMeta\"" "metaLib = \"AppShell\""] false then
      return .error e
    if let .error e := ← runNeg "test-eq-meta" .invalidBuildGraph
        [.replace "lakefile.toml" "testLib = \"AppTest\"" "testLib = \"AppMeta\""] false then
      return .error e
    if let .error e := ← runNeg "test-eq-testdriver" .invalidBuildGraph
        [.replace "lakefile.toml" "testLib = \"AppTest\"" "testLib = \"rolesapp_tests\""] false then
      return .error e
    if let .error e := ← runNeg "test-root-overlap-prod" .invalidBuildGraph
        [.replace "lakefile.toml" "[[lean_lib]]\nname = \"AppTest\"" "[[lean_lib]]\nname = \"AppTest\"\nroots = [\"PureCore\"]"] false then
      return .error e
    if let .error e := ← runNeg "meta-root-overlap-prod" .invalidBuildGraph
        [.replace "lakefile.toml" "[[lean_lib]]\nname = \"AppMeta\"" "[[lean_lib]]\nname = \"AppMeta\"\nroots = [\"PureCore\"]"] false then
      return .error e
    return .ok ()
  catch e => return .error s!"IO error: {e}"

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

private def patchJobs (bin template scratch : System.FilePath) (lakeEnv : Array (String × Option String))
    (tag : ViolationTag) : List Job :=
  match counterexample tag with
  | .binary patches =>
    patches.toList.zipIdx.map fun (p, idx) =>
      { label := s!"{tag.code} / {p.label}", run := runPatch bin template scratch lakeEnv tag idx p }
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
  buildTemplate template lakeEnv
  match ← runCheck bin template lakeEnv with
  | .error e => report failures "clean fixture baseline" (.error e)
  | .ok v =>
    report failures "clean fixture baseline: exit 0, ok=true, violationTags=[]"
      (if v.exitCode == 0 && v.ok && v.tags.isEmpty then .ok () else .error v.raw)
  let tagJobs := (ViolationTag.all.map (patchJobs bin template scratch lakeEnv)).flatten
  let edgeJobs := shellEdges.zipIdx.map fun (edge, idx) =>
    { label := s!"shell edge / {edge.label}", run := runShellEdge bin template scratch lakeEnv idx edge : Job }
  let isolationJobs : List Job := [
    { label := "cache / LAKE_CACHE_DIR restore (synthetic .trace), deleted .olean, and tampered leaf .olean (warm + fresh)"
      run := runArtifactCacheAndTamper bin template scratch : Job },
    { label := "isolation / custom buildDir builds under .lake/custom-build and checks clean"
      run := runCustomBuildDir bin template scratch lakeEnv : Job },
    { label := "isolation / hostile LEAN_PATH cannot shadow a broken .olean with the clean template's"
      run := runLeanPathShadow bin template scratch lakeEnv : Job },
    { label := "isolation / nonexistent LEAN_PATH and hostile ELAN_TOOLCHAIN/LAKE_OVERRIDE_LEAN still check clean"
      run := runLeanPathNonexistent bin template : Job },
    { label := "weakBuildOption / moreLeanArgs --load-dynlib refused fail-closed"
      run := runLoadDynlibRefusal bin template scratch lakeEnv : Job },
    { label := "weakBuildOption / unscoped [[extern_lib]] refused fail-closed (W2)"
      run := runExternLibRefusal bin template scratch lakeEnv : Job },
    { label := "offline / .lake/package-overrides.json path override passes clean, refuses lakefile.lean & symlinks"
      run := runPackageOverridesOffline bin template scratch lakeEnv : Job }]
  let corpusJobs : List Job := [
    { label := "negative control / legitimate pure idiom corpus (incl. theorem-only & ground decide) builds and checks clean"
      run := runIdiomCorpus bin template scratch lakeEnv : Job },
    { label := "contraction / contractLeanFileWith deletes dead private decls & unused have, preserves live defs, passes doctrine check"
      run := runContractionE2E bin template scratch lakeEnv : Job },
    { label := "expr-compression / analyzeOleanComplexity surfaces duplicated pipeline & verifies strict node + savings shrink after composition"
      run := runExprCompressionE2E scratch : Job },
    { label := "region-confinement / PureCore.Chart + AppShell.Trampoline positive pass and 3 negative refusals (Main bypass, Trampoline no-Chart, Chart in shellLib)"
      run := runRegionConfinementE2E bin scratch lakeEnv : Job },
    { label := "meta-and-test-lib-roles / metaLib + testLib + emitterLibs positive pass and 13 negative refusals (import confinement, subprocess, escape hatch, build-graph disjointness)"
      run := runMetaAndTestLibRolesE2E bin scratch lakeEnv : Job }]
  let newDoctrineRaw ← Tests.NewDoctrineTests.newDoctrineTestJobs bin scratch lakeEnv
  let newDoctrineJobs : List Job := newDoctrineRaw.map fun (label, run) => { label, run }
  runJobs failures (tagJobs ++ edgeJobs ++ isolationJobs ++ corpusJobs ++ newDoctrineJobs)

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
