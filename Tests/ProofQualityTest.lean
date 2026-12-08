import Lean
import AspergillusV2.ProofQuality

/-!
  Real-surface test for `AspergillusV2.ProofQuality.checkProofQuality`.
  Run: `lake env lean --run Tests/ProofQualityTest.lean`.

  Every fixture is a real Lean module compiled to `.olean` by the real `lean` binary under
  `/tmp/aspergillus-pq-test-*` (removed on exit), then imported with `loadExts := true` and
  inspected exactly as production would. Positive fixtures must yield exactly their expected tag;
  the clean baseline and the self-check on `AspergillusV2` must yield nothing unexpected.
-/

open Lean
open AspergillusV2.ProofQuality
open AspergillusV2.Types.Values

/-- One fixture: its modules (name, source) and the tags `checkProofQuality` must report. -/
private structure Fixture where
  label    : String
  modules  : List (String × String)
  expected : List ProofQualityTag

private def cleanSource : String := "
inductive Color where | red | green deriving DecidableEq, Repr

def Color.next : Color → Color | .red => .green | .green => .red

def Color.index : Color → Nat | .red => 0 | .green => 1

@[simp] theorem Color.index_next_lt (c : Color) : c.next.index < 2 := by cases c <;> decide
theorem double_eq (n : Nat) : n + n = 2 * n := by omega
theorem succ_gt (n : Nat) : n < n + 1 := by omega
theorem add_comm3 (a b c : Nat) : a + b + c = c + b + a := by omega
theorem mul_two (n : Nat) : n * 2 = n + n := by omega
"

private def reexportSource : String := "
theorem base_zero (n : Nat) : n + 0 = n := by omega
theorem wrapped_zero (n : Nat) : n + 0 = n := base_zero n
"

private def trivialCasesSource : String := "
inductive Outcome where | ok | bad | worse

def Outcome.code : Outcome → Nat | .ok => 0 | .bad => 1 | .worse => 2

theorem outcome_code_exists (o : Outcome) : ∃ n, o.code = n := by cases o <;> exact ⟨_, rfl⟩
"

private def echoSource : String := "
def isBig (n : Nat) : Bool := if n.succ > 100 then true else false

theorem isBig_of (n : Nat) (h : n.succ > 100) : isBig n = true := by simp [isBig, h]

theorem unknown_token (x : Nat) (h1 : x ≠ 1) (h2 : x ≠ 2) (h3 : x ≠ 3) : x = 0 ∨ x > 3 := by omega
"

private def duplicateA : String := "
private theorem ne_helper (a b : Nat) (h : a ≠ 0) : a + b ≠ 0 := by omega
theorem useA (a : Nat) (h : a ≠ 0) : a + 1 ≠ 0 := ne_helper a 1 h
"

private def duplicateB : String := "
private theorem ne_helper (a b : Nat) (h : a ≠ 0) : a + b ≠ 0 := by omega
theorem useB (a : Nat) (h : a ≠ 0) : a + 2 ≠ 0 := ne_helper a 2 h
"

private def scalarChainSource : String := "
def tagOf (n : Nat) : Nat :=
  if n == 0 then 10 else if n == 1 then 11 else if n == 2 then 12 else 13
"

private def conjSource : String := "
def allPos : List Nat → Prop
  | [] => True
  | x :: xs => x > 0 ∧ (allPos xs ∧ True)
"

private def bitBlastSource : String := "
theorem bits_eq (x y w : Nat) (h : ∀ i, x.testBit i = y.testBit i) : x = y := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases h1 : i = 0
  · exact h i
  by_cases h2 : i = 1
  · exact h i
  by_cases h3 : i = 2
  · exact h i
  exact h i
"

private def noSimpSource : String := "
theorem t1 (n : Nat) : n + 0 = n := by omega
theorem t2 (n : Nat) : 0 + n = n := by omega
theorem t3 (n : Nat) : n * 1 = n := by omega
theorem t4 (n : Nat) : 1 * n = n := by omega
theorem t5 (n : Nat) : n - 0 = n := by omega
"

private def fixtures : List Fixture := [
  { label := "clean baseline", modules := [("PQClean.Main", cleanSource)], expected := [] },
  { label := "reexportWrapperTheorem", modules := [("PQReexport.Main", reexportSource)],
    expected := [.reexportWrapperTheorem] },
  { label := "trivialCasesRflRestatement", modules := [("PQTrivial.Main", trivialCasesSource)],
    expected := [.trivialCasesRflRestatement] },
  { label := "echoingOrHardcodedNegationHyp", modules := [("PQEcho.Main", echoSource)],
    expected := [.echoingOrHardcodedNegationHyp] },
  { label := "duplicatedPrivateHelperLemma",
    modules := [("PQDup.A", duplicateA), ("PQDup.B", duplicateB)],
    expected := [.duplicatedPrivateHelperLemma] },
  { label := "rawScalarIfChain", modules := [("PQChain.Main", scalarChainSource)],
    expected := [.rawScalarIfChain] },
  { label := "anonymousNestedConjProp", modules := [("PQConj.Main", conjSource)],
    expected := [.anonymousNestedConjProp] },
  { label := "manualBitBlast", modules := [("PQBits.Main", bitBlastSource)],
    expected := [.manualBitBlastOrMissingSimpApi] },
  { label := "missingSimpApi", modules := [("PQNoSimp.Main", noSimpSource)],
    expected := [.manualBitBlastOrMissingSimpApi] }
]

private def modulePath (root : System.FilePath) (modName : String) (ext : String) : System.FilePath :=
  root / (String.intercalate "/" (modName.splitOn ".") ++ "." ++ ext)

private def compileModule (root : System.FilePath) (leanPath : String) (modName src : String) : IO Unit := do
  let srcPath := modulePath root modName "lean"
  IO.FS.createDirAll (srcPath.parent.getD root)
  IO.FS.writeFile srcPath src
  let out ← IO.Process.output {
    cmd := "lean"
    args := #[(modulePath root modName "lean").toString, "-o", (modulePath root modName "olean").toString]
    cwd := some root
    env := #[("LEAN_PATH", some leanPath)]
  }
  if out.exitCode != 0 then
    throw (IO.userError s!"fixture {modName} failed to compile (exit {out.exitCode}):\n{out.stdout}{out.stderr}")

/-- `loadExts := true` imports need initializer execution (`unsafe`); each import resets the flag, so it is re-armed before every `importModules`. -/
private unsafe def enableInitializersUnsafe : IO Unit := enableInitializersExecution

@[implemented_by enableInitializersUnsafe]
private opaque enableInitializers : IO Unit

private def importFixture (modNames : List String) : IO Environment := do
  enableInitializers
  importModules (modNames.toArray.map fun m => { module := m.toName }) {} (loadExts := true)

private def namesOf (modNames : List String) : List NonEmptyText :=
  modNames.filterMap fun m => match NonEmptyText.parse m with | .ok t => some t | .error _ => none

private def uniqueTags (vs : List ProofQualityViolation) : List ProofQualityTag :=
  ProofQualityTag.all.filter fun t => vs.any (·.tag == t)

private def runFixture (root : System.FilePath) (leanPath : String) (fx : Fixture) : IO Bool := do
  for (m, src) in fx.modules do
    compileModule root leanPath m src
  let mods := fx.modules.map (·.1)
  let env ← importFixture mods
  let vs := checkProofQuality env (namesOf mods)
  let got := uniqueTags vs
  let ok := got == fx.expected
  if ok then IO.println s!"PASS: {fx.label}"
  else IO.eprintln s!"FAIL: {fx.label}: expected {repr fx.expected}, got {repr got}\n{"\n".intercalate (vs.map (·.render))}"
  return ok

/-- The only structural finding allowed in `AspergillusV2` itself: the known private
    `prefix_append_ne_empty` / `append_left_ne_empty` duplicate (`docs/writing-proofs.md` §3.4),
    owned by `TypeDoctrine`/`Values` and resolved there, not by this detector. -/
private def isKnownSelfFinding (v : ProofQualityViolation) : Bool :=
  v.tag == .duplicatedPrivateHelperLemma &&
  (v.target.raw.endsWith "prefix_append_ne_empty" || v.target.raw.endsWith "append_left_ne_empty")

private def runSelfCheck : IO Bool := do
  let env ← importFixture ["AspergillusV2"]
  let mods := env.header.moduleNames.toList.filter fun m =>
    m == `AspergillusV2 || (`AspergillusV2).isPrefixOf m
  let vs := checkProofQuality env (namesOf (mods.map toString))
  let unexpected := vs.filter fun v => !isKnownSelfFinding v
  let sawProofQuality := mods.contains `AspergillusV2.ProofQuality
  if unexpected.isEmpty && sawProofQuality then
    IO.println s!"PASS: AspergillusV2 self-check ({mods.length} modules, {vs.length} known finding(s))"
    return true
  else
    IO.eprintln s!"FAIL: AspergillusV2 self-check (ProofQuality inspected: {sawProofQuality})\n{"\n".intercalate (unexpected.map (·.render))}"
    return false

def main : IO UInt32 := do
  let stamp ← IO.monoNanosNow
  let root : System.FilePath := s!"/tmp/aspergillus-pq-test-{stamp}"
  IO.FS.createDirAll root
  let inherited ← IO.getEnv "LEAN_PATH"
  let leanPath := match inherited with
    | some p => s!"{root}:{p}"
    | none => root.toString
  try
    initSearchPath (← findSysroot) [root]
    let mut allOk := true
    for fx in fixtures do
      let ok ← runFixture root leanPath fx
      allOk := allOk && ok
    let selfOk ← runSelfCheck
    allOk := allOk && selfOk
    if allOk then
      IO.println "ALL PROOF-QUALITY TESTS PASSED"
      return 0
    else
      return 1
  finally
    IO.FS.removeDirAll root
