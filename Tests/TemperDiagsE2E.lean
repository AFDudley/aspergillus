import Tests.E2eSupport

/-! Per-domain E2E tests for Temper structured diagnostics across all passes. -/

namespace Tests.TemperDiagsE2E

open Tests.E2eSupport Lean

private def diagFixture : String :=
  "namespace FixtureDomain.TemperDiags\n\n" ++
  "inductive Mode | m0 | m1 | m2\n" ++
  "inductive Flag | f0 | f1\n\n" ++
  "/-- Non-matching refined wrapper: applied carrier type `List Mode` (not a bare const). -/\n" ++
  "structure NonEmptyModes where\n" ++
  "  private mk ::\n" ++
  "  raw : List Mode\n" ++
  "  valid : raw ≠ []\n\n" ++
  "def Mode.step : Mode → Mode\n" ++
  "  | .m0 => .m1\n" ++
  "  | .m1 => .m2\n" ++
  "  | .m2 => .m0\n\n" ++
  "def Mode.back : Mode → Mode\n" ++
  "  | .m0 => .m2\n" ++
  "  | .m1 => .m0\n" ++
  "  | .m2 => .m1\n\n" ++
  "theorem modeStepCancel (x y : Mode) (h : x.step = y.step) :\n" ++
  "    x.step.back = y.step.back ∧ x = y := by\n" ++
  "  cases x <;> cases y <;> first\n" ++
  "    | exact ⟨rfl, rfl⟩\n" ++
  "    | (exfalso; cases h)\n\n" ++
  "theorem modeBackCancel (x y : Mode) (h : x.back = y.back) :\n" ++
  "    y.step.back = x.step.back ∧ y = x := by\n" ++
  "  cases x <;> cases y <;> first\n" ++
  "    | exact ⟨rfl, rfl⟩\n" ++
  "    | (exfalso; cases h)\n\n" ++
  "def g (a b : Nat) : Nat := a + b + 1\n" ++
  "def p : Nat := 1\n" ++
  "def q : Nat := 2\n\n" ++
  "def alpha (x y : Nat) : Nat :=\n" ++
  "  g (g (g (g (g x p) y) x) y) x\n\n" ++
  "def beta (x y : Nat) : Nat :=\n" ++
  "  g (g (g (g (g x q) y) x) y) x\n\n" ++
  "end FixtureDomain.TemperDiags\n"

private def parseTemperResult (raw : String) : Except String (Bool × String × List String) := do
  let j ← Json.parse raw.trimAscii.toString
  let ok ← j.getObjValAs? Bool "ok"
  let cert ← j.getObjValAs? String "certVerdict"
  let diags ← j.getObjValAs? (Array String) "diagnostics"
  pure (ok, cert, diags.toList)

private def isSopNonMatchDiag (d : String) : Bool :=
  let dl := d.toLower
  hasSub dl "generic-sop" &&
    (hasSub d "NonEmptyModes" || hasSub dl "nonmatch" ||
      hasSub dl "non-match" || hasSub dl "shape")

private def isCstTacticSkipDiag (d : String) : Bool :=
  let dl := d.toLower
  hasSub dl "cst-contract" &&
    (hasSub dl "diff" || hasSub dl "goal" ||
      hasSub dl "heterogeneous" || hasSub dl "skip")

private def isHoistNoStemDiag (d : String) : Bool :=
  let dl := d.toLower
  hasSub dl "hoist" && hasSub dl "stem"

private def runTemperDiagsE2E (ctx : E2eCtx) : IO (Except String Unit) := do
  let dir := ctx.scratch / s!"temper-diags-{← IO.monoNanosNow}"
  let relPath := "FixtureDomain/TemperDiags.lean"
  try
    freshCopy ctx.template dir
    writeRelFile dir.toString relPath diagFixture
    prependRelFile dir.toString "FixtureDomain.lean" "import FixtureDomain.TemperDiags\n"
    mustSucceed "temper-diags build0" (← runIn ctx.ops dir "lake" #["build"] ctx.lakeEnv)
    if let .error e := (← runCheck ctx dir).bind expectClean then
      return .error s!"baseline doctrine check failed: {e}"
    let res ← ctx.ops.runCmd ctx.bin #["--json", "temper", dir.toString] "." ctx.lakeEnv
    if res.exitCode != 0 then
      return .error s!"temper exited {res.exitCode}\nstdout:\n{res.stdout}\nstderr:\n{res.stderr}"
    if !res.stderr.trimAscii.toString.isEmpty then
      return .error s!"raw stderr leak during --json temper:\n{res.stderr}"
    let (ok, cert, diags) ← IO.ofExcept (parseTemperResult res.stdout)
    if !ok || (cert != "unchangedExact" && cert != "entailedByBridge") then
      return .error s!"unexpected temper verdict ok={ok} cert={cert}\n{res.stdout}"
    let missing :=
      (if diags.any isSopNonMatchDiag then [] else ["GenericSop non-matching wrapper"]) ++
      (if diags.any isCstTacticSkipDiag then [] else ["CstContract different-goal tactic"]) ++
      (if diags.any isHoistNoStemDiag then [] else ["Hoist no-stem near-miss pair"])
    if !missing.isEmpty then
      return .error
        (s!"missing expected skip diagnostics: {String.intercalate ", " missing}\n" ++
         s!"observed diagnostics: {repr diags}")
    return .ok ()
  catch e =>
    return .error s!"{e}"
  finally
    let _ ← (IO.FS.removeDirAll dir).toBaseIO

def jobs (ctx : E2eCtx) : List (String × IO (Except String Unit)) :=
  [("temper-diags / GenericSop, CstContract, and Hoist skip diagnostics surface in JSON",
    runTemperDiagsE2E ctx)]

end Tests.TemperDiagsE2E
