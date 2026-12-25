import Tests.E2eSupport

/-! Per-domain E2E tests for unified check/apply `TemperPlan`. -/

namespace Tests.TemperUnifiedE2E

open Tests.E2eSupport Lean
open AspergillusV2Shell.TestHarness (CmdResult)

private def beqSopFixture : String :=
  let body := String.join <|
    [("KindA", "a", "Atom"), ("KindB", "b", "Flag")].map fun (ty, p, t1) =>
      let cs := "\n".intercalate <|
        (List.range 4).map fun i => s!"  | {p}{i} (x0 : Atom) (x1 : {t1})"
      let arms := "\n".intercalate <| (List.range 4).flatMap fun i => (List.range 4).map fun j =>
        if i != j then
          s!"  | .{p}{i} _ _, .{p}{j} _ _ =>\n" ++
          "    have hF : false = true := h\n    exact False.elim (Bool.false_ne_true hF)"
        else
          s!"  | .{p}{i} x0 x1, .{p}{j} y0 y1 =>\n    \
            have hp := Bool.and_eq_true_iff.mp h\n    \
            have h0 := LawfulBEq.eq_of_beq hp.1\n    \
            have h1 := LawfulBEq.eq_of_beq hp.2\n    \
            exact congr (congrArg {ty}.{p}{i} h0) h1"
      s!"inductive {ty}\n{cs}\n  deriving BEq\n\
        theorem {ty}.eq_of_beq \{a b : {ty}} (h : (a == b) = true) : a = b := by\n  \
        match a, b with\n{arms}\n"
  "namespace FixtureDomain.BeqSopOnly\n\
   inductive Atom | k0 | k1 deriving DecidableEq\n\
   inductive Flag | f0 | f1 deriving DecidableEq\n" ++
  body ++ "end FixtureDomain.BeqSopOnly\n"

private def scalarIfFixture : String :=
  "namespace FixtureDomain.ScalarIf\n\n\
   inductive Mode where\n  | A | B | C | D\n  deriving BEq, DecidableEq\n\n\
   def classifyMode (m : Mode) : Nat :=\n  if m == Mode.A then 10\n  \
   else if m == Mode.B then 20\n  else if m == Mode.C then 30\n  else 40\n\n\
   end FixtureDomain.ScalarIf\n"

private def leanRelPaths : List String := [
  "FixtureDomain.lean",
  "FixtureDomain/BeqSopOnly.lean",
  "FixtureDomain/ScalarIf.lean",
  "FixtureInspect.lean",
  "FixtureShell.lean",
  "FixtureShell/ExternalTool.lean",
  "FixtureMain.lean",
  "Tests/Main.lean"
]

private def snapshotLeanFiles (dir : System.FilePath) : IO (List (String × ByteArray)) :=
  leanRelPaths.mapM fun rel => do
    pure (rel, ← IO.FS.readBinFile (dir / System.FilePath.mk rel))

private def checkUnchanged (label : String) (dir : System.FilePath)
    (snaps : List (String × ByteArray)) : IO (Except String Unit) := do
  for (rel, before) in snaps do
    if (← IO.FS.readBinFile (dir / System.FilePath.mk rel)) != before then
      return .error s!"{label}: modified '{rel}'"
  return .ok ()

private def checkModuleRefusal (label : String) (r : CmdResult) : Except String Unit :=
  let raw := r.stdout.trimAscii.toString
  (do
    if r.exitCode == 0 then
      throw "expected non-zero exit"
    let j ← Json.parse raw
    let ok ← j.getObjValAs? Bool "ok"
    let err ← j.getObjValAs? String "error"
    if ok || !hasSub err "NoSuchModule" then
      throw s!"unexpected refusal ok={ok}").mapError fun e => s!"{label}: {e}\n{raw}"

private def checkTemperJson (label : String) (r : CmdResult) (wantExit : UInt32)
    (wantOk : Bool) : Except String Unit :=
  let raw := r.stdout.trimAscii.toString
  (do
    if r.exitCode != wantExit then
      throw s!"exit {r.exitCode} != {wantExit}\n{r.stderr}"
    let j ← Json.parse raw
    let ok ← j.getObjValAs? Bool "ok"
    let fs ← j.getObjValAs? (Array Json) "findings"
    let cert ← j.getObjValAs? String "certVerdict"
    if ok != wantOk || fs.isEmpty != wantOk then
      throw s!"ok={ok} findings={fs.size}"
    if wantOk && cert != "unchangedExact" && cert != "entailedByBridge" then
      throw s!"unexpected certVerdict={cert}").mapError fun e => s!"{label}: {e}\n{raw}"

private def runTemperUnifiedE2E (ctx : E2eCtx) : IO (Except String Unit) := do
  let dir := ctx.scratch / s!"temper-unified-{← IO.monoNanosNow}"
  let beqRel := "FixtureDomain/BeqSopOnly.lean"
  let ifRel := "FixtureDomain/ScalarIf.lean"
  let runT (args : Array String) :=
    ctx.ops.runCmd ctx.bin (args.push dir.toString) "." ctx.lakeEnv
  try
    freshCopy ctx.template dir
    writeRelFile dir.toString beqRel beqSopFixture
    writeRelFile dir.toString ifRel scalarIfFixture
    prependRelFile dir.toString "FixtureDomain.lean"
      "import FixtureDomain.BeqSopOnly\nimport FixtureDomain.ScalarIf\n"
    mustSucceed "unified build0" (← runIn ctx.ops dir "lake" #["build"] ctx.lakeEnv)
    let snaps0 ← snapshotLeanFiles dir

    let badChk ← runT #["--json", "temper", "--check", "--module", "FixtureDomain.NoSuchModule"]
    IO.ofExcept (checkModuleRefusal "bogus --module --check" badChk)
    let badApp ← runT #["--json", "temper", "--module", "FixtureDomain.NoSuchModule"]
    IO.ofExcept (checkModuleRefusal "bogus --module apply" badApp)

    IO.ofExcept (checkTemperJson "pre-check" (← runT #["--json", "temper", "--check"]) 1 false)
    if let .error e ← checkUnchanged "pre-apply --check" dir snaps0 then
      return .error e

    IO.ofExcept (checkTemperJson "apply" (← runT #["--json", "temper"]) 0 true)
    let afterBeq ← IO.FS.readFile (dir / System.FilePath.mk beqRel)
    if !hasSub afterBeq "SopEquiv" || !hasSub afterBeq "sEq" then
      return .error s!"BeqSop target not rewritten:\n{afterBeq}"
    let afterIf ← IO.FS.readFile (dir / System.FilePath.mk ifRel)
    if !hasSub afterIf "match m with" || hasSub afterIf "else if" then
      return .error s!"rawScalarIfChain target not rewritten:\n{afterIf}"

    mustSucceed "unified build1" (← runIn ctx.ops dir "lake" #["build"] ctx.lakeEnv)
    if let .error e := (← runCheck ctx dir).bind expectClean then
      return .error s!"post-apply check failed: {e}"
    let snaps1 ← snapshotLeanFiles dir

    IO.ofExcept (checkTemperJson "post-check" (← runT #["--json", "temper", "--check"]) 0 true)
    checkUnchanged "post-apply --check" dir snaps1
  catch e =>
    return .error s!"{e}"
  finally
    let _ ← (IO.FS.removeDirAll dir).toBaseIO

def jobs (ctx : E2eCtx) : List (String × IO (Except String Unit)) :=
  [("temper-cli-unified / single-path check/apply plan, --module refusal & fixpoint",
    runTemperUnifiedE2E ctx)]

end Tests.TemperUnifiedE2E
