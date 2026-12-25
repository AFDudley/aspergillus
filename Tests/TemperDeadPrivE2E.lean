import Tests.E2eSupport

/-! Per-domain E2E tests for dead-private discovery unification. -/

namespace Tests.TemperDeadPrivE2E

open Tests.E2eSupport Lean

private def invariantsMd : String :=
  "# Invariants\n\n" ++
  "- **INV-FIX-01** (`machine-clause`, rung: `Proof`): protected private theorem fixture.\n"

private def deadPrivFixture : String :=
  "namespace FixtureDomain.DeadPriv\n\n" ++
  "/-- Closed fixture tag. -/\n" ++
  "inductive Tag where\n" ++
  "  | alpha\n" ++
  "  | beta\n" ++
  "  deriving BEq, DecidableEq\n\n" ++
  "def Tag.flip : Tag → Tag\n" ++
  "  | .alpha => .beta\n" ++
  "  | .beta => .alpha\n\n" ++
  "def Tag.repeatFlip : Nat → Tag → Tag\n" ++
  "  | 0, t => t\n" ++
  "  | n + 1, t => (Tag.repeatFlip n t).flip\n\n" ++
  "/-- Protected private invariant proof.\n" ++
  "    Enforces: INV-FIX-01 -/\n" ++
  "private theorem guardedRepeatFlip (n : Nat) (t : Tag) :\n" ++
  "    Tag.repeatFlip n t.flip = (Tag.repeatFlip n t).flip := by\n" ++
  "  induction n with\n" ++
  "  | zero => rfl\n" ++
  "  | succ k ih => exact congrArg Tag.flip ih\n\n" ++
  "private def deadUnusedHelper (t : Tag) : Tag :=\n" ++
  "  t.flip\n\n" ++
  "end FixtureDomain.DeadPriv\n"

private def parseTemperJson (label raw : String) :
    Except String (Bool × Nat × Nat × String × List (String × String)) :=
  (do
    let j ← Json.parse raw
    let ok ← j.getObjValAs? Bool "ok"
    let cc ← j.getObjValAs? Nat "contractionCandidates"
    let pr ← j.getObjValAs? Nat "protectedRoots"
    let cert ← j.getObjValAs? String "certVerdict"
    let findings ← j.getObjValAs? (Array Json) "findings"
    let mut items : List (String × String) := []
    for f in findings do
      let kind ← f.getObjValAs? String "kind"
      let tgt ← f.getObjValAs? String "target"
      items := (kind, tgt) :: items
    return (ok, cc, pr, cert, items.reverse)).mapError fun e =>
    s!"{label}: invalid temper JSON ({e}):\n{raw}"

private def runTemperDeadPrivE2E (ctx : E2eCtx) : IO (Except String Unit) := do
  let dir := ctx.scratch / s!"temper-deadpriv-{← IO.monoNanosNow}"
  let relPath := "FixtureDomain/DeadPriv.lean"
  let deadTarget := "FixtureDomain.DeadPriv.deadUnusedHelper"
  let guardedTarget := "FixtureDomain.DeadPriv.guardedRepeatFlip"
  let runT (args : Array String) :=
    ctx.ops.runCmd ctx.bin (args.push dir.toString) "." ctx.lakeEnv
  try
    freshCopy ctx.template dir
    writeRelFile dir.toString "docs/invariants.md" invariantsMd
    writeRelFile dir.toString relPath deadPrivFixture
    prependRelFile dir.toString "FixtureDomain.lean" "import FixtureDomain.DeadPriv\n"
    mustSucceed "deadpriv build0" (← runIn ctx.ops dir "lake" #["build"] ctx.lakeEnv)

    let pre ← runT #["--json", "temper", "--check"]
    let preRaw := pre.stdout.trimAscii.toString
    if pre.exitCode == 0 then
      return .error s!"pre-apply temper --check unexpectedly exited 0:\n{preRaw}"
    let (preOk, preCc, prePr, _, preItems) ← IO.ofExcept (parseTemperJson "pre-check" preRaw)
    if preOk || preCc != 1 || prePr < 1 ||
        preItems != [("contractionCandidate", deadTarget)] ||
        preItems.any (fun p => p.2 == guardedTarget) then
      return .error
        (s!"pre-apply temper --check mismatch (ok={preOk}, cc={preCc}, pr={prePr}, " ++
         s!"items={preItems}):\n{preRaw}")

    let app ← runT #["--json", "temper"]
    let appRaw := app.stdout.trimAscii.toString
    if app.exitCode != 0 then
      return .error s!"temper apply failed (exit {app.exitCode}):\n{appRaw}\n{app.stderr}"
    let (appOk, appCc, appPr, appCert, appItems) ← IO.ofExcept (parseTemperJson "apply" appRaw)
    if !appOk || appCc != 0 || appPr < 1 || !appItems.isEmpty ||
        (appCert != "unchangedExact" && appCert != "entailedByBridge") then
      return .error s!"temper apply JSON mismatch:\n{appRaw}"

    let after ← IO.FS.readFile (dir / relPath)
    if hasSub after "deadUnusedHelper" then
      return .error s!"dead private def was not deleted:\n{after}"
    if !hasSub after "private theorem guardedRepeatFlip" ||
        !hasSub after "Enforces: INV-FIX-01" then
      return .error s!"Enforces-protected private theorem was not preserved:\n{after}"

    mustSucceed "deadpriv build1" (← runIn ctx.ops dir "lake" #["build"] ctx.lakeEnv)
    if let .error e := (← runCheck ctx dir).bind expectClean then
      return .error s!"post-apply doctrine check failed: {e}"

    let post ← runT #["--json", "temper", "--check"]
    let postRaw := post.stdout.trimAscii.toString
    if post.exitCode != 0 then
      return .error s!"post-apply temper --check exited {post.exitCode}:\n{postRaw}\n{post.stderr}"
    let (postOk, postCc, postPr, _, postItems) ←
      IO.ofExcept (parseTemperJson "post-check" postRaw)
    if !postOk || postCc != 0 || postPr < 1 || !postItems.isEmpty then
      return .error s!"post-apply temper --check JSON mismatch:\n{postRaw}"
    return .ok ()
  catch e =>
    return .error s!"{e}"
  finally
    let _ ← (IO.FS.removeDirAll dir).toBaseIO

def jobs (ctx : E2eCtx) : List (String × IO (Except String Unit)) :=
  [("temper-deadpriv / Enforces-protected private theorem preserved, dead private def deleted",
    runTemperDeadPrivE2E ctx)]

end Tests.TemperDeadPrivE2E
