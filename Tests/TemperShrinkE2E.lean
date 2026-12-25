import Tests.E2eSupport
import AspergillusV2Shell.TemperBundleShrinkOps

/-! Per-domain E2E tests for ShrinkProof grind-with-lemmas and InfoTree redundancy. -/

namespace Tests.TemperShrinkE2E

open Tests.E2eSupport Lean AspergillusV2.Types.Values
open AspergillusV2Shell.TemperOps AspergillusV2.Temper.BundleShrinkSupport

private def shrinkGrindFixture : String :=
r##"namespace FixtureDomain.ShrinkGrind

def weight : Nat → Nat
  | 0 => 1
  | n + 1 => weight n + 2

theorem weight_add (m n : Nat) : weight (m + n) = weight m + 2 * n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [← Nat.add_assoc, weight, ih]
    omega

theorem weight_congr_arith (f g : Nat → Nat) (a b k : Nat)
    (hab : g a = b + k)
    (hfk : f (weight b + 2 * k) = k + 7) :
    f (weight (g a)) + 3 = k + 10 := by
  have h1 : weight (g a) = weight (b + k) := by
    rw [hab]
  have h2 : weight (b + k) = weight b + 2 * k := by
    exact weight_add b k
  have h3 : weight (g a) = weight b + 2 * k := by
    rw [h1, h2]
  have h4 : f (weight (g a)) = f (weight b + 2 * k) := by
    rw [h3]
  have h5 : f (weight (g a)) = k + 7 := by
    rw [h4, hfk]
  rw [h5, Nat.add_assoc]

end FixtureDomain.ShrinkGrind
"##

private def checkTemperOk (label raw : String) (exitCode : UInt32) : Except String Unit := do
  if exitCode != 0 then
    throw s!"{label}: temper exited {exitCode}\n{raw}"
  let j ← Json.parse raw.trimAscii.toString
  if (j.getObjValAs? Bool "ok").toOption != some true ||
     (j.getObjValAs? String "certVerdict").toOption != some "unchangedExact" then
    throw s!"{label}: expected ok=true & unchangedExact\n{raw}"

private def measureCst (ctx : E2eCtx) (dir : System.FilePath) (relFile : String)
    (modName : Name) : IO Nat := do
  let .ok sb := SourceBytes.parse (← IO.FS.readBinFile (dir / relFile))
    | throw (.userError s!"invalid UTF-8 in {relFile}")
  ctx.searchPathMutex.atomically do
    let sp := [dir / ".lake/build/lib/lean", (← findSysroot) / "lib/lean"]
    let .ok env ← preloadEnvWithParsers sp #[{ module := modName }]
      | throw (.userError s!"preloadEnvWithParsers failed for {modName}")
    let .ok (_, cmds) ← parseCommandsWithSpans env relFile sb
      | throw (.userError s!"parseCommandsWithSpans failed for {relFile}")
    pure (countCommandsCstNodes cmds)

private def runShrinkGrindLemmasE2E (ctx : E2eCtx) : IO (Except String Unit) := do
  let dir := ctx.scratch / s!"shrink-grind-lemmas-{← IO.monoNanosNow}"
  let relFile := "FixtureDomain/ShrinkGrind.lean"
  let modName := `FixtureDomain.ShrinkGrind
  let runTemper := ctx.ops.runCmd ctx.bin #["--json", "temper", dir.toString] "." ctx.lakeEnv
  try
    freshCopy ctx.template dir
    writeRelFile dir.toString relFile shrinkGrindFixture
    prependRelFile dir.toString "FixtureDomain.lean" "import FixtureDomain.ShrinkGrind\n"
    mustSucceed "baseline build" (← runIn ctx.ops dir "lake" #["build"] ctx.lakeEnv)
    IO.ofExcept ((← runCheck ctx dir).bind expectClean)
    let beforeCst ← measureCst ctx dir relFile modName
    let r1 ← runTemper
    IO.ofExcept (checkTemperOk "run1" r1.stdout r1.exitCode)
    let after ← IO.FS.readFile (dir / relFile)
    let grindHasLemma := (after.splitOn "grind [").tail.any fun seg =>
      match seg.splitOn "]" with
      | inside :: _ => hasSub inside "weight_add"
      | [] => false
    if !grindHasLemma || hasSub after "have h1" then
      return .error s!"expected proof collapsed with grind [...weight_add...]:\n{after}"
    mustSucceed "post-temper build" (← runIn ctx.ops dir "lake" #["build"] ctx.lakeEnv)
    IO.ofExcept ((← runCheck ctx dir).bind expectClean)
    let afterCst ← measureCst ctx dir relFile modName
    if afterCst ≥ beforeCst then
      return .error s!"expected strict CST shrink, got {beforeCst} -> {afterCst}"
    let r2 ← runTemper
    IO.ofExcept (checkTemperOk "run2" r2.stdout r2.exitCode)
    if (← IO.FS.readFile (dir / relFile)) != after then
      return .error "Run 2 was not byte-identical"
    return .ok ()
  catch e =>
    return .error s!"{e}"
  finally
    let _ ← (IO.FS.removeDirAll dir).toBaseIO

private def shrinkInfoTreeNoopFixture : String :=
r##"namespace FixtureDomain.ShrinkInfoTreeNoop

theorem higher_order_witness (P : (Nat → Nat) → Prop)
    (hId : ∀ f : Nat → Nat, (∀ x, f x = x) → P f) :
    ∃ f : Nat → Nat, P f := by
  try rfl
  have hDead : 1 + 1 = 2 := rfl
  have : 2 + 2 = 4 := rfl
  have hLive : P (fun x => x) := hId (fun x => x) (fun _ => rfl)
  exact ⟨fun x => x, hLive⟩

end FixtureDomain.ShrinkInfoTreeNoop
"##

private def runShrinkInfoTreeNoopE2E (ctx : E2eCtx) : IO (Except String Unit) := do
  let dir := ctx.scratch / s!"shrink-infotree-noop-{← IO.monoNanosNow}"
  let relFile := "FixtureDomain/ShrinkInfoTreeNoop.lean"
  let modName := `FixtureDomain.ShrinkInfoTreeNoop
  let runTemper := ctx.ops.runCmd ctx.bin #["--json", "temper", dir.toString] "." ctx.lakeEnv
  try
    freshCopy ctx.template dir
    writeRelFile dir.toString relFile shrinkInfoTreeNoopFixture
    prependRelFile dir.toString "FixtureDomain.lean" "import FixtureDomain.ShrinkInfoTreeNoop\n"
    mustSucceed "baseline build" (← runIn ctx.ops dir "lake" #["build"] ctx.lakeEnv)
    IO.ofExcept ((← runCheck ctx dir).bind expectClean)
    let beforeCst ← measureCst ctx dir relFile modName
    let r1 ← runTemper
    IO.ofExcept (checkTemperOk "run1" r1.stdout r1.exitCode)
    let after ← IO.FS.readFile (dir / relFile)
    if hasSub after "try rfl" || hasSub after "have hDead" || hasSub after "have :" then
      return .error s!"expected no-op step and dead have bindings removed:\n{after}"
    if !hasSub after "have hLive" then
      return .error s!"expected live have binding preserved:\n{after}"
    mustSucceed "post-temper build" (← runIn ctx.ops dir "lake" #["build"] ctx.lakeEnv)
    IO.ofExcept ((← runCheck ctx dir).bind expectClean)
    let afterCst ← measureCst ctx dir relFile modName
    if afterCst ≥ beforeCst then
      return .error s!"expected strict CST shrink, got {beforeCst} -> {afterCst}"
    let r2 ← runTemper
    IO.ofExcept (checkTemperOk "run2" r2.stdout r2.exitCode)
    if (← IO.FS.readFile (dir / relFile)) != after then
      return .error "Run 2 was not byte-identical"
    return .ok ()
  catch e =>
    return .error s!"{e}"
  finally
    let _ ← (IO.FS.removeDirAll dir).toBaseIO

def jobs (ctx : E2eCtx) : List (String × IO (Except String Unit)) :=
  [("shrink-grind-lemmas / grind with subproofUsedLemmas collapses domain proof & idempotence",
    runShrinkGrindLemmasE2E ctx),
   ("shrink-infotree-noop / InfoTree removes no-op & dead have, preserves live have",
    runShrinkInfoTreeNoopE2E ctx)]

end Tests.TemperShrinkE2E
