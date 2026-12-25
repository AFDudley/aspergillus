import Tests.E2eSupport
import AspergillusV2Shell.TemperBundleShrinkOps

/-! Per-domain E2E tests for `CstContract` goal anti-unification and tactic split. -/

namespace Tests.TemperCstE2E

open Tests.E2eSupport Lean AspergillusV2.Types.Values AspergillusV2.KernelEnv
open AspergillusV2Shell.TemperOps AspergillusV2.Temper.BundleShrinkSupport

private def pairATac : String :=
  "by\n" ++
  "  induction t with\n" ++
  "  | leaf =>\n" ++
  "    rw [Tree.eval, Tree.size, Nat.one_mul]\n" ++
  "    exact Nat.le_add_right _ _\n" ++
  "  | push c ih =>\n" ++
  "    rw [Tree.eval, Tree.size, Nat.add_mul, Nat.one_mul]\n" ++
  "    exact Nat.add_le_add ih (Nat.le_add_left _ _)\n" ++
  "  | dup c ih =>\n" ++
  "    rw [Tree.eval, Tree.size, Nat.add_mul]\n" ++
  "    exact Nat.add_le_add ih ih\n" ++
  "  | fork l r ihl ihr =>\n" ++
  "    rw [Tree.eval, Tree.size, Nat.add_mul]\n" ++
  "    exact Nat.add_le_add ihl ihr\n"

private def pairBThms : String :=
  "theorem phaseACancel (x y : PhaseA) (h : x.step = y.step) :\n" ++
  "    x.step.back = y.step.back ∧ x = y := by\n" ++
  "  cases x <;> cases y <;> first\n" ++
  "    | exact ⟨rfl, rfl⟩\n" ++
  "    | (exfalso; cases h)\n\n" ++
  "theorem phaseBCancel (x y : PhaseB) (h : x.step = y.step) :\n" ++
  "    x.step.back = y.step.back ∧ x = y := by\n" ++
  "  cases x <;> cases y <;> first\n" ++
  "    | exact ⟨rfl, rfl⟩\n" ++
  "    | (exfalso; cases h)\n"

private def mkFixture (m : Name) : String :=
  s!"namespace {m}\n\n" ++
  "inductive Tree\n  | leaf\n  | push (c : Tree)\n  | dup (c : Tree)\n  | fork (l r : Tree)\n\n" ++
  "def Tree.size : Tree → Nat\n" ++
  "  | .leaf => 1\n  | .push c => c.size + 1\n  | .dup c => c.size + c.size\n" ++
  "  | .fork l r => l.size + r.size\n\n" ++
  "def Tree.eval (base step : Nat) : Tree → Nat\n" ++
  "  | .leaf => base\n  | .push c => c.eval base step + step\n" ++
  "  | .dup c => c.eval base step + c.eval base step\n" ++
  "  | .fork l r => l.eval base step + r.eval base step\n\n" ++
  "theorem evalBoundAlpha (k m : Nat) (t : Tree) :\n" ++
  s!"    t.eval (k + 5) (m + 3) ≤ t.size * (k + 5 + (m + 3)) := {pairATac}\n" ++
  "theorem evalBoundBeta (k m : Nat) (t : Tree) :\n" ++
  s!"    t.eval (k + 9) (m + 7) ≤ t.size * (k + 9 + (m + 7)) := {pairATac}\n" ++
  "inductive PhaseA | a0 | a1 | a2\n" ++
  "inductive PhaseB | b0 | b1 | b2 | b3\n\n" ++
  "def PhaseA.step : PhaseA → PhaseA | .a0 => .a1 | .a1 => .a2 | .a2 => .a0\n" ++
  "def PhaseA.back : PhaseA → PhaseA | .a0 => .a2 | .a1 => .a0 | .a2 => .a1\n" ++
  "def PhaseB.step : PhaseB → PhaseB | .b0 => .b1 | .b1 => .b2 | .b2 => .b3 | .b3 => .b0\n" ++
  "def PhaseB.back : PhaseB → PhaseB | .b0 => .b3 | .b1 => .b0 | .b2 => .b1 | .b3 => .b2\n\n" ++
  s!"{pairBThms}\nend {m}\n"

private def hasDiag (raw needle : String) : Except String Bool := do
  let j ← Json.parse raw.trimAscii.toString
  if (j.getObjValAs? Bool "ok").toOption != some true then
    throw s!"temper not ok:\n{raw}"
  if (j.getObjValAs? String "certVerdict").toOption != some "unchangedExact" then
    throw s!"unexpected certVerdict:\n{raw}"
  let diags ← j.getObjValAs? (Array String) "diagnostics"
  pure (diags.any (fun d => hasSub d needle))

def jobs (ctx : E2eCtx) : List (String × IO (Except String Unit)) :=
  [("temper-cst-tactic-split / goal anti-unification, heterogeneousGoalScript & fixpoint", do
    let dir := ctx.scratch / s!"cst-tactic-split-{← IO.monoNanosNow}"
    let f := "FixtureDomain/TacticSplit.lean"
    let m := `FixtureDomain.TacticSplit
    let runT := ctx.ops.runCmd ctx.bin #["--json", "temper", dir.toString] "." ctx.lakeEnv
    let measure := do
      let .ok sb := SourceBytes.parse (← IO.FS.readBinFile (dir / f)) | throw (.userError "src")
      ctx.searchPathMutex.atomically do
        let sp := [dir / ".lake/build/lib/lean", (← findSysroot) / "lib/lean"]
        let .ok env ← preloadEnvWithParsers sp #[{ module := m }] | throw (.userError "env")
        let .ok (_, cs) ← parseCommandsWithSpans env f sb | throw (.userError "cst")
        let some md := env.getModuleIdx? m >>= (env.header.moduleData[·]?) | throw (.userError "m")
        pure (countCommandsCstNodes cs, sb.size, (md.constNames.zip md.constants).toList)
    try
      freshCopy ctx.template dir
      writeRelFile dir.toString f (mkFixture m)
      prependRelFile dir.toString "FixtureDomain.lean" "import FixtureDomain.TacticSplit\n"
      mustSucceed "build0" (← runIn ctx.ops dir "lake" #["build"] ctx.lakeEnv)
      if let .error e := (← runCheck ctx dir).bind expectClean then
        return .error s!"baseline check failed: {e}"
      let (bCst, bBytes, _) ← measure
      let r1 ← runT
      if r1.exitCode != 0 then return .error s!"temper failed:\n{r1.stdout}\n{r1.stderr}"
      let hasHet ← IO.ofExcept (hasDiag r1.stdout "heterogeneousGoalScript")
      let after ← IO.FS.readFile (dir / f)
      if (after.splitOn "private theorem ").length != 2 ||
          (after.splitOn "induction t with").length != 2 then
        return .error s!"pair (a) not contracted into one private theorem:\n{after}"
      if !hasSub after pairBThms then
        return .error s!"pair (b) was unexpectedly modified:\n{after}"
      if !hasHet then
        return .error s!"missing heterogeneousGoalScript diagnostic:\n{r1.stdout}"
      mustSucceed "build1" (← runIn ctx.ops dir "lake" #["build"] ctx.lakeEnv)
      if let .error e := (← runCheck ctx dir).bind expectClean then return .error e
      let (aCst, aBytes, ps) ← measure
      if aCst ≥ bCst || aBytes ≥ bBytes then
        return .error s!"no strict shrink: cst {bCst}->{aCst}, bytes {bBytes}->{aBytes}"
      let privs (nm : String) := (collectReachable (.ofList ps) (fun _ => usedConstants)
        [m ++ .mkStr1 nm]).toList.filter Lean.isPrivateName
      let pA := privs "evalBoundAlpha"
      let pB := privs "evalBoundBeta"
      if !pA.any pB.contains then
        return .error "evalBoundAlpha/evalBoundBeta do not share extracted private theorem"
      mustSucceed "run2" (← runT)
      return if (← IO.FS.readFile (dir / f)) == after then .ok () else .error "Run 2 differed"
    catch e => return .error s!"{e}"
    finally let _ ← (IO.FS.removeDirAll dir).toBaseIO)]

end Tests.TemperCstE2E
