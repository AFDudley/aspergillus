import Tests.E2eSupport
import AspergillusV2Shell.TemperBundleShrinkOps

/-! Per-domain E2E tests for PolyHoist full-scope binder tracking and closure-lifting. -/

namespace Tests.TemperPolyE2E

open Tests.E2eSupport
open Lean AspergillusV2.Types.Values AspergillusV2.KernelEnv AspergillusV2Shell.TemperOps
open AspergillusV2.Temper.BundleShrinkSupport

private def polyBindersFixture (m : Name) : String :=
  s!"namespace {m}\n\n" ++
  "inductive Tag | t0 | t1 | t2\n\n" ++
  "inductive Node\n  | leaf (x : Tag)\n  | pair (l r : Tag)\n\n" ++
  "def Tag.scoreA : Tag → Nat\n  | .t0 => 3\n  | .t1 => 5\n  | .t2 => 7\n\n" ++
  "def Tag.scoreB (t : Tag) : Nat := t.scoreA * 2 + 1\n\n" ++
  "def baseBonus : Nat := 17\n\n" ++
  "def evalNodeAlpha (n : Node) : Nat :=\n" ++
  "  let scale : Tag → Nat := fun u => u.scoreA * 3 + 7\n" ++
  "  match n with\n" ++
  "  | .leaf x =>\n" ++
  "    let base := scale x * 2 + 11\n" ++
  "    let bonus := base + baseBonus\n" ++
  "    bonus * 3 + base + scale x + 5\n" ++
  "  | .pair l r =>\n" ++
  "    let left := scale l * 2 + 13\n" ++
  "    let right := scale r * 2 + 19\n" ++
  "    (left + right) * 3 + left + right + 23\n\n" ++
  "def evalNodeBeta (n : Node) : Nat :=\n" ++
  "  let scale : Tag → Nat := fun v => v.scoreB * 3 + 7\n" ++
  "  match n with\n" ++
  "  | .leaf y =>\n" ++
  "    let base := scale y * 2 + 11\n" ++
  "    let bonus := base + y.scoreB\n" ++
  "    bonus * 3 + base + scale y + 5\n" ++
  "  | .pair p q =>\n" ++
  "    let left := scale p * 2 + 13\n" ++
  "    let right := scale q * 2 + 19\n" ++
  "    (left + right) * 3 + left + right + 23\n\n" ++
  s!"end {m}\n"

def jobs (ctx : E2eCtx) : List (String × IO (Except String Unit)) :=
  [("polyhoist-binders / alpha-renamed match & fun binders hoist with captured params", do
    let dir := ctx.scratch / s!"polyhoist-binders-{← IO.monoNanosNow}"
    let f := "FixtureDomain/PolyBinders.lean"
    let m := `FixtureDomain.PolyBinders
    let runTemper := ctx.ops.runCmd ctx.bin #["--json", "temper", dir.toString] "." ctx.lakeEnv
    let measure := do
      let .ok sb := SourceBytes.parse (← IO.FS.readBinFile (dir / f))
        | throw (.userError "read source")
      ctx.searchPathMutex.atomically do
        let sp := [dir / ".lake/build/lib/lean", (← findSysroot) / "lib/lean"]
        let .ok env ← preloadEnvWithParsers sp #[{ module := m }]
          | throw (.userError "preload env")
        let .ok (_, cs) ← parseCommandsWithSpans env f sb
          | throw (.userError "parse cmds")
        let some md := env.getModuleIdx? m >>= (env.header.moduleData[·]?)
          | throw (.userError "missing moduleData")
        let mp : Std.HashMap Name ConstantInfo := .ofList (md.constNames.zip md.constants).toList
        let ok n _ := !(isAuxRecursor env n || isNoConfusion env n || env.isProjectionFn n)
        pure (countCommandsCstNodes cs, countProofDagNodes (mp.filter ok), mp)
    try
      freshCopy ctx.template dir
      writeRelFile dir.toString f (polyBindersFixture m)
      prependRelFile dir.toString "FixtureDomain.lean" "import FixtureDomain.PolyBinders\n"
      mustSucceed "polyhoist-binders build0" (← runIn ctx.ops dir "lake" #["build"] ctx.lakeEnv)
      let (bCst, bDag, _) ← measure
      let r1 ← runTemper
      if r1.exitCode != 0 || !hasSub r1.stdout "\"ok\":true" ||
          !hasSub r1.stdout "\"certVerdict\":\"unchangedExact\"" then
        return .error s!"temper run1 failed:\n{r1.stdout}\n{r1.stderr}"
      let after ← IO.FS.readFile (dir / f)
      let hasCaptureTy := hasSub after "Tag → Nat" || hasSub after "Tag -> Nat"
      let hasCaptureArg := hasSub after "=> y.scoreB" || hasSub after "=> x.scoreB"
      if !hasSub after "private def evalNode " || (after.splitOn "match n with").length != 2 ||
          !hasCaptureTy || !hasSub after "evalNode (" || !hasSub after "=> baseBonus" ||
          !hasCaptureArg then
        return .error s!"expected hoisted evalNode with captured binder params:\n{after}"
      mustSucceed "polyhoist-binders build1" (← runIn ctx.ops dir "lake" #["build"] ctx.lakeEnv)
      if let .error e := (← runCheck ctx dir).bind expectClean then
        return .error e
      let (aCst, aDag, pm) ← measure
      if aCst ≥ bCst || aDag ≥ bDag then
        return .error s!"expected strict CST+DAG shrink ({bCst}->{aCst}, {bDag}->{aDag})"
      let callsHelper (d : String) : Bool :=
        (collectReachable pm (fun _ => usedConstants) [m ++ .mkStr1 d]).toList.any fun u =>
          lastNameComponent (userName u) == "evalNode"
      if !callsHelper "evalNodeAlpha" || !callsHelper "evalNodeBeta" then
        return .error "evalNodeAlpha/evalNodeBeta do not both delegate to hoisted evalNode"
      mustSucceed "polyhoist-binders run2" (← runTemper)
      if (← IO.FS.readFile (dir / f)) != after then
        return .error "Run 2 was not byte-identical"
      return .ok ()
    catch e => return .error s!"{e}"
    finally let _ ← (IO.FS.removeDirAll dir).toBaseIO)]

end Tests.TemperPolyE2E
