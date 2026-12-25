import Tests.E2eSupport
import AspergillusV2Shell.TemperBundleShrinkOps
/-! Per-domain E2E tests for `AspergillusV2.Temper.GenericSop` BEq/LawfulBEq passes. -/
namespace Tests.TemperSopE2E
open Tests.E2eSupport Lean AspergillusV2.Types.Values AspergillusV2.KernelEnv
open AspergillusV2Shell.TemperOps AspergillusV2.Temper.BundleShrinkSupport
private def mkFixture (m : Name) : String :=
  let body := String.join <| [("KindA", "a", "Atom"), ("KindB", "b", "Flag")].map fun (ty, p, t1) =>
    let cs := "\n".intercalate <| (List.range 4).map fun i => s!"  | {p}{i} (x0 : Atom) (x1 : {t1})"
    let arms := "\n".intercalate <| (List.range 4).flatMap fun i => (List.range 4).map fun j =>
      if i != j then s!"  | .{p}{i} _ _, .{p}{j} _ _ =>\n" ++
        "    have hF : false = true := h\n    exact False.elim (Bool.false_ne_true hF)"
      else s!"  | .{p}{i} x0 x1, .{p}{j} y0 y1 =>\n    have hp := Bool.and_eq_true_iff.mp h\n" ++
        "    have h0 := LawfulBEq.eq_of_beq hp.1\n    have h1 := LawfulBEq.eq_of_beq hp.2\n" ++
        s!"    exact congr (congrArg {ty}.{p}{i} h0) h1"
    s!"inductive {ty}\n{cs}\n  deriving BEq\ntheorem {ty}.eq_of_beq \{a b : {ty}} " ++
    s!"(h : (a == b) = true) : a = b := by\n  match a, b with\n{arms}\n"
  s!"namespace {m}\ninductive Atom | k0 | k1 deriving DecidableEq\n" ++
    s!"inductive Flag | f0 | f1 deriving DecidableEq\n{body}end {m}\n"
def jobs (ctx : E2eCtx) : List (String × IO (Except String Unit)) :=
  [("beq-deriving-lawful / deriving BEq + eq_of_beq SopEquiv/sEq factoring & fixpoint", do
    let dir := ctx.scratch / s!"beq-deriving-{← IO.monoNanosNow}"
    let f := "FixtureDomain/BeqDeriving.lean"
    let m := `FixtureDomain.BeqDeriving
    let runT := ctx.ops.runCmd ctx.bin #["--json", "temper", dir.toString] "." ctx.lakeEnv
    let measure := do
      let .ok sb := SourceBytes.parse (← IO.FS.readBinFile (dir / f)) | throw (.userError "s")
      ctx.searchPathMutex.atomically do
        let sp := [dir / ".lake/build/lib/lean", (← findSysroot) / "lib/lean"]
        let .ok env ← preloadEnvWithParsers sp #[{ module := m }] | throw (.userError "e")
        let .ok (_, cs) ← parseCommandsWithSpans env f sb | throw (.userError "c")
        let some md := env.getModuleIdx? m >>= (env.header.moduleData[·]?) | throw (.userError "m")
        pure (countCommandsCstNodes cs, sb.size, (md.constNames.zip md.constants).toList)
    try
      freshCopy ctx.template dir
      writeRelFile dir.toString f (mkFixture m)
      prependRelFile dir.toString "FixtureDomain.lean" "import FixtureDomain.BeqDeriving\n"
      mustSucceed "build0" (← runIn ctx.ops dir "lake" #["build"] ctx.lakeEnv)
      let (bCst, bBytes, _) ← measure
      let r1 ← runT
      if r1.exitCode != 0 || !hasSub r1.stdout "\"ok\":true" ||
          !hasSub r1.stdout "\"certVerdict\":\"unchangedExact\"" then return .error r1.stdout
      let after ← IO.FS.readFile (dir / f)
      if !hasSub after "SopEquiv" || !hasSub after "sEq" then return .error s!"no SOP:\n{after}"
      mustSucceed "build1" (← runIn ctx.ops dir "lake" #["build"] ctx.lakeEnv)
      if let .error e := (← runCheck ctx dir).bind expectClean then return .error e
      let (aCst, aBytes, ps) ← measure
      if aCst ≥ bCst || aBytes ≥ bBytes then return .error s!"no shrink {bCst}->{aCst}"
      let okR t := ["SopEquiv", "sEq"].all (collectReachable (.ofList ps) (fun _ => usedConstants)
        [m ++ .mkStr2 t "eq_of_beq"] |>.toList.map (lastNameComponent ∘ userName)).contains
      if !okR "KindA" || !okR "KindB" then return .error "eq_of_beq missing SopEquiv/sEq"
      mustSucceed "run2" (← runT)
      return if (← IO.FS.readFile (dir / f)) == after then .ok () else .error "Run 2 differed"
    catch e => return .error s!"{e}"
    finally let _ ← (IO.FS.removeDirAll dir).toBaseIO)]
end Tests.TemperSopE2E
