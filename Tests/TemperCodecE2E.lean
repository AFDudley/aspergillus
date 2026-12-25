import Tests.E2eSupport
import AspergillusV2Shell.TemperBundleShrinkOps

/-! Per-domain E2E tests for `AspergillusV2.Temper.GenericSop` CodecSop passes. -/

namespace Tests.TemperCodecE2E

open Tests.E2eSupport
open Lean AspergillusV2.Types.Values AspergillusV2.KernelEnv AspergillusV2Shell.TemperOps
open AspergillusV2.Temper.BundleShrinkSupport

def jobs (ctx : E2eCtx) : List (String × IO (Except String Unit)) :=
  [("sop-codec-plan / nullary enum EnumCodec factoring, trap, shrink & idempotence", do
    let dir := ctx.scratch / s!"sop-codec-{← IO.monoNanosNow}"
    let f := "FixtureDomain/CodecSop.lean"
    let m := `FixtureDomain.CodecSop
    let enums := String.join <| [("KindA", "a"), ("KindB", "b"), ("KindC", "c")].map fun (e, p) =>
      let j (g : Nat → String) := "\n".intercalate ((List.range 5).map g)
      let t i := s!"fixture_codec_sop_domain_{p}_canonical_tag_variant_0{i}"
      s!"inductive {e} | {p}0 | {p}1 | {p}2 | {p}3 | {p}4 deriving BEq, DecidableEq\n" ++
      s!"def {e}.toCode : {e} → String\n{j fun i => s!"| .{p}{i} => \"{t i}\""}\n" ++
      s!"def {e}.ofCode : String -> Option {e}\n{j fun i => s!"| \"{t i}\" => some .{p}{i}"}\n" ++
      s!"| _ => none\ntheorem {e}.ofCode_toCode (x : {e}) : " ++
      s!"{e}.ofCode ({e}.toCode x) = some x := by\n  cases x <;> rfl\n"
    let trap := "inductive Dup | t0 | t1 | t2 deriving BEq, DecidableEq\n" ++
      "def Dup.toCode : Dup -> String | .t0 => \"a\" | .t1 => \"a\" | .t2 => \"b\"\n" ++
      "def Dup.ofCode : String -> Option Dup | \"a\" => some .t1 | \"b\" => some .t2 | _ => none\n"
    let runTemper := ctx.ops.runCmd ctx.bin #["--json", "temper", dir.toString] "." ctx.lakeEnv
    let measure := do
      let .ok sb := SourceBytes.parse (← IO.FS.readBinFile (dir / f)) | throw (.userError "src")
      ctx.searchPathMutex.atomically do
        let sp := [dir / ".lake/build/lib/lean", (← findSysroot) / "lib/lean"]
        let .ok env ← preloadEnvWithParsers sp #[{ module := m }] | throw (.userError "env")
        let .ok (_, cs) ← parseCommandsWithSpans env f sb | throw (.userError "cst")
        let some md := env.getModuleIdx? m >>= (env.header.moduleData[·]?) | throw (.userError "m")
        let mp : Std.HashMap Name ConstantInfo := .ofList (md.constNames.zip md.constants).toList
        let ok n _ := !(isAuxRecursor env n || isNoConfusion env n || env.isProjectionFn n)
        pure (countCommandsCstNodes cs, countProofDagNodes (mp.filter ok), sb.size, mp)
    try
      freshCopy ctx.template dir
      let dupUse := "def Dup.sampleTag : String := Dup.toCode .t0\n"
      writeRelFile dir.toString f s!"namespace {m}\n{trap}{dupUse}{enums}end {m}\n"
      prependRelFile dir.toString "FixtureDomain.lean" "import FixtureDomain.CodecSop\n"
      mustSucceed "codec build0" (← runIn ctx.ops dir "lake" #["build"] ctx.lakeEnv)
      let (bCst, bDag, bBytes, _) ← measure
      let r1 ← runTemper
      if r1.exitCode != 0 || !hasSub r1.stdout "\"ok\":true" ||
          !hasSub r1.stdout "\"certVerdict\":\"unchangedExact\"" then return .error r1.stdout
      let after ← IO.FS.readFile (dir / f)
      if !hasSub after "EnumCodec" || !hasSub after trap ||
          hasSub (after.replace trap "") "| _ =>" then return .error s!"bad rewrite:\n{after}"
      mustSucceed "codec build1" (← runIn ctx.ops dir "lake" #["build"] ctx.lakeEnv)
      if let .error e := (← runCheck ctx dir).bind expectClean then return .error e
      let (aCst, aDag, aBytes, pm) ← measure
      if aCst ≥ bCst || aDag ≥ bDag || aBytes ≥ bBytes then return .error "no shrink"
      let uses t d := (collectReachable pm (fun _ => usedConstants) [m ++ .mkStr2 t d]).toList.any
        fun u => hasSub (userName u).toString "EnumCodec"
      if !["KindA", "KindB", "KindC"].all (fun t => ["toCode", "ofCode", "ofCode_toCode"].all
            (uses t)) || ["toCode", "ofCode"].any (uses "Dup") then return .error "reach"
      mustSucceed "codec run2" (← runTemper)
      return if (← IO.FS.readFile (dir / f)) == after then .ok () else .error "Run 2 differed"
    catch e => return .error s!"{e}"
    finally let _ ← (IO.FS.removeDirAll dir).toBaseIO)]

end Tests.TemperCodecE2E
