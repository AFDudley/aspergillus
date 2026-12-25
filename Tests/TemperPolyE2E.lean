import Tests.E2eSupport
import AspergillusV2Shell.TemperBundleShrinkOps

/-! Per-domain E2E tests for PolyHoist full-scope binder tracking and closure-lifting. -/

namespace Tests.TemperPolyE2E

open Tests.E2eSupport
open Lean AspergillusV2.Types.Values AspergillusV2.KernelEnv AspergillusV2Shell.TemperOps
open AspergillusV2.Temper.BundleShrinkSupport AspergillusV2.TypeDoctrine

private def byTrapSrc : String :=
"def byTrapAlpha (m0 : Node) : Nat :=
  match m0 with
  | .leaf x => by exact x.scoreA * 3 + baseBonus + 11
  | .pair l r => by exact l.scoreA * 2 + r.scoreA * 5 + 13

def byTrapBeta (m0 : Node) : Nat :=
  match m0 with
  | .leaf y => by exact y.scoreB * 3 + y.scoreB + 11
  | .pair p q => by exact p.scoreB * 2 + q.scoreB * 5 + 13
"

private def polyBindersFixture (m : Name) : String :=
s!"namespace {m}

inductive Tag | t0 | t1 | t2

inductive Node
  | leaf (x : Tag)
  | pair (l r : Tag)

def Tag.scoreA : Tag → Nat
  | .t0 => 3
  | .t1 => 5
  | .t2 => 7

def Tag.scoreB (t : Tag) : Nat := t.scoreA * 2 + 1

def baseBonus : Nat := 17

def evalNodeAlpha (n : Node) : Nat :=
  let scale : Tag → Nat := fun u => u.scoreA * 3 + 7
  match n with
  | .leaf x =>
    let base := scale x * 2 + 11
    let bonus := base + baseBonus
    bonus * 3 + base + scale x + 5
  | .pair l r =>
    let left := scale l * 2 + 13
    let right := scale r * 2 + 19
    (left + right) * 3 + left + right + 23

def evalNodeBeta (n : Node) : Nat :=
  let scale : Tag → Nat := fun v => v.scoreB * 3 + 7
  match n with
  | .leaf y =>
    let base := scale y * 2 + 11
    let bonus := base + y.scoreB
    bonus * 3 + base + scale y + 5
  | .pair p q =>
    let left := scale p * 2 + 13
    let right := scale q * 2 + 19
    (left + right) * 3 + left + right + 23

{byTrapSrc}
theorem evalNodeAlpha_leaf_t0 : evalNodeAlpha (.leaf .t0) = 244 := rfl
theorem evalNodeAlpha_pair_t1_t2 : evalNodeAlpha (.pair .t1 .t2) = 551 := rfl
theorem evalNodeBeta_leaf_t0 : evalNodeBeta (.leaf .t0) = 322 := rfl
theorem evalNodeBeta_pair_t1_t2 : evalNodeBeta (.pair .t1 .t2) = 887 := rfl

end {m}
"

private def countTagToNatParams : Expr → Nat
  | .forallE _ (.forallE _ (.const d _) (.const r _) _) body _ =>
    (if lastNameComponent d == "Tag" && r == ``Nat then 1 else 0) + countTagToNatParams body
  | .forallE _ _ body _ => countTagToNatParams body
  | _ => 0

private def badAxiomsInModule (env : Environment) (roots : List Name) : List Name :=
  let cm := envConstMap env
  (collectReachable cm (fun _ => usedConstants) roots).toList.filter fun u =>
    match cm[u]? with
    | some (.axiomInfo _) => !isStandardAxiom u
    | _ => false

def jobs (ctx : E2eCtx) : List (String × IO (Except String Unit)) :=
  [("polyhoist-binders / alpha-renamed match & fun binders hoist with captured params", do
    let dir := ctx.scratch / s!"polyhoist-binders-{← IO.monoNanosNow}"
    let f := "FixtureDomain/PolyBinders.lean"
    let m := `FixtureDomain.PolyBinders
    let runTemper := ctx.ops.runCmd ctx.bin #["--json", "temper", dir.toString] "." ctx.lakeEnv
    let build := runIn ctx.ops dir "lake" #["build"] ctx.lakeEnv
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
        let badAx := badAxiomsInModule env md.constNames.toList
        if !badAx.isEmpty then
          throw (.userError s!"non-standard axioms in {m}: {badAx}")
        let mp : Std.HashMap Name ConstantInfo := .ofList (md.constNames.zip md.constants).toList
        let ok n _ := !(isAuxRecursor env n || isNoConfusion env n || env.isProjectionFn n)
        pure (countCommandsCstNodes cs, countProofDagNodes (mp.filter ok), mp)
    try
      freshCopy ctx.template dir
      writeRelFile dir.toString f (polyBindersFixture m)
      prependRelFile dir.toString "FixtureDomain.lean" "import FixtureDomain.PolyBinders\n"
      mustSucceed "polyhoist-binders build0" (← build)
      let (bCst, bDag, _) ← measure
      let r1 ← runTemper
      let okJson := match Json.parse r1.stdout.trimAscii.toString with
        | .ok j =>
          match j.getObjValAs? Bool "ok", j.getObjValAs? String "certVerdict" with
          | .ok true, .ok "unchangedExact" => true
          | _, _ => false
        | .error _ => false
      if r1.exitCode != 0 || !okJson then
        return .error s!"temper run1 failed:\n{r1.stdout}\n{r1.stderr}"
      let after ← IO.FS.readFile (dir / f)
      let hasCaptureArg := hasSub after "=> y.scoreB" || hasSub after "=> x.scoreB"
      if !hasSub after "private def evalNode " || (after.splitOn "match n with").length != 2 ||
          !hasSub after "evalNode (" || !hasSub after "=> baseBonus" || !hasCaptureArg ||
          !hasSub after byTrapSrc.trimAscii.toString || hasSub after "private def byTrap" then
        return .error s!"expected hoisted evalNode & untouched by-trap:\n{after}"
      mustSucceed "polyhoist-binders build1" (← build)
      if let .error e := (← runCheck ctx dir).bind expectClean then
        return .error e
      let (aCst, aDag, pm) ← measure
      if aCst ≥ bCst || aDag ≥ bDag then
        return .error s!"expected strict CST+DAG shrink ({bCst}->{aCst}, {bDag}->{aDag})"
      match pm.toList.find? fun (nm, _) => lastNameComponent (userName nm) == "evalNode" with
      | some (_, ci) =>
        if countTagToNatParams ci.type < 2 then
          return .error "hoisted evalNode missing captured Tag → Nat parameters"
      | none => return .error "missing hoisted evalNode constant in kernel env"
      let thms := ["evalNodeAlpha_leaf_t0", "evalNodeAlpha_pair_t1_t2",
        "evalNodeBeta_leaf_t0", "evalNodeBeta_pair_t1_t2"]
      if !thms.all fun t => (pm[m ++ .mkStr1 t]?).any fun | .thmInfo _ => true | _ => false then
        return .error "semantic preservation theorems missing after temper"
      let callsHelper (d : String) : Bool :=
        (collectReachable pm (fun _ => usedConstants) [m ++ .mkStr1 d]).toList.any fun u =>
          lastNameComponent (userName u) == "evalNode"
      if !callsHelper "evalNodeAlpha" || !callsHelper "evalNodeBeta" then
        return .error "evalNodeAlpha/evalNodeBeta do not both delegate to hoisted evalNode"
      mustSucceed "polyhoist-binders run2" (← runTemper)
      if (← IO.FS.readFile (dir / f)) != after then
        return .error "Run 2 was not byte-identical"
      let axTrap := s!"\naxiom {m}.badPolyAx : {m}.evalNodeAlpha (.leaf .t2) ≠ 0\n" ++
        s!"theorem {m}.badPolyThm : {m}.evalNodeAlpha (.leaf .t2) ≠ 0 := {m}.badPolyAx\n"
      writeRelFile dir.toString f (after ++ axTrap)
      mustSucceed "polyhoist-binders build-ax" (← build)
      let vAx ← IO.ofExcept (← runCheck ctx dir)
      if vAx.exitCode == 0 || vAx.ok || vAx.tags != ["nonStandardAxiom"] then
        return .error s!"admitted axiom not refused: tags={vAx.tags}\n{vAx.raw}"
      return .ok ()
    catch e => return .error s!"{e}"
    finally let _ ← (IO.FS.removeDirAll dir).toBaseIO)]

end Tests.TemperPolyE2E
