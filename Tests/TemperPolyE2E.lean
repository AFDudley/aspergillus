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

private def byClosureTrapSrc : String :=
"def byClosureTrapAlpha (m0 : Entry) : Nat :=
  match m0 with
  | .single it => by exact mixA it.fieldA it.fieldB + it.fieldA.weight + 11
  | .paired lhs rhs => by exact mixA lhs.fieldA rhs.fieldB + lhs.fieldA.weight + 13

def byClosureTrapBeta (m0 : Entry) : Nat :=
  match m0 with
  | .single rec => by exact mixB rec.fieldB rec.fieldA 2 + rec.fieldB.weight + 11
  | .paired p q => by exact mixB p.fieldB q.fieldA 2 + p.fieldB.weight + 13
"

private def polyClosureFixture (m : Name) : String :=
s!"namespace {m}

inductive Tag | t0 | t1 | t2

def Tag.weight : Tag → Nat
  | .t0 => 3
  | .t1 => 5
  | .t2 => 7

structure Item where
  fieldA : Tag
  fieldB : Tag

inductive Entry
  | single (it : Item)
  | paired (lhs rhs : Item)

inductive Box
  | boxA (t : Tag)
  | boxB (t : Tag)

def Box.val : Box → Nat
  | .boxA t => t.weight * 2 + 1
  | .boxB t => t.weight * 3 + 2

def mixA (a b : Tag) : Nat := a.weight * 2 + b.weight + 1
def mixB (a b : Tag) (k : Nat) : Nat := a.weight + b.weight * 3 + k

def stepOpt (n : Nat) : Option Nat :=
  if n == 0 then none else some (n + 4)

def scoreEntryAlpha (e : Entry) : Option Nat := do
  match e with
  | .single it =>
    let picked : Box := .boxA it.fieldA
    let base ← stepOpt (picked.val + it.fieldA.weight * 2 + 5)
    let bonus := mixA it.fieldA it.fieldB + base * 3 + 7
    let total := bonus + base + picked.val + 11
    pure total
  | .paired lhs rhs =>
    let left ← stepOpt (mixA lhs.fieldA rhs.fieldB + lhs.fieldA.weight + 9)
    let right ← stepOpt (lhs.fieldB.weight * 2 + rhs.fieldB.weight + 13)
    let combined := (left + right) * 2 + left + right + 17
    pure combined

def scoreEntryBeta (e : Entry) : Option Nat := do
  match e with
  | .single rec =>
    let picked : Box := .boxB rec.fieldB
    let base ← stepOpt (picked.val + rec.fieldB.weight * 2 + 5)
    let bonus := mixB rec.fieldB rec.fieldA 2 + base * 3 + 7
    let total := bonus + base + picked.val + 11
    pure total
  | .paired p q =>
    let left ← stepOpt (mixB p.fieldB q.fieldA 2 + p.fieldB.weight + 9)
    let right ← stepOpt (p.fieldB.weight * 2 + q.fieldB.weight + 13)
    let combined := (left + right) * 2 + left + right + 17
    pure combined

{byClosureTrapSrc}
theorem scoreEntryAlpha_single :
    scoreEntryAlpha (.single ⟨.t0, .t1⟩) = some 125 := rfl
theorem scoreEntryAlpha_paired :
    scoreEntryAlpha (.paired ⟨.t0, .t1⟩ ⟨.t1, .t2⟩) = some 209 := rfl
theorem scoreEntryBeta_single :
    scoreEntryBeta (.single ⟨.t0, .t1⟩) = some 195 := rfl
theorem scoreEntryBeta_paired :
    scoreEntryBeta (.paired ⟨.t0, .t1⟩ ⟨.t1, .t2⟩) = some 239 := rfl

end {m}
"

private def countTagToNatParams : Expr → Nat
  | .forallE _ (.forallE _ (.const d _) (.const r _) _) body _ =>
    (if lastNameComponent d == "Tag" && r == ``Nat then 1 else 0) + countTagToNatParams body
  | .forallE _ _ body _ => countTagToNatParams body
  | _ => 0

private def isItemDom : Expr → Bool
  | .const d _ => lastNameComponent d == "Item"
  | _ => false

private def countItemFunParams : Expr → Nat
  | .forallE _ (.forallE _ dom _ _) body _ =>
    (if isItemDom dom then 1 else 0) + countItemFunParams body
  | .forallE _ _ body _ => countItemFunParams body
  | _ => 0

private def hasBinaryItemFunParam : Expr → Bool
  | .forallE _ (.forallE _ d1 (.forallE _ d2 _ _) _) body _ =>
    (isItemDom d1 && isItemDom d2) || hasBinaryItemFunParam body
  | .forallE _ _ body _ => hasBinaryItemFunParam body
  | _ => false

private def badAxiomsInModule (env : Environment) (roots : List Name) : List Name :=
  let cm := envConstMap env
  (collectReachable cm (fun _ => usedConstants) roots).toList.filter fun u =>
    match cm[u]? with
    | some (.axiomInfo _) => !isStandardAxiom u
    | _ => false

private structure PolyJobSpec where
  slug        : String
  modLeaf     : String
  fixture     : Name → String
  helperName  : String
  members     : List String
  thms        : List String
  checkSource : String → Except String Unit
  checkHelper : Std.HashMap Name ConstantInfo → Name → ConstantInfo → Except String Unit

private def runPolyTemperJob (ctx : E2eCtx) (spec : PolyJobSpec) : IO (Except String Unit) := do
  let dir := ctx.scratch / s!"{spec.slug}-{← IO.monoNanosNow}"
  let f := s!"FixtureDomain/{spec.modLeaf}.lean"
  let m := `FixtureDomain ++ .mkStr1 spec.modLeaf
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
    writeRelFile dir.toString f (spec.fixture m)
    prependRelFile dir.toString "FixtureDomain.lean" s!"import FixtureDomain.{spec.modLeaf}\n"
    mustSucceed s!"{spec.slug} build0" (← build)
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
    if let .error e := spec.checkSource after then return .error e
    mustSucceed s!"{spec.slug} build1" (← build)
    if let .error e := (← runCheck ctx dir).bind expectClean then
      return .error e
    let (aCst, aDag, pm) ← measure
    if aCst ≥ bCst || aDag ≥ bDag then
      return .error s!"expected strict CST+DAG shrink ({bCst}->{aCst}, {bDag}->{aDag})"
    match pm.toList.find? fun (nm, _) => lastNameComponent (userName nm) == spec.helperName with
    | some (hNm, ci) =>
      if let .error e := spec.checkHelper pm hNm ci then return .error e
    | none => return .error s!"missing hoisted {spec.helperName} constant in kernel env"
    if !spec.thms.all fun t => (pm[m ++ .mkStr1 t]?).any fun | .thmInfo _ => true | _ => false then
      return .error "semantic preservation theorems missing after temper"
    let callsHelper (d : String) : Bool :=
      (collectReachable pm (fun _ => usedConstants) [m ++ .mkStr1 d]).toList.any fun u =>
        lastNameComponent (userName u) == spec.helperName
    if !spec.members.all callsHelper then
      return .error s!"members do not all delegate to hoisted {spec.helperName}"
    mustSucceed s!"{spec.slug} run2" (← runTemper)
    if (← IO.FS.readFile (dir / f)) != after then
      return .error "Run 2 was not byte-identical"
    return .ok ()
  catch e => return .error s!"{e}"
  finally let _ ← (IO.FS.removeDirAll dir).toBaseIO

def jobs (ctx : E2eCtx) : List (String × IO (Except String Unit)) :=
  [("polyhoist-binders / alpha-renamed match & fun binders hoist with captured params",
    runPolyTemperJob ctx {
      slug := "polyhoist-binders"
      modLeaf := "PolyBinders"
      fixture := polyBindersFixture
      helperName := "evalNode"
      members := ["evalNodeAlpha", "evalNodeBeta"]
      thms := ["evalNodeAlpha_leaf_t0", "evalNodeAlpha_pair_t1_t2",
        "evalNodeBeta_leaf_t0", "evalNodeBeta_pair_t1_t2"]
      checkSource := fun after =>
        let hasCaptureArg := hasSub after "=> y.scoreB" || hasSub after "=> x.scoreB"
        if !hasSub after "private def evalNode " || (after.splitOn "match n with").length != 2 ||
            !hasSub after "evalNode (" || !hasSub after "=> baseBonus" || !hasCaptureArg ||
            !hasSub after byTrapSrc.trimAscii.toString || hasSub after "private def byTrap" then
          .error s!"expected hoisted evalNode & untouched by-trap:\n{after}"
        else .ok ()
      checkHelper := fun _ _ ci =>
        if countTagToNatParams ci.type < 2 then
          .error "hoisted evalNode missing captured Tag → Nat parameters"
        else .ok ()
    }),
   ("polyhoist-closure / higher-order closure-lifting over match & do pattern binders",
    runPolyTemperJob ctx {
      slug := "polyhoist-closure"
      modLeaf := "PolyClosure"
      fixture := polyClosureFixture
      helperName := "scoreEntry"
      members := ["scoreEntryAlpha", "scoreEntryBeta"]
      thms := ["scoreEntryAlpha_single", "scoreEntryAlpha_paired",
        "scoreEntryBeta_single", "scoreEntryBeta_paired"]
      checkSource := fun after =>
        let hasBoxLam :=
          (hasSub after "=> .boxA" || hasSub after "=> Box.boxA") &&
          (hasSub after "=> .boxB" || hasSub after "=> Box.boxB")
        let hasMixLam := hasSub after "=> mixA" && hasSub after "=> mixB"
        if !hasSub after "private def scoreEntry " ||
            (after.splitOn "match e with").length != 2 ||
            !hasSub after "scoreEntry (" || !hasSub after "fun " ||
            !hasBoxLam || !hasMixLam || hasSub after "Eq.ndrec" ||
            !hasSub after byClosureTrapSrc.trimAscii.toString ||
            hasSub after "private def byClosureTrap" then
          .error s!"expected closure-lifted scoreEntry & untouched by-trap:\n{after}"
        else .ok ()
      checkHelper := fun pm hNm ci =>
        let used := collectReachable pm (fun _ => usedConstants) [hNm]
        if countItemFunParams ci.type < 3 || !hasBinaryItemFunParam ci.type then
          .error "hoisted scoreEntry missing higher-order Item → ... closure params"
        else if used.contains ``Eq.ndrec || used.contains ``Eq.rec then
          .error "hoisted scoreEntry introduced Eq.ndrec/Eq.rec"
        else .ok ()
    })]

end Tests.TemperPolyE2E
