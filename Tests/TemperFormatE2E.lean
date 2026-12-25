import Tests.E2eSupport
import AspergillusV2Shell.TemperBundleShrinkOps

/-! Per-domain E2E tests for Temper 100-col emitted helper formatting across
    `GenericSop`, `PolyHoist`, and `CstContract`. -/

namespace Tests.TemperFormatE2E

open Tests.E2eSupport Lean AspergillusV2.Types.Values
open AspergillusV2Shell.TemperOps AspergillusV2.Temper.BundleShrinkSupport

private def mkByteWrap (stem : String) : String :=
  let nm := s!"{stem}Key"
  let fn := s!"parse{stem}"
  let err := s!"bad{stem}"
s!"structure {nm} where
  private mk ::
  payload : ByteArray
  ok : isGoodBytes payload = true

instance : DecidableEq {nm} := fun lhs rhs =>
  match decEq lhs.payload.data rhs.payload.data with
  | isTrue hData =>
    isTrue (by
      have hBytes : lhs.payload = rhs.payload := ByteArray.ext hData
      cases lhs; cases rhs; cases hBytes; rfl)
  | isFalse hNeq =>
    isFalse (fun hEq => by
      have hRaw : lhs.payload = rhs.payload := congrArg {nm}.payload hEq
      have hData : lhs.payload.data = rhs.payload.data :=
        congrArg ByteArray.data hRaw
      exact hNeq hData)

instance : Hashable {nm} where
  hash := fun tok => hash tok.payload

instance : LawfulHashable {nm} where
  hash_eq _ _ h := by
    have hEq := eq_of_beq h
    subst hEq
    rfl

instance : Ord {nm} where
  compare := fun lhs rhs => compare lhs.payload rhs.payload

def {fn} (raw : ByteArray) : Except ByteErr {nm} :=
  if h : isGoodBytes raw = true then
    .ok ({nm}.mk raw h)
  else
    .error .{err}

@[simp] theorem {fn}_self (t : {nm}) :
    {fn} t.payload = .ok t := by
  rcases t with ⟨raw, h⟩
  simp [{fn}, h]

theorem {fn}_ok (raw : ByteArray) (t : {nm})
    (h : {fn} raw = .ok t) : t.payload = raw := by
  unfold {fn} at h
  by_cases hc : isGoodBytes raw = true
  · simp [hc] at h
    subst h
    rfl
  · simp [hc] at h

"

private def valuesFixture : String :=
  let wrappers := String.join (["Token", "Badge", "Seal", "Nonce", "Digest"].map mkByteWrap)
  "namespace FixtureDomain.Types.Values\n\n" ++
  "inductive ByteErr\n  | badToken\n  | badBadge\n  | badSeal\n  | badNonce\n  | badDigest\n" ++
  "  deriving Repr, BEq, DecidableEq\n\n" ++
  "def isGoodBytes (bs : ByteArray) : Bool := bs.size == 8\n\n" ++
  "instance : Ord ByteArray where\n  compare a b := compare a.data b.data\n\n" ++
  wrappers ++
  "end FixtureDomain.Types.Values\n"

private def polyFormatFixture : String :=
r##"namespace FixtureDomain.PolyFormat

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

def evalNodeAlpha (n : Node) (offset : Nat) (scale : Nat) (bias : Nat) : Nat :=
  let step : Tag → Nat := fun u => u.scoreA * scale + bias
  match n with
  | .leaf x =>
    let base := step x * 2 + offset
    let bonus := base + baseBonus
    bonus * 3 + base + step x + 5
  | .pair l r =>
    let left := step l * 2 + offset + 2
    let right := step r * 2 + offset + 8
    (left + right) * 3 + left + right + 23

def evalNodeBeta (n : Node) (offset : Nat) (scale : Nat) (bias : Nat) : Nat :=
  let step : Tag → Nat := fun v => v.scoreB * scale + bias
  match n with
  | .leaf y =>
    let base := step y * 2 + offset
    let bonus := base + y.scoreB
    bonus * 3 + base + step y + 5
  | .pair p q =>
    let left := step p * 2 + offset + 2
    let right := step q * 2 + offset + 8
    (left + right) * 3 + left + right + 23

theorem evalNodeAlpha_leaf_t0 : evalNodeAlpha (.leaf .t0) 11 3 7 = 244 := rfl
theorem evalNodeAlpha_pair_t1_t2 : evalNodeAlpha (.pair .t1 .t2) 11 3 7 = 551 := rfl
theorem evalNodeBeta_leaf_t0 : evalNodeBeta (.leaf .t0) 11 3 7 = 322 := rfl
theorem evalNodeBeta_pair_t1_t2 : evalNodeBeta (.pair .t1 .t2) 11 3 7 = 887 := rfl

end FixtureDomain.PolyFormat
"##

private def cstFormatFixture : String :=
r##"namespace FixtureDomain.CstFormat

inductive WeightedTree
  | leaf
  | push (c : WeightedTree)
  | dup (c : WeightedTree)
  | fork (l r : WeightedTree)

def WeightedTree.size : WeightedTree → Nat
  | .leaf => 1
  | .push c => c.size + 1
  | .dup c => c.size + c.size
  | .fork l r => l.size + r.size

def WeightedTree.eval (base step bonus : Nat) : WeightedTree → Nat
  | .leaf => base
  | .push c => c.eval base step bonus + bonus
  | .dup c => c.eval base step bonus + c.eval base step bonus
  | .fork l r => l.eval base step bonus + r.eval base step bonus

theorem weightedEvalBoundAlpha (baseOffset stepOffset bonusOffset : Nat)
    (t : WeightedTree) :
    t.eval baseOffset stepOffset bonusOffset ≤
      t.size * (baseOffset + stepOffset + bonusOffset) + 1 :=
  Nat.le_trans
    (show t.eval baseOffset stepOffset bonusOffset ≤
        t.size * (baseOffset + stepOffset + bonusOffset) from
      by
        induction t with
        | leaf =>
          rw [WeightedTree.eval, WeightedTree.size, Nat.one_mul]
          exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
        | push c ih =>
          rw [WeightedTree.eval, WeightedTree.size, Nat.add_mul, Nat.one_mul]
          exact Nat.add_le_add ih (Nat.le_add_left _ _)
        | dup c ih =>
          rw [WeightedTree.eval, WeightedTree.size, Nat.add_mul]
          exact Nat.add_le_add ih ih
        | fork l r ihl ihr =>
          rw [WeightedTree.eval, WeightedTree.size, Nat.add_mul]
          exact Nat.add_le_add ihl ihr)
    (Nat.le_add_right _ _)

theorem weightedEvalBoundBeta (baseOffset stepOffset bonusOffset : Nat)
    (t : WeightedTree) :
    t.eval baseOffset stepOffset bonusOffset ≤
      t.size * (baseOffset + stepOffset + bonusOffset) + 2 :=
  Nat.le_trans
    (show t.eval baseOffset stepOffset bonusOffset ≤
        t.size * (baseOffset + stepOffset + bonusOffset) from
      by
        induction t with
        | leaf =>
          rw [WeightedTree.eval, WeightedTree.size, Nat.one_mul]
          exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
        | push c ih =>
          rw [WeightedTree.eval, WeightedTree.size, Nat.add_mul, Nat.one_mul]
          exact Nat.add_le_add ih (Nat.le_add_left _ _)
        | dup c ih =>
          rw [WeightedTree.eval, WeightedTree.size, Nat.add_mul]
          exact Nat.add_le_add ih ih
        | fork l r ihl ihr =>
          rw [WeightedTree.eval, WeightedTree.size, Nat.add_mul]
          exact Nat.add_le_add ihl ihr)
    (Nat.le_add_right _ _)

theorem weightedEvalBoundGamma (baseOffset stepOffset bonusOffset : Nat)
    (t : WeightedTree) :
    t.eval baseOffset stepOffset bonusOffset ≤
      t.size * (baseOffset + stepOffset + bonusOffset) + 3 :=
  Nat.le_trans
    (show t.eval baseOffset stepOffset bonusOffset ≤
        t.size * (baseOffset + stepOffset + bonusOffset) from
      by
        induction t with
        | leaf =>
          rw [WeightedTree.eval, WeightedTree.size, Nat.one_mul]
          exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
        | push c ih =>
          rw [WeightedTree.eval, WeightedTree.size, Nat.add_mul, Nat.one_mul]
          exact Nat.add_le_add ih (Nat.le_add_left _ _)
        | dup c ih =>
          rw [WeightedTree.eval, WeightedTree.size, Nat.add_mul]
          exact Nat.add_le_add ih ih
        | fork l r ihl ihr =>
          rw [WeightedTree.eval, WeightedTree.size, Nat.add_mul]
          exact Nat.add_le_add ihl ihr)
    (Nat.le_add_right _ _)

end FixtureDomain.CstFormat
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

private def findLongLines (relFile src : String) : List String :=
  ((src.splitOn "\n").zipIdx 1).filterMap fun (line, lineNo) =>
    if line.length > 100 then
      some s!"{relFile}:{lineNo} ({line.length} cols): {line}"
    else none

private def runTemperFormatE2E (ctx : E2eCtx) : IO (Except String Unit) := do
  let dir := ctx.scratch / s!"temper-emit-100col-{← IO.monoNanosNow}"
  let targets : List (String × Name × String) := [
    ("FixtureDomain/Types/Values.lean", `FixtureDomain.Types.Values, valuesFixture),
    ("FixtureDomain/PolyFormat.lean", `FixtureDomain.PolyFormat, polyFormatFixture),
    ("FixtureDomain/CstFormat.lean", `FixtureDomain.CstFormat, cstFormatFixture)
  ]
  let runTemper := ctx.ops.runCmd ctx.bin #["--json", "temper", dir.toString] "." ctx.lakeEnv
  try
    freshCopy ctx.template dir
    for (rel, _, src) in targets do
      let badBase := findLongLines rel src
      if !badBase.isEmpty then
        return .error s!"baseline fixture exceeds 100 cols:\n{"\n".intercalate badBase}"
      writeRelFile dir.toString rel src
    prependRelFile dir.toString "FixtureDomain.lean"
      ("import FixtureDomain.Types.Values\n" ++
       "import FixtureDomain.PolyFormat\n" ++
       "import FixtureDomain.CstFormat\n")
    mustSucceed "baseline build" (← runIn ctx.ops dir "lake" #["build"] ctx.lakeEnv)
    IO.ofExcept ((← runCheck ctx dir).bind expectClean)
    let beforeCsts ← targets.mapM fun (rel, modName, _) => measureCst ctx dir rel modName
    let r1 ← runTemper
    IO.ofExcept (checkTemperOk "run1" r1.stdout r1.exitCode)
    let afterSrcs ← targets.mapM fun (rel, _, _) => IO.FS.readFile (dir / rel)
    let [valAfter, polyAfter, cstAfter] := afterSrcs
      | return .error "internal error: unexpected target count"
    if !hasSub valAfter "private structure SopRefinedEquiv" ||
       !hasSub valAfter "rBaDecEq" || !hasSub valAfter "rIso_TokenKey" then
      return .error s!"GenericSop rewrite did not apply:\njson={r1.stdout}\n{valAfter}"
    if !hasSub polyAfter "private def evalNode" ||
       (polyAfter.splitOn "match n with").length != 2 then
      return .error s!"PolyHoist rewrite did not apply:\njson={r1.stdout}\n{polyAfter}"
    if !hasSub cstAfter "private theorem " ||
       (cstAfter.splitOn "induction t with").length != 2 then
      return .error s!"CstContract rewrite did not apply:\njson={r1.stdout}\n{cstAfter}"
    mustSucceed "post-temper build" (← runIn ctx.ops dir "lake" #["build"] ctx.lakeEnv)
    IO.ofExcept ((← runCheck ctx dir).bind expectClean)
    for ((rel, modName, _), bCst) in targets.zip beforeCsts do
      let aCst ← measureCst ctx dir rel modName
      if aCst ≥ bCst then
        return .error s!"{rel}: expected strict CST shrink ({bCst} -> {aCst})"
    let longLines := (targets.zip afterSrcs).flatMap fun ((rel, _, _), src) =>
      findLongLines rel src
    if !longLines.isEmpty then
      return .error s!"emitted lines exceed 100 cols:\n{"\n".intercalate longLines}"
    let r2 ← runTemper
    IO.ofExcept (checkTemperOk "run2" r2.stdout r2.exitCode)
    for ((rel, _, _), firstSrc) in targets.zip afterSrcs do
      if (← IO.FS.readFile (dir / rel)) != firstSrc then
        return .error s!"{rel}: Run 2 was not byte-identical"
    return .ok ()
  catch e =>
    return .error s!"{e}"
  finally
    let _ ← (IO.FS.removeDirAll dir).toBaseIO

def jobs (ctx : E2eCtx) : List (String × IO (Except String Unit)) :=
  [("temper-emit-100col / GenericSop, PolyHoist & CstContract emit <=100-col lines & idempotence",
    runTemperFormatE2E ctx)]

end Tests.TemperFormatE2E
