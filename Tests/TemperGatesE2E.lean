import Tests.E2eSupport

/-! Per-domain E2E tests for Trampoline activation gates (Errors #2, #3, #4, #5). -/

namespace Tests.TemperGatesE2E

open Tests.E2eSupport Lean

private def modBaseSrc : String :=
  r##"namespace FixtureDomain.ModBase

def baseBias : Nat := 1

end FixtureDomain.ModBase
"##

private def mkNearMissMod (modName fnName : String) (bias : Nat) : String :=
  s!"import FixtureDomain.ModBase\n\nnamespace FixtureDomain.{modName}\n\n" ++
  s!"def {fnName} (n : Nat) : Nat :=\n  (((n + 1) * 2 + (n + 3)) * 4 + (n + 5)) + {bias}\n\n" ++
  s!"end FixtureDomain.{modName}\n"

private def mkBeqType (ty p : String) (ars : List Nat) : String :=
  let rep (k : Nat) (f : Nat → String) := String.join ((List.range k).map f)
  let ctors := "\n".intercalate <| ars.zipIdx.map fun (k, i) =>
    s!"  | {p}{i}{rep k (s!" (a{·} : Atom)")}"
  let arms := "\n".intercalate <| ars.zipIdx.flatMap fun (a, i) => ars.zipIdx.map fun (b, j) =>
    if i != j then
      s!"  | .{p}{i}{rep a fun _ => " _"}, .{p}{j}{rep b fun _ => " _"} => false"
    else
      let rhs :=
        if a == 0 then "true"
        else " && ".intercalate ((List.range a).map fun k => s!"x{k} == y{k}")
      s!"  | .{p}{i}{rep a (s!" x{·}")}, .{p}{j}{rep b (s!" y{·}")} => {rhs}"
  s!"inductive {ty}\n{ctors}\n\ninstance : BEq {ty} where\n  beq\n{arms}\n\n"

private def modSopSrc : String :=
  let types := [
    ("KindA", "a", [0, 1, 2, 3, 1, 2, 1]),
    ("KindB", "b", [0, 2, 1, 2, 3, 0, 2]),
    ("KindC", "c", [1, 0, 2, 1, 0, 3, 1])
  ]
  "namespace FixtureDomain.ModSop\n\ninductive Atom | a | b deriving DecidableEq\n\n" ++
  String.join (types.map fun (ty, p, ars) => mkBeqType ty p ars) ++
  "end FixtureDomain.ModSop\n"

private def modFixSrc : String :=
  r##"namespace FixtureDomain.ModFix

def mkFixtureAlpha (a b c : Nat) : Prop :=
  let x := a + b
  let y := b + c
  let z := a + c
  let s := x + y + z
  s = 2 * (a + b + c) ∧ x ≤ x + y ∧ y ≤ y + z ∧ z ≤ s

def mkFixtureBeta (p q r : Nat) : Prop :=
  let u := p + q
  let v := q + r
  let w := p + r
  let t := u + v + w
  t = 2 * (p + q + r) ∧ u ≤ u + v ∧ v ≤ v + w ∧ w ≤ t

end FixtureDomain.ModFix
"##

private def modShrinkCstSrc : String :=
  r##"namespace FixtureDomain.ModShrinkCst

inductive Tree
  | leaf
  | push (c : Tree)
  | dup (c : Tree)
  | fork (l r : Tree)

def Tree.size : Tree → Nat
  | .leaf => 1
  | .push c => c.size + 1
  | .dup c => c.size + c.size
  | .fork l r => l.size + r.size

def Tree.eval (base step : Nat) : Tree → Nat
  | .leaf => base
  | .push c => c.eval base step + step
  | .dup c => c.eval base step + c.eval base step
  | .fork l r => l.eval base step + r.eval base step

theorem shrinkableStep (a b : Nat) (h : a ≤ b) : a + 3 ≤ b + 3 := by
  have s1 : a ≤ b := h
  have s2 : a + 1 ≤ b + 1 := Nat.add_le_add_right s1 1
  have s3 : a + 2 ≤ b + 2 := Nat.add_le_add_right s2 1
  exact Nat.add_le_add_right s3 1

theorem boundPairAlpha (k m : Nat) (t : Tree) :
    t.eval k m ≤ t.size * (k + m) ∧ k ≤ k + m :=
  ⟨by
    induction t with
    | leaf =>
      rw [Tree.eval, Tree.size, Nat.one_mul]
      exact Nat.le_add_right _ _
    | push c ih =>
      rw [Tree.eval, Tree.size, Nat.add_mul, Nat.one_mul]
      exact Nat.add_le_add ih (Nat.le_add_left _ _)
    | dup c ih =>
      rw [Tree.eval, Tree.size, Nat.add_mul]
      exact Nat.add_le_add ih ih
    | fork l r ihl ihr =>
      rw [Tree.eval, Tree.size, Nat.add_mul]
      exact Nat.add_le_add ihl ihr,
   Nat.le_add_right k m⟩

theorem boundPairBeta (a b : Nat) (t : Tree) :
    t.eval a b ≤ t.size * (a + b) ∧ a ≤ b + a :=
  ⟨by
    induction t with
    | leaf =>
      rw [Tree.eval, Tree.size, Nat.one_mul]
      exact Nat.le_add_right _ _
    | push c ih =>
      rw [Tree.eval, Tree.size, Nat.add_mul, Nat.one_mul]
      exact Nat.add_le_add ih (Nat.le_add_left _ _)
    | dup c ih =>
      rw [Tree.eval, Tree.size, Nat.add_mul]
      exact Nat.add_le_add ih ih
    | fork l r ihl ihr =>
      rw [Tree.eval, Tree.size, Nat.add_mul]
      exact Nat.add_le_add ihl ihr,
   Nat.le_add_left a b⟩

end FixtureDomain.ModShrinkCst
"##

private def gateFiles : List (String × String) := [
  ("FixtureDomain/ModBase.lean", modBaseSrc),
  ("FixtureDomain/ModLeft.lean", mkNearMissMod "ModLeft" "scoreLeft" 7),
  ("FixtureDomain/ModRight.lean", mkNearMissMod "ModRight" "scoreRight" 19),
  ("FixtureDomain/ModSop.lean", modSopSrc),
  ("FixtureDomain/ModFix.lean", modFixSrc),
  ("FixtureDomain/ModShrinkCst.lean", modShrinkCstSrc)
]

private def runTemperOk (ctx : E2eCtx) (dir : System.FilePath) (label : String) : IO Unit := do
  let r ← ctx.ops.runCmd ctx.bin #["--json", "temper", dir.toString] "." ctx.lakeEnv
  mustSucceed label r
  let raw := r.stdout.trimAscii.toString
  let j ← IO.ofExcept ((Json.parse raw).mapError fun e => s!"{label}: bad JSON ({e})\n{raw}")
  let cert := match j.getObjValAs? String "certVerdict" with | .ok s => s | .error _ => ""
  if (j.getObjValAs? Bool "ok").toOption != some true ||
      (cert != "unchangedExact" && cert != "entailedByBridge") then
    throw (IO.userError s!"{label}: unexpected temper verdict '{cert}'\n{raw}")

private def runTemperGatesE2E (ctx : E2eCtx) : IO (Except String Unit) := do
  let dir := ctx.scratch / s!"temper-gates-{← IO.monoNanosNow}"
  let readMod (name : String) := IO.FS.readFile (dir / s!"FixtureDomain/{name}.lean")
  try
    freshCopy ctx.template dir
    for (rel, src) in gateFiles do
      writeRelFile dir.toString rel src
    prependRelFile dir.toString "FixtureDomain.lean" <|
      r##"import FixtureDomain.ModBase
import FixtureDomain.ModLeft
import FixtureDomain.ModRight
import FixtureDomain.ModSop
import FixtureDomain.ModFix
import FixtureDomain.ModShrinkCst
"##
    mustSucceed "gates build0" (← runIn ctx.ops dir "lake" #["build"] ctx.lakeEnv)
    IO.ofExcept ((← runCheck ctx dir).bind expectClean)

    runTemperOk ctx dir "temper run1"

    let afterBase ← readMod "ModBase"
    let afterLeft ← readMod "ModLeft"
    let afterRight ← readMod "ModRight"
    let afterSop ← readMod "ModSop"
    let afterFix ← readMod "ModFix"
    let afterShrink ← readMod "ModShrinkCst"

    let checks : List (Bool × String) := [
      (afterBase != modBaseSrc && hasSub afterBase "@[simp] theorem " &&
          hasSub afterLeft "_root_." && hasSub afterRight "_root_.",
        "gate1 (cross-module near-miss with 0 exact clones) not rewritten"),
      (afterSop != modSopSrc && hasSub afterSop "SopEquiv" && hasSub afterSop "sBeq",
        "gate2 (BeqSop-only without Family 1 wrappers) not rewritten"),
      (afterFix != modFixSrc && hasSub afterFix "private def ",
        "gate3 (fixture-only clone pair) not rewritten"),
      (afterShrink != modShrinkCstSrc && !hasSub afterShrink "have s3" &&
          hasSub afterShrink "private theorem " &&
          (afterShrink.splitOn "induction t with").length == 2,
        "gate4 (Pass 4 shrink + Pass 4.5 tactic CST clone) not rewritten")
    ]
    let failed := checks.filterMap fun (ok, msg) => if ok then none else some msg
    if !failed.isEmpty then
      return .error (String.intercalate "; " failed)

    mustSucceed "gates build1" (← runIn ctx.ops dir "lake" #["build"] ctx.lakeEnv)
    IO.ofExcept ((← runCheck ctx dir).bind expectClean)

    let snaps1 ← gateFiles.mapM fun (rel, _) => do
      pure (rel, ← IO.FS.readBinFile (dir / System.FilePath.mk rel))
    runTemperOk ctx dir "temper run2"
    for (rel, b1) in snaps1 do
      if (← IO.FS.readBinFile (dir / System.FilePath.mk rel)) != b1 then
        return .error s!"run2 modified '{rel}'"
    return .ok ()
  catch e =>
    return .error s!"{e}"
  finally
    let _ ← (IO.FS.removeDirAll dir).toBaseIO

def jobs (ctx : E2eCtx) : List (String × IO (Except String Unit)) :=
  [("temper-gates / cross-module near-miss, BeqSop-only, fixture-only & shrink+tactic CST",
    runTemperGatesE2E ctx)]

end Tests.TemperGatesE2E
