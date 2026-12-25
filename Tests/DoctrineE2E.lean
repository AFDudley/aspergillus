import Tests.E2eSupport

/-! Per-domain E2E tests for `AspergillusV2` universal doctrine enforcement. -/

namespace Tests.DoctrineE2E

open Tests.E2eSupport Lean

private def hasStrictSurfacePair (v : CheckVerdict) : Bool :=
  match Json.parse v.raw >>= fun j => j.getObjValAs? (Array Json) "violations" with
  | .error _ => false
  | .ok arr =>
    let tagOf (tgt sub : String) : Option String := arr.findSome? fun o =>
      match o.getObjValAs? String "tag", o.getObjValAs? String "target",
            o.getObjValAs? String "detail" with
      | .ok tg, .ok tr, .ok dt => if tr == tgt && hasSub dt sub then some tg else none
      | _, _, _ => none
    match tagOf "InspectCore.Expr.emit" "surface emitter",
          tagOf "InspectCore.Mode.label" "surface table" with
    | some t1, some t2 =>
      v.exitCode != 0 && !v.ok && v.tags.length == 2 && arr.size == 2 &&
      t1 != t2 && v.tags.contains t1 && v.tags.contains t2
    | _, _ => false

private def runUniversalSurfaceE2E (ctx : E2eCtx) : IO (Except String Unit) := do
  let dir := ctx.scratch / s!"universal-surface-{← IO.monoNanosNow}"
  let core :=
    "inductive Expr | atom | pair (a b : Expr)\n" ++
    "def Expr.emit : Expr → String\n  | .atom => \"a\"\n" ++
    "  | .pair a b => \"(\" ++ a.emit ++ \",\" ++ b.emit ++ \")\"\n" ++
    "inductive Mode | fast | slow\n" ++
    "def Mode.label : Mode → String | .fast => \"fast\" | .slow => \"slow\"\n"
  let mkInspect (extra : String) := s!"namespace InspectCore\n{core}{extra}end InspectCore\n"
  let mainSrc (extra : String) :=
    "import InspectCore\ndef main : IO UInt32 := do\n" ++
    s!"  let _ := InspectCore.Expr.emit .atom\n{extra}  pure 0\n"
  let lakeToml := mkStrictLakefile "univsurf"
    ["InspectCore", "univsurf", "univsurf_tests"] "univsurf_tests"
    [("inspectionLib", "\"InspectCore\""), ("emitterLibs", "[\"InspectCore\"]")]
    ["InspectCore"] [("univsurf", "Main"), ("univsurf_tests", "Tests.Main")]
  let testSrc :=
    "import InspectCore\ndef main : IO UInt32 := do\n" ++
    "  let _ : List InspectCore.Expr := [.atom, .pair .atom .atom]\n" ++
    "  let _ : List InspectCore.Mode := [.fast, .slow]\n  let _ ← IO.getEnv \"HOME\"\n  pure 0\n"
  try
    for (rel, body) in [
      ("lean-toolchain", "leanprover/lean4:v4.35.0\n"), (".gitignore", ".lake/\n"),
      ("lakefile.toml", lakeToml), ("InspectCore.lean", mkInspect ""),
      ("Main.lean", mainSrc ""), ("Tests/Main.lean", testSrc)
    ] do writeRelFile dir.toString rel body
    for (lbl, args) in [("git init", #["init", "-q", "."]), ("git add", #["add", "-A"]),
        ("git commit", #["-c", "user.email=t@example.com", "-c", "user.name=t", "commit", "-q",
          "-m", "init"])] do mustSucceed lbl (← runIn ctx.ops dir "git" args)
    mustSucceed "lake build" (← runIn ctx.ops dir "lake" #["build"] ctx.lakeEnv)
    let v1 ← IO.ofExcept (← runCheck ctx dir)
    if !hasStrictSurfacePair v1 then
      return .error s!"expected exact 2 surface refusals, got tags={v1.tags}\n{v1.raw}"
    let thm := "theorem Expr.emit_ne (e : Expr) : e.emit ≠ \"\" := by\n  cases e with\n" ++
      "  | atom => decide\n  | pair a b =>\n    intro h\n" ++
      "    have hl := congrArg String.length h\n    simp [Expr.emit] at hl\n"
    writeRelFile dir.toString "InspectCore.lean" (mkInspect thm)
    writeRelFile dir.toString "Main.lean" (mainSrc "  let _ := InspectCore.Mode.label .fast\n")
    mustSucceed "lake build pos" (← runIn ctx.ops dir "lake" #["build"] ctx.lakeEnv)
    IO.ofExcept ((← runCheck ctx dir).bind expectClean)
    let ax := "axiom fakeAnchor : ∀ e : Expr, e.emit ≠ \"\"\n" ++
      "theorem Expr.emit_ne (e : Expr) : e.emit ≠ \"\" := fakeAnchor e\n"
    writeRelFile dir.toString "InspectCore.lean" (mkInspect ax)
    mustSucceed "lake build ax" (← runIn ctx.ops dir "lake" #["build"] ctx.lakeEnv)
    let v3 ← IO.ofExcept (← runCheck ctx dir)
    if v3.exitCode != 0 && !v3.ok && v3.tags.length == 1 && hasSub v3.raw "fakeAnchor" then
      return .ok ()
    return .error s!"admitted-axiom anchor not refused: tags={v3.tags}\n{v3.raw}"
  catch e => return .error s!"{e}"
  finally let _ ← (IO.FS.removeDirAll dir).toBaseIO

def jobs (ctx : E2eCtx) : List (String × IO (Except String Unit)) :=
  [("universal-surface / inspectionLib + emitterLibs catches emitter & dead surface",
    runUniversalSurfaceE2E ctx)]

end Tests.DoctrineE2E
