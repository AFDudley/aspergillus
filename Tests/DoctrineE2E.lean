import Tests.E2eSupport

/-! Per-domain E2E tests for `AspergillusV2` universal doctrine enforcement. -/

namespace Tests.DoctrineE2E

open Tests.E2eSupport

private def runUniversalSurfaceE2E (ctx : E2eCtx) : IO (Except String Unit) := do
  let dir := ctx.scratch / s!"universal-surface-{← IO.monoNanosNow}"
  try
    IO.FS.createDirAll dir
    let lakeToml := mkStrictLakefile "univsurf"
      ["InspectCore", "univsurf", "univsurf_tests"] "univsurf_tests"
      [("inspectionLib", "\"InspectCore\""), ("emitterLibs", "[\"InspectCore\"]")]
      ["InspectCore"] [("univsurf", "Main"), ("univsurf_tests", "Tests.Main")]
    let inspectSrc :=
      "namespace InspectCore\n" ++
      "inductive Expr | atom | pair (a b : Expr)\n" ++
      "def Expr.emit : Expr → String\n" ++
      "  | .atom => \"a\"\n  | .pair a b => \"(\" ++ a.emit ++ \",\" ++ b.emit ++ \")\"\n" ++
      "inductive Mode | fast | slow\n" ++
      "def Mode.label : Mode → String | .fast => \"fast\" | .slow => \"slow\"\n" ++
      "end InspectCore\n"
    let mainSrc :=
      "import InspectCore\ndef main : IO UInt32 := do\n" ++
      "  let _ := InspectCore.Expr.emit .atom\n  pure 0\n"
    let testSrc :=
      "import InspectCore\ndef main : IO UInt32 := do\n" ++
      "  let _ : List InspectCore.Expr := [.atom, .pair .atom .atom]\n" ++
      "  let _ : List InspectCore.Mode := [.fast, .slow]\n" ++
      "  let _ ← IO.getEnv \"HOME\"\n  pure 0\n"
    for (rel, content) in [
      ("lean-toolchain", "leanprover/lean4:v4.35.0\n"),
      (".gitignore", ".lake/\n"),
      ("lakefile.toml", lakeToml),
      ("InspectCore.lean", inspectSrc),
      ("Main.lean", mainSrc),
      ("Tests/Main.lean", testSrc)
    ] do
      writeRelFile dir.toString rel content
    mustSucceed "git init" (← runIn ctx.ops dir "git" #["init", "-q", "."])
    mustSucceed "git add" (← runIn ctx.ops dir "git" #["add", "-A"])
    mustSucceed "git commit" (← runIn ctx.ops dir "git"
      #["-c", "user.email=t@example.com", "-c", "user.name=t", "commit", "-q", "-m", "init"])
    mustSucceed "lake build" (← runIn ctx.ops dir "lake" #["build"] ctx.lakeEnv)
    match ← runCheck ctx dir with
    | .error e => return .error e
    | .ok v =>
      let hasEmit := hasSub v.raw "Expr.emit" && hasSub v.raw "surface emitter"
      let hasDead := hasSub v.raw "Mode.label" && hasSub v.raw "surface table"
      if v.exitCode != 0 && !v.ok && v.tags.length ≥ 2 && hasEmit && hasDead then return .ok ()
      return .error (
        s!"expected unanchored emitter + dead parallel surface refusal, " ++
        s!"got exit={v.exitCode} tags={v.tags}\n{v.raw}")
  catch e => return .error s!"{e}"
  finally let _ ← (IO.FS.removeDirAll dir).toBaseIO

def jobs (ctx : E2eCtx) : List (String × IO (Except String Unit)) :=
  [("universal-surface / inspectionLib + emitterLibs catches emitter & dead surface",
    runUniversalSurfaceE2E ctx)]

end Tests.DoctrineE2E
