import Lean.Data.Json
import AspergillusV2.TypeDoctrine

/-!
  Real-surface end-to-end test suite for `aspergillus` v2 (`Tests.Main`).
  Exercises the compiled `aspergillus` binary directly against real repositories.
-/

open Lean (Json)

private def assertTrue (label : String) (cond : Bool) : IO Unit := do
  if !cond then
    throw (IO.userError s!"FAIL: {label}")
  IO.println s!"PASS: {label}"

def main : IO UInt32 := do
  let cwd ← IO.currentDir
  let bin := cwd / ".lake" / "build" / "bin" / "aspergillus"
  let out ← IO.Process.output {
    cmd  := bin.toString
    args := #["--json", "check", cwd.toString]
  }
  if out.exitCode != 0 then
    IO.eprintln s!"FAIL: self-check exited {out.exitCode}\nstdout: {out.stdout}\nstderr: {out.stderr}"
    return 1
  match Json.parse out.stdout.trimAscii.toString with
  | .error e =>
    IO.eprintln s!"FAIL: invalid JSON from self-check: {e}\nraw: {out.stdout}"
    return 1
  | .ok j =>
    let okFlag := match j.getObjValAs? Bool "ok" with
      | .ok b => b
      | .error _ => false
    let pkgName := match j.getObjValAs? String "packageName" with
      | .ok s => s
      | .error _ => ""
    assertTrue "aspergillus --json check . reports ok=true" okFlag
    assertTrue "aspergillus --json check . reports packageName=aspergillus" (pkgName == "aspergillus")
    IO.println "ALL TESTS PASSED"
    return 0
