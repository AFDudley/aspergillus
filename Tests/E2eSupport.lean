import Lean
import AspergillusV2Shell.TestHarness

/-!
  Shared E2E context and helpers for modular `Tests.*` suites.
  All subprocess execution routes through `AspergillusV2Shell.TestHarness.HarnessOps`.
-/

namespace Tests.E2eSupport

open Lean (Json)
open AspergillusV2Shell.TestHarness (CmdResult HarnessOps cloneTemplateDir)

/-- Shared runtime harness context passed into every per-domain `Tests.*` module. -/
structure E2eCtx where
  ops             : HarnessOps
  bin             : System.FilePath
  template        : System.FilePath
  scratch         : System.FilePath
  searchPathMutex : Std.Mutex Unit
  lakeEnv         : Array (String × Option String)

/-- Decoded JSON verdict from `aspergillus --json check <dir>`. -/
structure CheckVerdict where
  exitCode : UInt32
  ok       : Bool
  tags     : List String
  raw      : String

def hasSub (haystack needle : String) : Bool :=
  (haystack.splitOn needle).length > 1

def freshCopy (template dest : System.FilePath) : IO Unit := do
  IO.ofExcept (← cloneTemplateDir template dest)

def writeRelFile (dir rel content : String) : IO Unit := do
  let p := System.FilePath.mk dir / rel
  if let some parent := p.parent then
    IO.FS.createDirAll parent
  IO.FS.writeFile p content

def prependRelFile (dir rel prefixText : String) : IO Unit := do
  let p := System.FilePath.mk dir / rel
  let cur ← IO.FS.readFile p
  IO.FS.writeFile p (prefixText ++ cur)

def runIn (ops : HarnessOps) (dir : System.FilePath) (cmd : String) (args : Array String)
    (extraEnv : Array (String × Option String) := #[]) : IO CmdResult :=
  ops.runCmd (System.FilePath.mk cmd) args dir extraEnv

def mustSucceed (label : String) (r : CmdResult) : IO Unit := do
  if r.exitCode != 0 then
    throw (IO.userError
      s!"{label} failed (exit {r.exitCode})\nstdout:\n{r.stdout}\nstderr:\n{r.stderr}")

def runCheck (ctx : E2eCtx) (dir : System.FilePath) : IO (Except String CheckVerdict) := do
  let r ← ctx.ops.runCmd ctx.bin #["--json", "check", dir.toString] "." ctx.lakeEnv
  let raw := r.stdout.trimAscii.toString
  match Json.parse raw with
  | .error e =>
    return .error s!"invalid check JSON ({e})\nexit={r.exitCode}\nstdout:\n{r.stdout}\nstderr:\n{r.stderr}"
  | .ok j =>
    let ok := match j.getObjValAs? Bool "ok" with | .ok b => b | .error _ => false
    let tags :=
      match j.getObjValAs? (Array String) "violationTags" with
      | .ok arr => arr.toList
      | .error _ => []
    return .ok { exitCode := r.exitCode, ok, tags, raw }

def expectClean (v : CheckVerdict) : Except String Unit :=
  if v.exitCode == 0 && v.ok && v.tags.isEmpty then .ok ()
  else .error s!"expected clean check, got exit={v.exitCode} tags={v.tags}\n{v.raw}"

def mkStrictLakefile (pkgName : String) (defaultTargets : List String)
    (testDriver : String) (exophialEntries : List (String × String))
    (libs : List String) (exes : List (String × String)) : String :=
  let quoted (xs : List String) := ", ".intercalate (xs.map fun s => s!"\"{s}\"")
  let exoLines := exophialEntries.map fun (k, v) => s!"{k} = {v}"
  let libBlocks := libs.map fun l => s!"[[lean_lib]]\nname = \"{l}\""
  let exeBlocks := exes.map fun (n, r) => s!"[[lean_exe]]\nname = \"{n}\"\nroot = \"{r}\""
  let header :=
    s!"name = \"{pkgName}\"\ndefaultTargets = [{quoted defaultTargets}]\n" ++
    s!"testDriver = \"{testDriver}\"\nenableArtifactCache = true\nrestoreAllArtifacts = true"
  let opts :=
    "[leanOptions]\nautoImplicit = false\nrelaxedAutoImplicit = false\nwarningAsError = true"
  let sections :=
    [header, opts] ++
    (if exoLines.isEmpty then [] else ["[exophial]\n" ++ String.intercalate "\n" exoLines]) ++
    libBlocks ++ exeBlocks
  String.intercalate "\n\n" sections ++ "\n"

end Tests.E2eSupport
