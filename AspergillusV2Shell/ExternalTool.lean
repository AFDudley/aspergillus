import Lean
import Lean.Data.Json
import AspergillusV2.Types.Values
import AspergillusV2.Types.Domain
import AspergillusV2.ShellSupport

/-!
  Single authorized subprocess adapter confined strictly to `AspergillusV2Shell.ExternalTool`.
  - Provides `probePath` via `symlinkMetadata.toBaseIO` returning closed `FileProbe` (zero `pathExists`).
  - Parses `~/.exophial/host.json` eagerly via `Lean.FromJson` into closed `HostConfig`.
  - Enforces an explicit closed `ExitPolicy` on every `runTool` call.
  - Confines ALL subprocess spawns (`IO.Process.output`) exclusively inside this module.
  - Scrubs `GIT_*` redirection environment variables unconditionally on every `.git` invocation.
  - Scrubs the ambient `LEAN_PATH` on every `.lake` invocation, so a caller's environment can never
    redirect `lake` (or the search path derived from it) to shadow `.olean` files.
-/

namespace AspergillusV2Shell.ExternalTool

open Lean (Json FromJson)
open AspergillusV2.Types.Values
open AspergillusV2.Types.Domain
open AspergillusV2.ShellSupport

/-- Classify a filesystem path via `lstat` (`symlinkMetadata.toBaseIO`):
    returns `.ok .absent` strictly on `ENOENT` (`.noFileOrDirectory`), failing closed on
    permission or I/O errors (`EACCES`, `ENOTDIR`, etc.). -/
def probePath (p : System.FilePath) : IO (Except String FileProbe) := do
  match ← p.symlinkMetadata.toBaseIO with
  | .error (.noFileOrDirectory ..) => return .ok .absent
  | .error e => return .error s!"cannot stat {p}: {e}"
  | .ok md =>
    match md.type with
    | .file    => return .ok .regularFile
    | .dir     => return .ok .directory
    | .symlink => return .ok .symlink
    | .other   => return .ok .other

/-- Closed outcome for `ExitPolicy.probeExitStatus`, forcing callers to match BOTH arms. -/
inductive ProbedToolOutput where
  | exitedZero    (stdout : String) (stderr : String)
  | exitedNonZero (exitCode : UInt32) (stdout : String) (stderr : String)
  deriving Repr, BEq

/-- Explicit closed exit-code and stderr policy required on every `runTool` call. -/
inductive ExitPolicy where
  | requireZero
  | requireZeroAndEmptyStderr
  | requireCodeAndEmptyStderr (expectedCode : UInt32)
  | probeExitStatus
  deriving Repr, BEq

def ExitPolicy.Result : ExitPolicy → Type
  | .requireZero                 => String × String
  | .requireZeroAndEmptyStderr   => String
  | .requireCodeAndEmptyStderr _ => String
  | .probeExitStatus             => ProbedToolOutput

/-- Closed host tool-override configuration parsed eagerly from `~/.exophial/host.json`. -/
structure HostConfig where
  ape        : Option NonEmptyText := none
  konclude   : Option NonEmptyText := none
  pantograph : Option NonEmptyText := none
  git        : Option NonEmptyText := none
  lake       : Option NonEmptyText := none
  curl       : Option NonEmptyText := none
  podman     : Option NonEmptyText := none
  deriving Repr, BEq

private def parseToolOverrideValue (key : String) (val : Json) : Except String NonEmptyText := do
  let raw ← match val.getStr? with
    | .ok s => pure s
    | .error _ => throw s!"host.json key '{key}' must be a non-empty file path string"
  let trimmed := raw.trimAscii.toString
  match NonEmptyText.parse trimmed with
  | .ok ne => pure ne
  | .error _ => throw s!"host.json key '{key}' cannot be empty"

instance : FromJson HostConfig where
  fromJson?
    | .obj obj =>
      obj.toList.foldlM (init := ({} : HostConfig)) fun cfg (key, val) =>
        match key with
        | "ape"        => do pure { cfg with ape        := some (← parseToolOverrideValue key val) }
        | "konclude"   => do pure { cfg with konclude   := some (← parseToolOverrideValue key val) }
        | "pantograph" => do pure { cfg with pantograph := some (← parseToolOverrideValue key val) }
        | "git"        => do pure { cfg with git        := some (← parseToolOverrideValue key val) }
        | "lake"       => do pure { cfg with lake       := some (← parseToolOverrideValue key val) }
        | "curl"       => do pure { cfg with curl       := some (← parseToolOverrideValue key val) }
        | "podman"     => do pure { cfg with podman     := some (← parseToolOverrideValue key val) }
        -- Valid `exophial5` shared `~/.exophial/host.json` keys (closed schema, non-tool keys ignored by standalone aspergillus).
        | "agy" | "claude" | "workerEnv" | "leanCache" | "lakePackages"
        | "oracleEndpoint" | "redTeamEndpoints" | "maxWorkerSlots" | "replayMemoryLimit"
        | "redTeamParallelism" | "containerLeanThreads" | "proposerBudgetMs"
        | "proposerBudgetTokens" | "repos" => pure cfg
        | _            => throw s!"unknown key '{key}' in host.json"
    | _ => throw "host.json must contain a JSON object at top level"

private inductive ExecFileStatus where
  | executable
  | notFoundOrNotFile
  | notExecutable
  deriving Repr, BEq

private inductive FindExecResult where
  | found (path : String)
  | notFound (pathUnset : Bool)
  deriving Repr, BEq

private def checkExecutableFile (p : System.FilePath) : IO (Except String ExecFileStatus) := do
  match ← p.metadata.toBaseIO with
  | .error (.noFileOrDirectory ..) | .error (.inappropriateType ..) =>
    return .ok .notFoundOrNotFile
  | .error e =>
    return .error s!"cannot stat {p}: {e}"
  | .ok md =>
    if md.type != .file then
      return .ok .notFoundOrNotFile
    try
      let out ← IO.Process.output {
        cmd  := "/bin/sh"
        args := #["-c", "test -f \"$1\" && test -x \"$1\"", "aspergillus-exec-check", p.toString]
      }
      if out.exitCode == 0 then
        return .ok .executable
      else if out.exitCode == 1 then
        return .ok .notExecutable
      else
        return .error s!"failed checking execute permission for {p} (exit {out.exitCode}): {out.stderr}"
    catch e =>
      return .error s!"failed spawning /bin/sh to check execute permission for {p}: {e}"

private def readValidatedHome : IO (Except String String) := do
  match ← IO.getEnv "HOME" with
  | none => return .error "HOME environment variable is unset"
  | some h =>
    let trimmed := h.trimAscii.toString
    if trimmed.isEmpty then
      return .error "HOME environment variable is empty"
    else if !trimmed.startsWith "/" then
      return .error s!"HOME environment variable must be an absolute path: {trimmed}"
    else
      return .ok trimmed

def readHostConfig (home : String) : IO (Except String HostConfig) := do
  let hostCfg := System.FilePath.mk home / ".exophial" / "host.json"
  match ← probePath hostCfg with
  | .error e => return .error e
  | .ok .absent => return .ok {}
  | .ok .directory => return .error s!"{hostCfg} is a directory (expected JSON file)"
  | .ok .other => return .error s!"{hostCfg} is not a regular file"
  | .ok .regularFile | .ok .symlink =>
    let txt ←
      try
        let s ← IO.FS.readFile hostCfg
        pure (Except.ok s)
      catch e =>
        pure (Except.error s!"cannot read {hostCfg}: {e}")
    match txt with
    | .error e => return .error e
    | .ok content =>
      match Json.parse content with
      | .error e => return .error s!"malformed JSON in {hostCfg}: {e}"
      | .ok j =>
        match (FromJson.fromJson? j : Except String HostConfig) with
        | .error e => return .error s!"invalid {hostCfg}: {e}"
        | .ok cfg => return .ok cfg

private def canonicalizeExecPath (p : String) : IO (Except String String) := do
  try
    let rp ← IO.FS.realPath (System.FilePath.mk p)
    return .ok rp.toString
  catch e =>
    return .error s!"cannot canonicalize executable path '{p}': {e}"

private def findExecutable (candidates : List String) : IO (Except String FindExecResult) := do
  let pathEnv? ← IO.getEnv "PATH"
  let (pathUnset, pathDirs) : (Bool × List String) :=
    match pathEnv? with
    | none => (true, [])
    | some pathEnv => (false, (pathEnv.splitOn ":").filter (fun d => !d.isEmpty))
  for c in candidates do
    if c.contains '/' then
      match ← checkExecutableFile c with
      | .error e => return .error e
      | .ok .executable =>
        match ← canonicalizeExecPath c with
        | .ok canon => return .ok (.found canon)
        | .error e  => return .error e
      | .ok .notExecutable =>
        return .error s!"standard install path '{c}' exists as a regular file but is not executable (fail-closed; no PATH fallback)"
      | .ok .notFoundOrNotFile => pure ()
    else
      for dir in pathDirs do
        let full := System.FilePath.mk dir / c
        match ← checkExecutableFile full with
        | .error e => return .error e
        | .ok .executable =>
          match ← canonicalizeExecPath full.toString with
          | .ok canon => return .ok (.found canon)
          | .error e  => return .error e
        | .ok .notFoundOrNotFile | .ok .notExecutable => pure ()
  return .ok (.notFound pathUnset)

private def resolveConfiguredOrDefault (configured? : Option NonEmptyText) (toolLabel : String) (defaults : List String) :
    IO (Except String String) := do
  match configured? with
  | some configuredPath =>
    match ← checkExecutableFile configuredPath.raw with
    | .error e => return .error e
    | .ok .executable => canonicalizeExecPath configuredPath.raw
    | .ok .notExecutable =>
      return .error s!"configured {toolLabel} path in ~/.exophial/host.json is not executable: {configuredPath.raw} (fail-closed; no fallback)"
    | .ok .notFoundOrNotFile =>
      return .error s!"configured {toolLabel} path in ~/.exophial/host.json does not exist or is not a regular file: {configuredPath.raw} (fail-closed; no fallback)"
  | none =>
    match ← findExecutable defaults with
    | .error e => return .error e
    | .ok (.found p) => return .ok p
    | .ok (.notFound true) =>
      return .error s!"required {toolLabel} not found (PATH environment variable is unset and no standard install path matched; fail-closed)"
    | .ok (.notFound false) =>
      return .error s!"required {toolLabel} not found on PATH or standard install path (fail-closed)"

def resolveToolPath (tool : ExternalTool) : IO (Except String String) := do
  match tool with
  | .aspergillusSelf =>
    try
      let p ← IO.appPath
      canonicalizeExecPath p.toString
    catch e =>
      return .error s!"cannot resolve ExternalTool.aspergillusSelf via IO.appPath: {e}"
  | .git | .lake | .pantograph =>
    let home ← match ← readValidatedHome with
      | .ok h => pure h
      | .error e => return .error e
    let cfg ← match ← readHostConfig home with
      | .ok c => pure c
      | .error e => return .error e
    match tool with
    | .git =>
      resolveConfiguredOrDefault cfg.git "ExternalTool.git (`git`)" ["git"]
    | .lake =>
      resolveConfiguredOrDefault cfg.lake "ExternalTool.lake (`lake`)"
        ["lake", s!"{home}/.elan/bin/lake"]
    | .pantograph =>
      resolveConfiguredOrDefault cfg.pantograph "ExternalTool.pantograph (`pantograph`)" ["pantograph"]
    | .aspergillusSelf =>
      try
        let p ← IO.appPath
        canonicalizeExecPath p.toString
      catch e =>
        return .error s!"cannot resolve ExternalTool.aspergillusSelf via IO.appPath: {e}"

private def applyExitPolicy (policy : ExitPolicy) (out : IO.Process.Output) : Except String policy.Result :=
  match policy with
  | .requireZero =>
    if out.exitCode != 0 then
      .error s!"process exited {out.exitCode}: {(out.stderr ++ "\n" ++ out.stdout).trimAscii.toString}"
    else
      .ok (out.stdout, out.stderr)
  | .requireZeroAndEmptyStderr =>
    if out.exitCode != 0 then
      .error s!"process failed (exit {out.exitCode}): {out.stderr.trimAscii.toString}"
    else if !out.stderr.trimAscii.isEmpty then
      .error s!"emitted unexpected stderr on exit 0: {out.stderr.trimAscii.toString}"
    else
      .ok out.stdout
  | .requireCodeAndEmptyStderr expected =>
    if out.exitCode != expected || !out.stderr.trimAscii.isEmpty then
      .error s!"unexpected exit {out.exitCode} (expected {expected} with empty stderr): {out.stderr.trimAscii.toString}"
    else
      .ok out.stdout
  | .probeExitStatus =>
    if out.exitCode == 0 then
      .ok (.exitedZero out.stdout out.stderr)
    else
      .ok (.exitedNonZero out.exitCode out.stdout out.stderr)

/-- Enumerate environment variable names currently set in `/proc/self/environ` matching any
    prefix in `prefixes` or exact name in `exact` (fail-closed on read error). -/
private def listMatchingEnvNames (prefixes exact : List String) : IO (Except String (Array String)) := do
  let raw ←
    try
      let bs ← IO.FS.readBinFile "/proc/self/environ"
      pure (Except.ok bs)
    catch e =>
      pure (Except.error s!"cannot read /proc/self/environ to scrub ambient environment: {e}")
  match raw with
  | .error e => return .error e
  | .ok bs =>
    let mut names : Array String := #[]
    let mut start : Nat := 0
    for i in [:bs.size] do
      if bs[i]? == some 0 then
        if start < i then
          if let some entry := String.fromUTF8? (bs.extract start i) then
            match entry.splitOn "=" with
            | key :: _ =>
              if !key.isEmpty && (exact.contains key || prefixes.any (key.startsWith ·)) then
                names := names.push key
            | [] => pure ()
        start := i + 1
    return .ok names

def runTool (tool : ExternalTool) (args : Array String) (policy : ExitPolicy)
    (cwd : Option System.FilePath := none)
    (extraEnv : Array (String × Option String) := #[]) : IO (Except String policy.Result) := do
  match ← resolveToolPath tool with
  | .error e => return .error e
  | .ok bin =>
    let dynamicScrub ←
      match tool with
      | .git => listMatchingEnvNames ["GIT_"] []
      | .lake | .aspergillusSelf => listMatchingEnvNames ["LEAN_", "LAKE_", "ELAN_"] ["LEAN", "LAKE", "ELAN"]
      | .pantograph => pure (.ok #[])
    let dynVars ← match dynamicScrub with
      | .error e => return .error e
      | .ok ks => pure (ks.map fun k => (k, (none : Option String)))
    let finalArgs : Array String :=
      match tool with
      | .git => gitSafeArgs ++ args
      | .lake | .pantograph | .aspergillusSelf => args
    let envOverrides : Array (String × Option String) :=
      match tool with
      | .git => gitScrubEnv ++ dynVars ++ (extraEnv.filter fun (k, _) => !k.startsWith "GIT_") ++ gitIsolatedConfigEnv
      | .lake | .aspergillusSelf => lakeStaticScrubEnv ++ dynVars ++ extraEnv
      | .pantograph => extraEnv
    let rawOut ←
      try
        let out ← IO.Process.output { cmd := bin, args := finalArgs, cwd := cwd, env := envOverrides }
        pure (Except.ok out)
      catch e =>
        pure (Except.error s!"failed executing {bin}: {e}")
    match rawOut with
    | .error e => return .error e
    | .ok out => return applyExitPolicy policy out

def findLeanSysroot (cwd : Option System.FilePath := none) : IO (Except String System.FilePath) := do
  match ← runTool .lake #["--offline", "env", "printenv", "LEAN_SYSROOT"] .requireZero cwd with
  | .error e => return .error s!"failed resolving LEAN_SYSROOT via lake: {e}"
  | .ok (stdout, _) =>
    let trimmed := stdout.trimAscii.toString
    if trimmed.isEmpty then
      return .error "lake env printenv LEAN_SYSROOT returned empty path"
    else
      return .ok (System.FilePath.mk trimmed)

/-- The Lean `.olean` search path of the Lake workspace at `cwd`, as Lake itself derives it from the
    package configuration (`lake --offline env printenv LEAN_PATH`) with all ambient
    `LEAN_*`/`LAKE_*`/`ELAN_*` variables scrubbed. -/
def findLeanSearchPath (cwd : Option System.FilePath := none) : IO (Except String System.SearchPath) := do
  match ← runTool .lake #["--offline", "env", "printenv", "LEAN_PATH"] .requireZero cwd with
  | .error e => return .error s!"failed resolving LEAN_PATH via lake: {e}"
  | .ok (stdout, _) => return .ok (System.SearchPath.parse stdout.trimAscii.toString)

/-- The Lean `.lean` source search path of the Lake workspace at `cwd`, as Lake itself derives it
    (`lake --offline env printenv LEAN_SRC_PATH`) with all ambient `LEAN_*`/`LAKE_*`/`ELAN_*`
    variables scrubbed. -/
def findLeanSrcPath (cwd : Option System.FilePath := none) : IO (Except String System.SearchPath) := do
  match ← runTool .lake #["--offline", "env", "printenv", "LEAN_SRC_PATH"] .requireZero cwd with
  | .error e => return .error s!"failed resolving LEAN_SRC_PATH via lake: {e}"
  | .ok (stdout, _) => return .ok (System.SearchPath.parse stdout.trimAscii.toString)

/-- Resolve a Lean sysroot containing `lib/lean/Lean.olean` for in-process full-syntax parsing
    (`aspergillus budget`), ignoring ambient `LEAN_SYSROOT`: first checks the prefix of the
    resolved canonical `lake` binary (zero subprocesses for direct Nix/toolchain installs), then
    falls back to env-scrubbed `findLeanSysroot none`, failing closed if `Lean.olean` is absent. -/
def resolveLeanParserSysroot : IO (Except String System.FilePath) := do
  let hasLeanOlean (sr : System.FilePath) : IO Bool := do
    match ← probePath (sr / "lib" / "lean" / "Lean.olean") with
    | .ok .regularFile => pure true
    | .ok .symlink =>
      match ← (sr / "lib" / "lean" / "Lean.olean").metadata.toBaseIO with
      | .ok md => pure (md.type == .file)
      | .error _ => pure false
    | _ => pure false
  match ← resolveToolPath .lake with
  | .ok lakeStr =>
    let canonLake := System.FilePath.mk lakeStr
    match canonLake.fileName, canonLake.parent with
    | some "lake", some binDir =>
      if binDir.fileName == some "bin" then
        if let some prefixDir := binDir.parent then
          if ← hasLeanOlean prefixDir then
            return .ok prefixDir
    | _, _ => pure ()
  | .error _ => pure ()
  match ← findLeanSysroot none with
  | .ok p =>
    if ← hasLeanOlean p then
      return .ok p
    else
      return .error s!"resolved Lean sysroot '{p}' is missing lib/lean/Lean.olean"
  | .error e =>
    return .error s!"cannot locate Lean sysroot with lib/lean/Lean.olean: {e}"

/-- Enable Lean frontend initializer execution strictly for in-process `loadExts := true`
    elaboration (`AspergillusV2Shell.TemperOps`). Confined to `authorizedToolModules`
    (`INV-ARCH-05`) with zero other unsafe constants. -/
def enableLeanFrontendInitializers : IO Unit := do
  unsafe Lean.enableInitializersExecution

end AspergillusV2Shell.ExternalTool
