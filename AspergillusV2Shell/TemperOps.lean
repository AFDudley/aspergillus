import Lean
import AspergillusV2.Types.Values
import AspergillusV2.Types.Values.Count
import AspergillusV2.KernelEnv
import AspergillusV2.TypeDoctrine
import AspergillusV2.Certificate
import AspergillusV2.SyntaxPatch
import AspergillusV2.ShellSupport
import AspergillusV2Shell.ExternalTool

/-!
  Thin in-process `Lean.Syntax` reprinting, command splicing, and candidate elaboration shell
  (`AspergillusV2Shell.TemperOps`).
  - Zero `leanprover-community/repl`, zero `ExternalTool` / `IO.Process` subprocess calls,
    zero `unsafe`, zero `enableInitializersExecution`, zero `partial`, zero `sorry`,
    zero `!`/`getD`/`panic*`.
  - All pure types and helpers (`ParsedCommand`, `TacticSnapshot`, `ElabCandidateResult`,
    `CommandBoundary`, `GoalClosureState`, `MVarEscapeState`, `ElabStatus`, `ReplayStatus`,
    `BadAxiomUsage`, `parseCommandsLoop`, `applyCommandPatches`, `collectTreeTactics`,
    `sortTacticSnapshots`) live in `AspergillusV2.ShellSupport`; this thin shell executes
    `Lean.importModules`, `Lean.PrettyPrinter`, `Lean.Elab.IO.processCommands`,
    `IO.getNumHeartbeats`, and `Lean.Kernel.Environment.replay` strictly in-process.
-/

namespace AspergillusV2Shell.TemperOps

open Lean
open AspergillusV2.Types.Values
open AspergillusV2.KernelEnv
open AspergillusV2.TypeDoctrine
open AspergillusV2.Certificate
open AspergillusV2.SyntaxPatch
open AspergillusV2.ShellSupport

export AspergillusV2.ShellSupport (
  CommandBoundary
  ParsedCommand
  GoalClosureState
  MVarEscapeState
  TacticSnapshot
  ElabStatus
  ReplayStatus
  BadAxiomUsage
  ElabCandidateResult
  applyCommandPatches
)

/-- Load parent `.olean` modules once from `searchPath` with `loadExts := true` (empty plugin
    array `#[]`, zero subprocess calls) after enabling Lean frontend initializers exclusively
    through `ExternalTool.enableLeanFrontendInitializers` (called only on the `temper` path,
    never on `aspergillus check`). -/
def preloadEnvWithParsers (searchPath : Lean.SearchPath) (imports : Array Lean.Import) :
    IO (Except String Environment) := do
  let prevSearchPath ← Lean.searchPathRef.get
  try
    if !searchPath.isEmpty then
      Lean.searchPathRef.set searchPath
    let effImports := if imports.isEmpty then #[{ module := `Init }] else imports
    ExternalTool.enableLeanFrontendInitializers
    match ← (Lean.importModules effImports {} (loadExts := true)).toBaseIO with
    | .error err =>
      return .error s!"preloadEnvWithParsers: Lean.importModules failed: {err}"
    | .ok env =>
      return .ok env
  finally
    Lean.searchPathRef.set prevSearchPath

/-- Extract `Array Lean.Import` directly from a `.lean` buffer's header via `Lean.Parser.parseHeader`
    and `Lean.Elab.headerToImports`. -/
def parseModuleImports (fileName : String) (src : SourceBytes) :
    IO (Except String (Array Lean.Import)) := do
  let some srcStr := String.fromUTF8? src.raw
    | return .error s!"file '{fileName}' is not valid UTF-8"
  let inputCtx := Lean.Parser.mkInputContext srcStr fileName
  let (hdr, _, hdrMsgs) ←
    match ← (Lean.Parser.parseHeader inputCtx).toBaseIO with
    | .ok r => pure r
    | .error e => return .error s!"Lean.Parser.parseHeader failed on '{fileName}': {e}"
  if hdrMsgs.hasErrors then
    let errs ← hdrMsgs.toList.filterMapM fun msg =>
      if msg.severity == .error then do pure (some (← msg.toString)) else pure none
    return .error s!"header parse error in '{fileName}': {String.intercalate "; " errs}"
  return .ok (Lean.Elab.headerToImports hdr)

/-- Parse a `.lean` source buffer into `(headerSyntax, commands)` with exact original byte spans. -/
def parseCommandsWithSpans (env : Environment) (fileName : String) (src : SourceBytes) :
    IO (Except String (Lean.Syntax × List ParsedCommand)) := do
  let some srcStr := String.fromUTF8? src.raw
    | return .error s!"file '{fileName}' is not valid UTF-8"
  let inputCtx := Lean.Parser.mkInputContext srcStr fileName
  let (hdr, initSt, hdrMsgs) ←
    match ← (Lean.Parser.parseHeader inputCtx).toBaseIO with
    | .ok r => pure r
    | .error e => return .error s!"Lean.Parser.parseHeader failed on '{fileName}': {e}"
  if hdrMsgs.hasErrors then
    let errs ← hdrMsgs.toList.filterMapM fun msg =>
      if msg.severity == .error then do pure (some (← msg.toString)) else pure none
    return .error s!"header parse error in '{fileName}': {String.intercalate "; " errs}"
  return (parseCommandsLoop env inputCtx src initSt []).map (fun cmds => (hdr, cmds))

/-- Reprint a `Lean.Syntax` command in-process via `Lean.PrettyPrinter.parenthesizeCommand`
    and `Lean.PrettyPrinter.formatCommand`. -/
def reprintCommand (env : Environment) (cmd : Lean.Syntax)
    (opts : Lean.Options := {}) (width : Nat := 100) : IO (Except String SourceBytes) := do
  let ctx : Core.Context := {
    fileName := "<temper-reprint>"
    fileMap  := FileMap.ofString ""
    options  := opts
  }
  let state : Core.State := { env := env }
  let action : CoreM String := do
    let stx ← Lean.PrettyPrinter.parenthesizeCommand cmd
    let fmt ← Lean.PrettyPrinter.formatCommand stx
    pure (fmt.pretty width)
  match ← (action.run' ctx state).toBaseIO with
  | .error e =>
    let msg ← e.toMessageData.toString
    return .error s!"reprintCommand failed: {msg}"
  | .ok rendered =>
    match SourceBytes.parse rendered.toUTF8 with
    | .ok sb => return .ok sb
    | .error e => return .error s!"reprintCommand produced invalid buffer: {e}"

/-- Reprint `newCmd` and package it as a `RawSpanPatch` anchored to `target.anchor`. -/
def patchCommandWithSyntax (env : Environment) (target : ParsedCommand) (newCmd : Lean.Syntax)
    (opts : Lean.Options := {}) (width : Nat := 100) : IO (Except String RawSpanPatch) := do
  match ← reprintCommand env newCmd opts width with
  | .error e => return .error e
  | .ok bytes => return .ok { anchor := target.anchor, replacement := bytes }

/-- Check newly declared constants in a kernel-replayed environment for any direct or
    transitively reachable non-standard axiom using `Lean.collectAxioms` (avoids copying
    the entire 100k+ imported `envConstMap` on every candidate probe). -/
def collectBadAxiomsInEnv (rEnv : Environment)
    (newConsts : Std.HashMap Lean.Name Lean.ConstantInfo) : IO (List BadAxiomUsage) := do
  if newConsts.isEmpty then
    return []
  let ctx : Core.Context := { fileName := "<axiom-check>", fileMap := FileMap.ofString "" }
  let mut bad : List BadAxiomUsage := []
  for (nm, ci) in newConsts.toList do
    match ci with
    | .axiomInfo _ =>
      if !isStandardAxiom nm then
        bad := { declName := nm, axiomName := nm } :: bad
    | _ =>
      let act : CoreM (Array Lean.Name) := Lean.collectAxioms nm
      match ← (act.run' ctx { env := rEnv }).toBaseIO with
      | .ok axs =>
        for ax in axs do
          if !isStandardAxiom ax then
            bad := { declName := nm, axiomName := ax } :: bad
      | .error _ =>
        bad := { declName := nm, axiomName := `axiomCheckFailed } :: bad
  return bad.mergeSort fun a b =>
    a.declName.toString < b.declName.toString ||
      (a.declName.toString == b.declName.toString && a.axiomName.toString ≤ b.axiomName.toString)

/-- Elaborate candidate Lean source in-memory against `baseEnv`, optionally extract `InfoTree`
    tactic snapshots, measure deterministic `IO.getNumHeartbeats`, replay all new constants through
    `Lean.Kernel.Environment.replay`, and fail closed on any error, replay rejection, or
    non-standard axiom (`sorryAx`, `Lean.ofReduceBool`, custom axioms). -/
def elaborateCandidate (baseEnv : Environment) (fileName : String) (src : SourceBytes)
    (opts : Lean.Options := {}) (maxHeartbeats : Nat := 200000)
    (collectInfoTrees : Bool := true) : IO ElabCandidateResult := do
  let failClosed (msg : String) (hb : Nat := 0) (postEnv : Environment := baseEnv) :
      ElabCandidateResult := {
    status            := .rejected
    errors            := [NonEmptyText.ofOr "elab error" msg]
    warnings          := []
    heartbeats        := FiniteCount.saturate hb
    tactics           := []
    newConstants      := {}
    nonStandardAxioms := []
    replay            := .clean
    postEnv           := postEnv
  }
  let some srcStr := String.fromUTF8? src.raw
    | return failClosed s!"candidate '{fileName}' is not valid UTF-8"
  let effOpts := opts.set `maxHeartbeats maxHeartbeats
  let inputCtx := Lean.Parser.mkInputContext srcStr fileName
  let (_, initParserSt, hdrMsgs) ←
    match ← (Lean.Parser.parseHeader inputCtx).toBaseIO with
    | .ok r => pure r
    | .error e =>
      return failClosed s!"Lean.Parser.parseHeader failed on '{fileName}': {e}"
  if hdrMsgs.hasErrors then
    let mut hdrErrs : List String := []
    for msg in hdrMsgs.toList do
      if msg.severity == .error then
        hdrErrs := (← msg.toString) :: hdrErrs
    return failClosed s!"header parse error in '{fileName}': {String.intercalate "; " hdrErrs.reverse}"
  let cmdState0 := Elab.Command.mkState baseEnv {} effOpts
  -- Keep `infoState.enabled := true`: Lean 4.35 `Language.Lean.process.parseCmd` unconditionally
  -- indexes `infoSt.trees[0]!` and panics when disabled. `collectInfoTrees` still gates walking.
  let cmdState := cmdState0
  let hb0 ← IO.getNumHeartbeats
  let st ←
    match ← (Elab.IO.processCommands inputCtx initParserSt cmdState).toBaseIO with
    | .ok r => pure r
    | .error e =>
      let hb1 ← IO.getNumHeartbeats
      return failClosed s!"processCommands failed on '{fileName}': {e}" (hb1 - hb0)
  let hb1 ← IO.getNumHeartbeats
  let hbDelta := hb1 - hb0
  let msgs := st.commandState.messages
  let mut errors : List NonEmptyText := []
  let mut warnings : List NonEmptyText := []
  for msg in msgs.toList do
    let txt ← msg.toString
    match msg.severity with
    | .error => errors := NonEmptyText.ofOr "elab error" txt :: errors
    | .warning => warnings := NonEmptyText.ofOr "elab warning" txt :: warnings
    | .information => pure ()
  errors := errors.reverse
  warnings := warnings.reverse
  let tactics : List TacticSnapshot :=
    if collectInfoTrees then
      let tacticsRaw := st.commandState.infoState.trees.foldl (init := ([] : List TacticSnapshot))
        fun acc tree => collectTreeTactics st.commandState.env src.size src.valid tree acc
      sortTacticSnapshots tacticsRaw
    else
      []
  let postEnv := st.commandState.env
  -- Fast path: `processCommands` inserts newly elaborated constants into `map₂`, leaving the
  -- imported `map₁` untouched. Handles both fresh `importModules` (`map₂ = ∅`) and chained
  -- `postEnv_A.setMainModule B` (`map₂ = A`) in O(|new|) without scanning 100k+ imported constants.
  let newConsts : Std.HashMap Lean.Name Lean.ConstantInfo :=
    if postEnv.constants.map₁.size == baseEnv.constants.map₁.size then
      if baseEnv.constants.map₂.isEmpty then
        postEnv.constants.map₂.foldl (init := {}) fun acc nm ci =>
          if baseEnv.constants.map₁.contains nm then acc else acc.insert nm ci
      else
        collectMap2Delta baseEnv.constants.map₂ postEnv.constants.map₂
    else
      collectNewConstants (envConstMap baseEnv) (envConstMap postEnv)
  -- Replay all newly introduced constants independently through the Lean kernel.
  let (replayStatus, badAxioms) ← do
    if newConsts.isEmpty then
      pure (ReplayStatus.clean, ([] : List BadAxiomUsage))
    else
      match ← (Lean.Kernel.Environment.replay newConsts baseEnv.toKernelEnv).toBaseIO with
      | .ok kEnv =>
        let rEnv := Environment.ofKernelEnv kEnv
        let bad ← collectBadAxiomsInEnv rEnv newConsts
        pure (ReplayStatus.clean, bad)
      | .error e =>
        let bad ← collectBadAxiomsInEnv postEnv newConsts
        pure (ReplayStatus.failed (NonEmptyText.ofOr "kernel replay failed" s!"kernel replay failed: {e}"),
          bad)
  let replayOk := match replayStatus with | .clean => true | .failed _ => false
  let status : ElabStatus :=
    if errors.isEmpty && replayOk && badAxioms.isEmpty then .accepted else .rejected
  return {
    status            := status
    errors            := errors
    warnings          := warnings
    heartbeats        := FiniteCount.saturate hbDelta
    tactics           := tactics
    newConstants      := newConsts
    nonStandardAxioms := badAxioms
    replay            := replayStatus
    postEnv           := postEnv
  }

end AspergillusV2Shell.TemperOps
