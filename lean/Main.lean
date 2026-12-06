/-
JSON-emitting CLI executable (`aspergillus_lean_lint`) for `AspergillusLean`.

Parses CLI arguments and the closed JSON configuration once at the boundary,
then runs `AspergillusLean.TypeDoctrine` over compiled `.olean` modules
and/or elaborated `.lean` files and `AspergillusLean.DecisionScope` over
elaborated `InfoTree`s. Emits a single JSON summary object on stdout.
-/
import Lean
import AspergillusLean.TypeDoctrine
import AspergillusLean.DecisionScope

open Lean
open AspergillusLean.TypeDoctrine
open AspergillusLean.DecisionScope

namespace AspergillusLean.Cli

-- ============================================================================
-- 1. Boundary configuration and CLI argument parsing
-- ============================================================================

/-- Complete lint configuration parsed once at the CLI boundary. -/
structure LintConfig where
  doctrine : DoctrineConfig
  decisionScope : DecisionScopeConfig
  deriving Repr, Inhabited

/-- Parsed CLI invocation. -/
structure CliRequest where
  configJsonPath : String
  searchPaths : List String
  modules : List String
  files : List String
  deriving Repr, Inhabited

private def parseStringArray (j : Json) (field : String) (required : Bool := false) :
    Except String (List String) := do
  match j.getObjVal? field with
  | .error _ =>
    if required then .error s!"missing required field '{field}'" else .ok []
  | .ok Json.null =>
    if required then .error s!"required field '{field}' must not be null" else .ok []
  | .ok v =>
    let arr ← v.getArr?
    let mut out : List String := []
    for item in arr do
      let s ← item.getStr?
      let trimmed := s.trimAscii.toString
      if trimmed.isEmpty then
        throw s!"field '{field}' must not contain empty strings"
      out := out ++ [trimmed]
    return out

private def parseOptBool (j : Json) (field : String) (defaultVal : Bool) :
    Except String Bool := do
  match j.getObjVal? field with
  | .error _ => .ok defaultVal
  | .ok Json.null => .ok defaultVal
  | .ok v => v.getBool?

private def parseOptNat (j : Json) (field : String) (defaultVal : Nat) :
    Except String Nat := do
  match j.getObjVal? field with
  | .error _ => .ok defaultVal
  | .ok Json.null => .ok defaultVal
  | .ok (.num n) =>
    if n.exponent == 0 && n.mantissa >= 0 then
      .ok n.mantissa.toNat
    else
      .error s!"field '{field}' must be a non-negative integer"
  | .ok _ => .error s!"field '{field}' must be a non-negative integer"

private def parseLayerRule (j : Json) : Except String LayerRule := do
  let ruleName ← j.getObjValAs? String "ruleName"
  let targetPrefixes ← parseStringArray j "targetPrefixes" (required := true)
  let forbiddenConsts ← parseStringArray j "forbiddenConsts" (required := true)
  let allowedDecls ← parseStringArray j "allowedDecls" (required := false)
  if targetPrefixes.isEmpty then
    throw s!"layerRule '{ruleName}' must declare non-empty 'targetPrefixes'"
  if forbiddenConsts.isEmpty then
    throw s!"layerRule '{ruleName}' must declare non-empty 'forbiddenConsts'"
  return { ruleName, targetPrefixes, forbiddenConsts, allowedDecls }

private def defaultForbiddenPrimitives : List String :=
  ["String", "Nat", "Bool", "Option"]

private def parsePrimitiveFieldRule (j : Json) : Except String PrimitiveFieldRule := do
  let ruleName ← j.getObjValAs? String "ruleName"
  let targetPrefixes ← parseStringArray j "targetPrefixes" (required := true)
  let wirePrefixes ← parseStringArray j "wirePrefixes" (required := false)
  let forbiddenRaw ← parseStringArray j "forbiddenPrimitives" (required := false)
  let forbiddenPrimitives :=
    if forbiddenRaw.isEmpty then defaultForbiddenPrimitives else forbiddenRaw
  if targetPrefixes.isEmpty then
    throw s!"primitiveFieldRule '{ruleName}' must declare non-empty 'targetPrefixes'"
  return { ruleName, targetPrefixes, wirePrefixes, forbiddenPrimitives }

private def parsePureCoreRule (j : Json) : Except String PureCoreRule := do
  let ruleName ← j.getObjValAs? String "ruleName"
  let targetPrefixes ← parseStringArray j "targetPrefixes" (required := true)
  let allowedPrefixes ← parseStringArray j "allowedPrefixes" (required := false)
  let forbiddenImpureConsts ← parseStringArray j "forbiddenImpureConsts" (required := false)
  if targetPrefixes.isEmpty then
    throw s!"pureCoreRule '{ruleName}' must declare non-empty 'targetPrefixes'"
  return { ruleName, targetPrefixes, allowedPrefixes, forbiddenImpureConsts }

private def parseDeadDeclRule (j : Json) : Except String DeadDeclRule := do
  let ruleName ← j.getObjValAs? String "ruleName"
  let targetPrefixes ← parseStringArray j "targetPrefixes" (required := true)
  let allowedPrefixes ← parseStringArray j "allowedPrefixes" (required := false)
  let entryDecls ← parseStringArray j "entryDecls" (required := true)
  if targetPrefixes.isEmpty then
    throw s!"deadDeclRule '{ruleName}' must declare non-empty 'targetPrefixes'"
  if entryDecls.isEmpty then
    throw s!"deadDeclRule '{ruleName}' must declare non-empty 'entryDecls'"
  return { ruleName, targetPrefixes, allowedPrefixes, entryDecls }

private def parseCloneRule (j : Json) : Except String CloneRule := do
  let ruleName ← j.getObjValAs? String "ruleName"
  let targetPrefixes ← parseStringArray j "targetPrefixes" (required := true)
  let allowedPrefixes ← parseStringArray j "allowedPrefixes" (required := false)
  if targetPrefixes.isEmpty then
    throw s!"cloneRule '{ruleName}' must declare non-empty 'targetPrefixes'"
  return { ruleName, targetPrefixes, allowedPrefixes }

private def parseDoctrineConfig (j : Json) : Except String DoctrineConfig := do
  let rootPrefixes ← parseStringArray j "rootPrefixes" (required := true)
  if rootPrefixes.isEmpty then
    throw "doctrine.rootPrefixes must be non-empty (repo-agnostic scoping requires explicit rootPrefixes)"
  let excludePrefixes ← parseStringArray j "excludePrefixes" (required := false)
  let reachableStateProjections ← parseStringArray j "reachableStateProjections" (required := false)
  let layerRules ← match j.getObjVal? "layerRules" with
    | .error _ => .ok []
    | .ok Json.null => .ok []
    | .ok v => do
      let arr ← v.getArr?
      let mut rules : List LayerRule := []
      for item in arr do
        rules := rules ++ [← parseLayerRule item]
      .ok rules
  let primitiveFieldRules ← match j.getObjVal? "primitiveFieldRules" with
    | .error _ => .ok []
    | .ok Json.null => .ok []
    | .ok v => do
      let arr ← v.getArr?
      let mut rules : List PrimitiveFieldRule := []
      for item in arr do
        rules := rules ++ [← parsePrimitiveFieldRule item]
      .ok rules
  let pureCoreRules ← match j.getObjVal? "pureCoreRules" with
    | .error _ => .ok []
    | .ok Json.null => .ok []
    | .ok v => do
      let arr ← v.getArr?
      let mut rules : List PureCoreRule := []
      for item in arr do
        rules := rules ++ [← parsePureCoreRule item]
      .ok rules
  let deadDeclRules ← match j.getObjVal? "deadDeclRules" with
    | .error _ => .ok []
    | .ok Json.null => .ok []
    | .ok v => do
      let arr ← v.getArr?
      let mut rules : List DeadDeclRule := []
      for item in arr do
        rules := rules ++ [← parseDeadDeclRule item]
      .ok rules
  let cloneRules ← match j.getObjVal? "cloneRules" with
    | .error _ => .ok []
    | .ok Json.null => .ok []
    | .ok v => do
      let arr ← v.getArr?
      let mut rules : List CloneRule := []
      for item in arr do
        rules := rules ++ [← parseCloneRule item]
      .ok rules
  return {
    rootPrefixes, excludePrefixes, reachableStateProjections, layerRules, primitiveFieldRules,
    pureCoreRules, deadDeclRules, cloneRules
  }

private def parseDecisionScopeConfig (j : Json) : Except String DecisionScopeConfig := do
  let enabled ← parseOptBool j "enabled" true
  let dump ← parseOptBool j "dump" false
  let maxOmegaHyps ← parseOptNat j "maxOmegaHyps" 13
  let maxDecideSize ← parseOptNat j "maxDecideSize" 300
  return { enabled, dump, maxOmegaHyps, maxDecideSize }

/-- Parse `LintConfig` once from raw JSON text. -/
def parseLintConfig (raw : String) : Except String LintConfig := do
  let j ← Json.parse raw
  let doctrineJson ← j.getObjVal? "doctrine"
  let doctrine ← parseDoctrineConfig doctrineJson
  let decisionScope ← match j.getObjVal? "decisionScope" with
    | .error _ => .ok {}
    | .ok Json.null => .ok {}
    | .ok dsJson => parseDecisionScopeConfig dsJson
  return { doctrine, decisionScope }

private def parseCliArgs (args : List String) : Except String CliRequest := do
  let rest := match args with
    | "check" :: tail => tail
    | other => other
  let rec loop
      (xs : List String)
      (cfg : Option String)
      (sps : List String)
      (mods : List String)
      (files : List String) : Except String CliRequest :=
    match xs with
    | [] =>
      match cfg with
      | none => .error "missing required --config <path|->"
      | some c =>
        if mods.isEmpty && files.isEmpty then
          .error "at least one --module or --file must be specified"
        else
          .ok { configJsonPath := c, searchPaths := sps, modules := mods, files := files }
    | "--config" :: p :: tail => loop tail (some p) sps mods files
    | "--search-path" :: p :: tail => loop tail cfg (sps ++ [p]) mods files
    | "--module" :: m :: tail => loop tail cfg sps (mods ++ [m]) files
    | "--file" :: f :: tail => loop tail cfg sps mods (files ++ [f])
    | flag :: _ => .error s!"unknown or incomplete CLI argument '{flag}'"
  loop rest none [] [] []

-- ============================================================================
-- 2. JSON serialization
-- ============================================================================

private def doctrineFindingToJson (f : DoctrineFinding) : Json :=
  Json.mkObj [
    ("kind", Json.str f.kind.toWire),
    ("declaration", Json.str f.declaration.toString),
    ("module", match f.moduleName with
      | some m => Json.str m.toString
      | none => Json.null),
    ("detail", Json.str f.detail),
    ("related", Json.arr (f.related.map Json.str).toArray)
  ]

private def decisionFindingToJson (f : DecisionScopeFinding) : Json :=
  let extra := match f.kind with
    | .omegaHyps n cap => [("metric", Json.num n), ("limit", Json.num cap)]
    | .decideFreeVars n => [("fvar_count", Json.num n)]
    | .decideSize sz cap => [("metric", Json.num sz), ("limit", Json.num cap)]
    | .decideKernel => []
    | .nativeDecide => []
  Json.mkObj ([
    ("kind", Json.str f.kind.toWire),
    ("declaration", Json.str f.declaration.toString),
    ("tactic", Json.str f.tactic),
    ("detail", Json.str f.detail),
    ("line", match f.line with | some l => Json.num l | none => Json.null),
    ("column", match f.column with | some c => Json.num c | none => Json.null)
  ] ++ extra)

private def decisionObservationToJson (o : DecisionScopeObservation) : Json :=
  Json.mkObj [
    ("declaration", Json.str o.declaration.toString),
    ("tactic", Json.str o.tactic),
    ("metric_name", Json.str o.metricName),
    ("metric_value", Json.num o.metricValue),
    ("has_fvar", Json.bool o.hasFVar),
    ("is_kernel", Json.bool o.isKernel),
    ("is_native", Json.bool o.isNative),
    ("line", match o.line with | some l => Json.num l | none => Json.null),
    ("column", match o.column with | some c => Json.num c | none => Json.null)
  ]

private def emitReport
    (okFlag : Bool)
    (checkedDecls : Nat)
    (tdFindings : Array DoctrineFinding)
    (dsFindings : Array DecisionScopeFinding)
    (dsObs : Array DecisionScopeObservation)
    (errors : Array String) : IO Unit := do
  let obj := Json.mkObj [
    ("ok", Json.bool okFlag),
    ("checked_declarations", Json.num checkedDecls),
    ("type_doctrine_findings", Json.arr (tdFindings.map doctrineFindingToJson)),
    ("decision_scope_findings", Json.arr (dsFindings.map decisionFindingToJson)),
    ("decision_scope_observations", Json.arr (dsObs.map decisionObservationToJson)),
    ("errors", Json.arr (errors.map Json.str))
  ]
  IO.println (Json.compress obj)

-- ============================================================================
-- 3. Execution over compiled modules and elaborated source files
-- ============================================================================

private unsafe def enableInitImpl : IO Unit :=
  Lean.enableInitializersExecution

@[implemented_by enableInitImpl]
private opaque enableInitSafe : IO Unit

private def runOnFile
    (cfg : LintConfig)
    (filePath : String) :
    IO (Except String (Nat × Array DoctrineFinding × Array DecisionScopeFinding × Array DecisionScopeObservation)) := do
  let path := System.FilePath.mk filePath
  unless ← path.pathExists do
    return .error s!"source file not found: {filePath}"
  let input ← IO.FS.readFile path
  let inputCtx := Parser.mkInputContext input filePath
  let (header, parserState, headerMsgs) ← Parser.parseHeader inputCtx
  if headerMsgs.hasErrors then
    let mut errStrs : List String := []
    for msg in headerMsgs.toList do
      if msg.severity == .error then
        errStrs := errStrs ++ [← msg.toString]
    return .error s!"header parse error in {filePath}: {String.intercalate "; " errStrs}"
  let imports := Elab.headerToImports header
  enableInitSafe
  let env ←
    try
      importModules imports {} (loadExts := true)
    catch e =>
      return .error s!"failed to import dependencies for {filePath}: {e}"
  let opts : Options :=
    let o := linter.decisionScope.set {} cfg.decisionScope.enabled
    let o := linter.decisionScope.dump.set o cfg.decisionScope.dump
    let o := linter.decisionScope.maxOmegaHyps.set o cfg.decisionScope.maxOmegaHyps
    linter.decisionScope.maxDecideSize.set o cfg.decisionScope.maxDecideSize
  let cmdState0 := Elab.Command.mkState env headerMsgs opts
  let st ← Elab.IO.processCommands inputCtx parserState cmdState0
  let mut elabErrors : List String := []
  for msg in st.commandState.messages.toList do
    if msg.severity == .error then
      elabErrors := elabErrors ++ [← msg.toString]
  if !elabErrors.isEmpty then
    return .error s!"elaboration failed for {filePath}: {String.intercalate "; " elabErrors}"
  let tdVerdict ← runCheckEnvironment cfg.doctrine st.commandState.env
  let dsVerdict ←
    analyzeInfoTrees cfg.decisionScope st.commandState.infoState.trees.toArray (some inputCtx.fileMap)
  return .ok (tdVerdict.checkedDeclarations, tdVerdict.findings, dsVerdict.findings, dsVerdict.observations)

private def runLint (req : CliRequest) (cfg : LintConfig) : IO UInt32 := do
  let sysroot ← Lean.findSysroot
  Lean.initSearchPath sysroot (req.searchPaths.map System.FilePath.mk)
  enableInitSafe

  let mut totalChecked : Nat := 0
  let mut tdFindings : Array DoctrineFinding := #[]
  let mut dsFindings : Array DecisionScopeFinding := #[]
  let mut dsObs : Array DecisionScopeObservation := #[]
  let mut errors : Array String := #[]

  if !req.modules.isEmpty then
    let imports := req.modules.toArray.map (fun m => ({ module := m.toName } : Import))
    try
      let env ← Lean.importModules imports {}
      let tdVerdict ← runCheckEnvironment cfg.doctrine env
      totalChecked := totalChecked + tdVerdict.checkedDeclarations
      tdFindings := tdFindings ++ tdVerdict.findings
    catch e =>
      errors := errors.push s!"failed to import modules {req.modules}: {e}"

  for f in req.files do
    match ← runOnFile cfg f with
    | .error msg => errors := errors.push msg
    | .ok (checked, td, ds, obs) =>
      totalChecked := totalChecked + checked
      tdFindings := tdFindings ++ td
      dsFindings := dsFindings ++ ds
      dsObs := dsObs ++ obs

  let okFlag := errors.isEmpty && tdFindings.isEmpty && dsFindings.isEmpty
  emitReport okFlag totalChecked tdFindings dsFindings dsObs errors
  if !errors.isEmpty then
    return 2
  else if !tdFindings.isEmpty || !dsFindings.isEmpty then
    return 1
  else
    return 0

end AspergillusLean.Cli

def main (args : List String) : IO UInt32 := do
  match AspergillusLean.Cli.parseCliArgs args with
  | .error msg =>
    AspergillusLean.Cli.emitReport false 0 #[] #[] #[] #[msg]
    return 2
  | .ok req =>
    let rawCfg ←
      if req.configJsonPath == "-" then
        (← IO.getStdin).readToEnd
      else
        let p := System.FilePath.mk req.configJsonPath
        if !(← p.pathExists) then
          AspergillusLean.Cli.emitReport false 0 #[] #[] #[] #[s!"config file not found: {req.configJsonPath}"]
          return 2
        IO.FS.readFile p
    match AspergillusLean.Cli.parseLintConfig rawCfg with
    | .error msg =>
      AspergillusLean.Cli.emitReport false 0 #[] #[] #[] #[s!"invalid lint config: {msg}"]
      return 2
    | .ok cfg =>
      AspergillusLean.Cli.runLint req cfg
