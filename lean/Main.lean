/-
JSON-emitting CLI executable (`aspergillus_lean_lint`) for `AspergillusLean`.

Two CLI modes, both emitting a single JSON summary object on stdout:
- Legacy `--config <path|->`, `--module`, `--file`, `--search-path` mode: parses the
  closed JSON configuration once at the boundary, then runs
  `AspergillusLean.TypeDoctrine` over compiled `.olean` modules and/or
  elaborated `.lean` files and `AspergillusLean.DecisionScope` over
  elaborated `InfoTree`s.
- Direct manifest-driven repository mode, `--repo <dir>` / `check --repo
  <dir>` (exo-848): parses `<dir>/lakefile.toml` directly (via `Lake.Toml`,
  itself part of the Lean toolchain distribution, never an external Lake
  dependency), following a local `[[require]] path` wrapper package when
  the root declares no `[[lean_lib]]`; verifies every contributing
  package's `[leanOptions]` strictness floor; structurally classifies each
  local `[[lean_lib]]` as pure-core (a leaf importing no other local
  `[[lean_lib]]`) or wire (importing one) from the real header-import
  graph; and runs the same doctrine + linter pipeline over an auto-derived
  config with zero hardcoded repository names and an empty
  `excludePrefixes`.
-/
import Lean
import Lake.Toml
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

/-- Top-level CLI mode: the original `--config`-driven invocation, or the
direct manifest-driven repository mode (exo-848). -/
inductive CliMode where
  | legacy (req : CliRequest)
  | directRepo (repoDir : String)

/-- Parse the full CLI invocation, recognizing both `aspergillus_lean_lint
--repo <dir>` and `aspergillus_lean_lint check --repo <dir>` as direct
manifest-driven repository mode, and falling back to the original
`--config`-driven `parseCliArgs` form (preserving every existing flag used
by `flake.nix` and the existing fixture probes) for anything else. -/
private def parseCliMode (args : List String) : Except String CliMode :=
  let rest := match args with
    | "check" :: tail => tail
    | other => other
  match rest with
  | ["--repo", dir] => .ok (.directRepo dir)
  | _ => (parseCliArgs args).map .legacy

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

-- ============================================================================
-- 4. Direct lakefile.toml repository mode (exo-848)
-- ============================================================================

/-- One locally-declared `[[lean_lib]]` target: its TOML `name` and the
directory of the `lakefile.toml` package that declared it. -/
structure LocalLeanLib where
  name : String
  pkgDir : System.FilePath
  deriving Inhabited

private def tomlArrayTables (t : Lake.Toml.Table) (key : String) : Array Lake.Toml.Table :=
  match t.find? (Name.mkSimple key) with
  | some (.array _ vs) => vs.filterMap fun v => match v with | .table _ tbl => some tbl | _ => none
  | _ => #[]

private def tomlString? (t : Lake.Toml.Table) (key : String) : Option String :=
  match t.find? (Name.mkSimple key) with
  | some (.string _ s) => some s
  | _ => none

private def tomlTable? (t : Lake.Toml.Table) (key : String) : Option Lake.Toml.Table :=
  match t.find? (Name.mkSimple key) with
  | some (.table _ tbl) => some tbl
  | _ => none

private def tomlBool? (t : Lake.Toml.Table) (key : String) : Option Bool :=
  match t.find? (Name.mkSimple key) with
  | some (.boolean _ b) => some b
  | _ => none

/-- Parse a `lakefile.toml` file's contents directly, with no external Lake
dependency: the TOML table parser ships inside the Lean toolchain's own
`lake` library, the same way `Lean` itself does. -/
private def loadLakefileTable (path : System.FilePath) : IO (Except String Lake.Toml.Table) := do
  if !(← path.pathExists) then
    return .error s!"lakefile.toml not found: {path}"
  let input ← IO.FS.readFile path
  let ictx := Parser.mkInputContext input path.toString
  match (← (Lake.Toml.loadToml ictx).toBaseIO) with
  | .error msgs =>
    let mut lines : List String := []
    for m in msgs.toList do
      lines := lines ++ [← m.toString]
    return .error s!"invalid lakefile.toml {path}: {String.intercalate "; " lines}"
  | .ok t => return .ok t

/-- Whether a `[leanOptions]` table meets the required strictness floor:
`autoImplicit = false`, `relaxedAutoImplicit = false`, `warningAsError = true`,
`linter.unusedVariables = true`, `linter.deprecated = true`. -/
private def leanOptionsStrict (lo : Lake.Toml.Table) : Bool :=
  tomlBool? lo "autoImplicit" == some false &&
  tomlBool? lo "relaxedAutoImplicit" == some false &&
  tomlBool? lo "warningAsError" == some true &&
  ((tomlTable? lo "linter").bind fun lt => tomlBool? lt "unusedVariables") == some true &&
  ((tomlTable? lo "linter").bind fun lt => tomlBool? lt "deprecated") == some true

/-- Every `.lean` file under `dir`, recursively, never descending into a
`.lake` build-output directory. -/
private def collectLeanFiles (dir : System.FilePath) : IO (Array System.FilePath) := do
  if !(← dir.pathExists) then
    return #[]
  let all ← System.FilePath.walkDir dir (enter := fun p => pure (p.fileName != some ".lake"))
  return all.filter fun p => p.extension == some "lean"

/-- Every `.lean` source file belonging to `lib`, by Lake's default
`[[lean_lib]]` layout convention: the root file `<pkgDir>/<name>.lean` and
every file under the directory `<pkgDir>/<name>/`. -/
private def libSourceFiles (lib : LocalLeanLib) : IO (Array System.FilePath) := do
  let rootFile := lib.pkgDir / (lib.name ++ ".lean")
  let mut files := #[]
  if ← rootFile.pathExists then
    files := files.push rootFile
  files := files ++ (← collectLeanFiles (lib.pkgDir / lib.name))
  return files

/-- The modules one `.lean` file's header imports, read via the same cheap
header-only parse `runOnFile` uses -- never a full elaboration. -/
private def fileImportedModules (path : System.FilePath) : IO (Array Name) := do
  let input ← IO.FS.readFile path
  let ictx := Parser.mkInputContext input path.toString
  let (header, _, headerMsgs) ← Parser.parseHeader ictx
  if headerMsgs.hasErrors then
    return #[]
  return (Elab.headerToImports header).map (·.module)

/-- Every module `lib`'s own source files import, across all of them. -/
private def libImportedModules (lib : LocalLeanLib) : IO (Array Name) := do
  let files ← libSourceFiles lib
  let mut mods : Array Name := #[]
  for f in files do
    mods := mods ++ (← fileImportedModules f)
  return mods

/-- Whether `lib` is structurally a LEAF (pure-core) target in the local
`[[lean_lib]]` import DAG: none of its own source files import any OTHER
locally-declared `[[lean_lib]]` target. A `[[lean_lib]]` that imports
another local `[[lean_lib]]` sits at the wire boundary over it. -/
private def isLeafLib (libs : Array LocalLeanLib) (lib : LocalLeanLib) : IO Bool := do
  let imports ← libImportedModules lib
  let others := libs.filter fun o => o.name != lib.name
  return !(others.any fun other =>
    imports.any fun imp => AspergillusLean.TypeDoctrine.matchesPrefix other.name imp)

/-- Resolve the locally-declared `[[lean_lib]]` targets reachable from the
repository rooted at `repoDir`: the root `lakefile.toml`'s own `[[lean_lib]]`
entries, or -- when it declares none -- the `[[lean_lib]]` entries of every
local `[[require]] path = '...'` package it names (a "wrapper" package). -/
private def resolveLocalLibs (repoDir : System.FilePath) (rootTable : Lake.Toml.Table) :
    IO (Except String (Array LocalLeanLib)) := do
  let rootLibs := (tomlArrayTables rootTable "lean_lib").filterMap fun t =>
    (tomlString? t "name").map fun n => ({ name := n, pkgDir := repoDir } : LocalLeanLib)
  if !rootLibs.isEmpty then
    return .ok rootLibs
  let localReqs := (tomlArrayTables rootTable "require").filterMap fun t => tomlString? t "path"
  if localReqs.isEmpty then
    return .error
      "lakefile.toml declares no [[lean_lib]] targets and no local [[require]] path packages to follow"
  let mut libs : Array LocalLeanLib := #[]
  for relPath in localReqs do
    let subDir := repoDir / relPath
    match ← loadLakefileTable (subDir / "lakefile.toml") with
    | .error e => return .error e
    | .ok subTable =>
      let subLibs := (tomlArrayTables subTable "lean_lib").filterMap fun t =>
        (tomlString? t "name").map fun n => ({ name := n, pkgDir := subDir } : LocalLeanLib)
      libs := libs ++ subLibs
  if libs.isEmpty then
    return .error "no [[lean_lib]] targets found in any local [[require]] path package"
  return .ok libs

/-- The distinct package directories (root plus any locally-required
packages) that declared at least one of `libs`, in first-seen order. -/
private def distinctPkgDirs (libs : Array LocalLeanLib) : Array System.FilePath :=
  libs.foldl (init := #[]) fun acc lib =>
    if acc.contains lib.pkgDir then acc else acc.push lib.pkgDir

/-- Run `check-aspergillus-lean`-style direct lakefile.toml repository mode:
parse `<repoDir>/lakefile.toml` (following local `[[require]] path`
wrapper packages when the root declares no `[[lean_lib]]`), verify every
contributing package's `[leanOptions]` strictness floor, structurally
classify each local `[[lean_lib]]` as pure-core (leaf) or wire (imports
another local `[[lean_lib]]`) from the real import graph, and run
`TypeDoctrine` + `DecisionScope` over every declared target with an
auto-derived, zero-hardcoded-name, empty-`excludePrefixes` config. -/
def runDirectRepoMode (repoDir : String) : IO UInt32 := do
  let repoPath := System.FilePath.mk repoDir
  match ← loadLakefileTable (repoPath / "lakefile.toml") with
  | .error msg =>
    emitReport false 0 #[] #[] #[] #[msg]
    return 2
  | .ok rootTable =>
    match ← resolveLocalLibs repoPath rootTable with
    | .error msg =>
      emitReport false 0 #[] #[] #[] #[msg]
      return 2
    | .ok libs =>
      let pkgDirs := distinctPkgDirs libs
      let mut leanOptionErrs : Array String := #[]
      for pkgDir in pkgDirs do
        let lakefilePath := pkgDir / "lakefile.toml"
        match ← loadLakefileTable lakefilePath with
        | .error e => leanOptionErrs := leanOptionErrs.push e
        | .ok t =>
          match tomlTable? t "leanOptions" with
          | none =>
            leanOptionErrs := leanOptionErrs.push s!"{lakefilePath} declares no [leanOptions] table"
          | some lo =>
            if !leanOptionsStrict lo then
              leanOptionErrs := leanOptionErrs.push
                (s!"{lakefilePath} [leanOptions] does not meet the required strictness floor " ++
                 "(autoImplicit=false, relaxedAutoImplicit=false, warningAsError=true, " ++
                 "linter.unusedVariables=true, linter.deprecated=true)")
      if !leanOptionErrs.isEmpty then
        emitReport false 0 #[] #[] #[] leanOptionErrs
        return 2
      let mut pureCoreRules : List PureCoreRule := []
      for lib in libs do
        if ← isLeafLib libs lib then
          pureCoreRules := pureCoreRules ++
            [{ ruleName := s!"{lib.name}_pure_core_direct", targetPrefixes := [lib.name] }]
      let rootPrefixes := (libs.toList.map (·.name)).eraseDups
      let doctrineCfg : DoctrineConfig :=
        { rootPrefixes := rootPrefixes, excludePrefixes := [], pureCoreRules := pureCoreRules }
      let cfg : LintConfig := { doctrine := doctrineCfg, decisionScope := {} }
      let searchPaths := (pkgDirs.map fun d => (d / ".lake" / "build" / "lib" / "lean").toString).toList
      let req : CliRequest :=
        { configJsonPath := "", searchPaths := searchPaths, modules := rootPrefixes, files := [] }
      runLint req cfg

end AspergillusLean.Cli

def main (args : List String) : IO UInt32 := do
  match AspergillusLean.Cli.parseCliMode args with
  | .error msg =>
    AspergillusLean.Cli.emitReport false 0 #[] #[] #[] #[msg]
    return 2
  | .ok (.directRepo repoDir) =>
    AspergillusLean.Cli.runDirectRepoMode repoDir
  | .ok (.legacy req) =>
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
