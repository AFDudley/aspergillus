import AspergillusV2.Types.NonEmpty
import AspergillusV2.Types.Values
import AspergillusV2.Types.Values.Count
import AspergillusV2.CstBudget
import AspergillusV2.WorkspaceLayout

/-!
  Derived CLI surface (`AspergillusV2.Cli`, `INV-CONTRACT-01`, `INV-ARCH-07`).
  - One closed token table (`allSubcommands`, `allGlobalFlags`) is the single source of truth for
    both `helpText` and `parseArgs`; kernel completeness proofs sit beside each enum.
  - `parseArgs` is total and pure; unknown leading tokens are proved refused
    (`cli_unknown_leading_token_refused`, quantified over `allKnownLeadingTokens`,
    `docs/writing-proofs.md` §3.2).
  - Zero `IO`, zero `Lean.Json`; no raw primitive in any `structure`/`inductive` field.
-/

namespace AspergillusV2.Cli

open AspergillusV2.Types
open AspergillusV2.Types.Values
open AspergillusV2.CstBudget
open AspergillusV2.WorkspaceLayout

/-- Closed output rendering mode. -/
inductive OutputMode where
  | text
  | json
  deriving Repr, BEq, DecidableEq

/-- Closed CLI subcommands. -/
inductive CliSubcommand where
  | check
  | temper
  | budget
  deriving Repr, BEq, DecidableEq

/-- Backward-compatible alias for `CliSubcommand`. -/
abbrev Slice0Subcommand := CliSubcommand

/-- Closed global flags recognised as the leading token of an invocation. -/
inductive GlobalFlag where
  | helpShort
  | helpLong
  | helpWord
  | json
  deriving Repr, BEq, DecidableEq

/-- Closed subcommand flags accepted by `check` (`--package` is also accepted by `temper`). -/
inductive CheckFlag where
  | package
  | replayExternal
  deriving Repr, BEq, DecidableEq

/-- Closed subcommand flags accepted by `temper`. -/
inductive TemperFlag where
  | check
  | module
  | noRebuild
  deriving Repr, BEq, DecidableEq

/-- Closed subcommand flags accepted by `budget`. -/
inductive BudgetFlag where
  | baseDir
  | targetDir
  | cap
  deriving Repr, BEq, DecidableEq

/-- Closed execution mode for `temper`. -/
inductive TemperMode where
  | checkOnly
  | apply
  deriving Repr, BEq, DecidableEq

/-- Optional single-module or comma-separated batch target for `temper`. -/
inductive ModuleSelection where
  | allModules
  | single (moduleName : NonEmptyText)
  | batch  (moduleNames : NonEmpty NonEmptyText)
  deriving Repr, BEq, DecidableEq

namespace ModuleSelection

def toList : ModuleSelection → List NonEmptyText
  | .allModules => []
  | .single m   => [m]
  | .batch ms   => ms.toList

end ModuleSelection

/-- Whether mutating `temper` runs the final repo-wide `lake build` and `Certificate` check. -/
inductive RebuildPolicy where
  | rebuildAndVerify
  | skipRebuild
  deriving Repr, BEq, DecidableEq

namespace CliSubcommand

def token : CliSubcommand → String
  | .check  => "check"
  | .temper => "temper"
  | .budget => "budget"

def summary : CliSubcommand → String
  | .check  => "Run TypeDoctrine over a repository (default: current directory)"
  | .temper => "Audit or deterministically temper a repository (use --check for read-only audit)"
  | .budget => "Measure added Lean CST nodes between --base-dir and --target-dir against a cap"

end CliSubcommand

namespace GlobalFlag

def token : GlobalFlag → String
  | .helpShort => "-h"
  | .helpLong  => "--help"
  | .helpWord  => "help"
  | .json      => "--json"

def description : GlobalFlag → String
  | .helpShort => "Show this help text and exit 0"
  | .helpLong  => "Show this help text and exit 0"
  | .helpWord  => "Show this help text and exit 0"
  | .json      => "Emit deterministic machine-readable JSON output"

end GlobalFlag

namespace CheckFlag

def token : CheckFlag → String
  | .package        => "--package"
  | .replayExternal => "--replay-external"

def description : CheckFlag → String
  | .package        => "Check or temper a single workspace package subdirectory (relative path)"
  | .replayExternal => "Also kernel-replay cached pinned external dependencies"

end CheckFlag

namespace TemperFlag

def token : TemperFlag → String
  | .check     => "--check"
  | .module    => "--module"
  | .noRebuild => "--no-rebuild"

def description : TemperFlag → String
  | .check     => "Read-only audit over Dedupe, contraction candidates, and Certificate (exit 1 if findings exist)"
  | .module    => "Run temper on a single module or comma-separated batch (isolated worker / targeted pass)"
  | .noRebuild => "Skip repo-wide lake build and Certificate reload (used by parent-orchestrated workers)"

end TemperFlag

namespace BudgetFlag

def token : BudgetFlag → String
  | .baseDir   => "--base-dir"
  | .targetDir => "--target-dir"
  | .cap       => "--cap"

def description : BudgetFlag → String
  | .baseDir   => "Base directory containing baseline .lean files (required)"
  | .targetDir => "Target directory containing modified .lean files (required)"
  | .cap       => s!"Maximum added CST nodes allowed (default: {defaultMaxAddedCstNodes})"

end BudgetFlag

def allSubcommands : List CliSubcommand := [.check, .temper, .budget]

@[simp] theorem mem_allSubcommands (c : CliSubcommand) : c ∈ allSubcommands := by
  cases c <;> simp [allSubcommands]

theorem allSubcommands_nodup : allSubcommands.Nodup := by decide

def allGlobalFlags : List GlobalFlag := [.helpShort, .helpLong, .helpWord, .json]

@[simp] theorem mem_allGlobalFlags (f : GlobalFlag) : f ∈ allGlobalFlags := by
  cases f <;> simp [allGlobalFlags]

theorem allGlobalFlags_nodup : allGlobalFlags.Nodup := by decide

def allCheckFlags : List CheckFlag := [.package, .replayExternal]

@[simp] theorem mem_allCheckFlags (f : CheckFlag) : f ∈ allCheckFlags := by
  cases f <;> simp [allCheckFlags]

theorem allCheckFlags_nodup : allCheckFlags.Nodup := by decide

def allTemperFlags : List TemperFlag := [.check, .module, .noRebuild]

@[simp] theorem mem_allTemperFlags (f : TemperFlag) : f ∈ allTemperFlags := by
  cases f <;> simp [allTemperFlags]

theorem allTemperFlags_nodup : allTemperFlags.Nodup := by decide

def allBudgetFlags : List BudgetFlag := [.baseDir, .targetDir, .cap]

@[simp] theorem mem_allBudgetFlags (f : BudgetFlag) : f ∈ allBudgetFlags := by
  cases f <;> simp [allBudgetFlags]

theorem allBudgetFlags_nodup : allBudgetFlags.Nodup := by decide

/-- Every token that may begin an invocation, derived from the two closed tables. -/
def allKnownLeadingTokens : List String :=
  (allGlobalFlags.map GlobalFlag.token) ++ (allSubcommands.map CliSubcommand.token)

/-- Look a token up in a closed table. -/
def lookupToken {α : Type} (tokenOf : α → String) (table : List α) (tok : String) : Option α :=
  table.find? fun x => tokenOf x == tok

theorem lookupToken_eq_none {α : Type} {tokenOf : α → String} {table : List α} {tok : String}
    (h : tok ∉ table.map tokenOf) : lookupToken tokenOf table tok = none := by
  simp only [lookupToken, List.find?_eq_none]
  intro x hx hbeq
  exact h (List.mem_map.2 ⟨x, hx, by simpa using hbeq⟩)

@[simp] theorem lookupToken_global (f : GlobalFlag) :
    lookupToken GlobalFlag.token allGlobalFlags f.token = some f := by
  cases f <;> decide

@[simp] theorem lookupToken_subcommand (c : CliSubcommand) :
    lookupToken CliSubcommand.token allSubcommands c.token = some c := by
  cases c <;> decide

@[simp] theorem lookupToken_checkFlag (f : CheckFlag) :
    lookupToken CheckFlag.token allCheckFlags f.token = some f := by
  cases f <;> decide

@[simp] theorem lookupToken_temperFlag (f : TemperFlag) :
    lookupToken TemperFlag.token allTemperFlags f.token = some f := by
  cases f <;> decide

@[simp] theorem lookupToken_budgetFlag (f : BudgetFlag) :
    lookupToken BudgetFlag.token allBudgetFlags f.token = some f := by
  cases f <;> decide

/-- `--help` text, derived directly from `allSubcommands`, `allGlobalFlags`, `allCheckFlags`,
    `allTemperFlags`, and `allBudgetFlags`. -/
def helpText : String :=
  String.intercalate "\n" (
    [ "aspergillus v2 — pure Lean 4.35.0 doctrine checker & deterministic temperer"
    , ""
    , "Usage:"
    , s!"  aspergillus [{GlobalFlag.json.token}] {CliSubcommand.check.token} [{CheckFlag.package.token} SUBDIR] [{CheckFlag.replayExternal.token}] [REPO_PATH]"
    , s!"  aspergillus [{GlobalFlag.json.token}] {CliSubcommand.temper.token} [{TemperFlag.check.token}] [{TemperFlag.module.token} MODULE] [{TemperFlag.noRebuild.token}] [{CheckFlag.package.token} SUBDIR] [REPO_PATH]"
    , s!"  aspergillus [{GlobalFlag.json.token}] {CliSubcommand.budget.token} " ++
      s!"{BudgetFlag.baseDir.token} DIR {BudgetFlag.targetDir.token} DIR " ++
      s!"[{BudgetFlag.cap.token} N]"
    , s!"  aspergillus {GlobalFlag.helpLong.token}"
    , ""
    , "Commands:" ]
    ++ allSubcommands.map (fun c => s!"  {c.token}  {c.summary}")
    ++ ["", "Flags:"]
    ++ allGlobalFlags.map (fun f => s!"  {f.token}  {f.description}")
    ++ ["", "Check flags:"]
    ++ allCheckFlags.map (fun f => s!"  {f.token}  {f.description}")
    ++ ["", "Temper flags:"]
    ++ allTemperFlags.map (fun f => s!"  {f.token}  {f.description}")
    ++ ["", "Budget flags:"]
    ++ allBudgetFlags.map (fun f => s!"  {f.token}  {f.description}"))

/-- One raw command-line argument; the empty argument is a closed case, not a raw `String`. -/
inductive CliArg where
  | empty
  | text (value : NonEmptyText)
  deriving Repr, BEq, DecidableEq

namespace CliArg

def ofString (s : String) : CliArg :=
  match NonEmptyText.parse s with
  | .ok t    => .text t
  | .error _ => .empty

def raw : CliArg → String
  | .empty  => ""
  | .text t => t.raw

@[simp] theorem raw_ofString (s : String) : (ofString s).raw = s := by
  by_cases h : s = ""
  · subst h; simp [ofString, NonEmptyText.parse, raw]
  · simp [ofString, NonEmptyText.parse, h, raw]

end CliArg

/-- Repository selected for `check`. -/
inductive RepoSelection where
  | currentDir
  | explicit (path : NonEmptyText)
  deriving Repr, BEq, DecidableEq

namespace RepoSelection

def rawPath : RepoSelection → String
  | .currentDir  => "."
  | .explicit p  => p.raw

end RepoSelection

inductive CliCommand where
  | help
  | check  (pkgScope : PackageScope) (replayExternal : ExternalReplayPolicy) (repo : RepoSelection)
  | temper (temperMode : TemperMode) (modSel : ModuleSelection) (rebuild : RebuildPolicy)
      (pkgScope : PackageScope) (repo : RepoSelection)
  | budget (baseDir : NonEmptyText) (targetDir : NonEmptyText) (cap : FiniteCount)
  deriving Repr, BEq, DecidableEq

structure CliInvocation where
  mode    : OutputMode
  command : CliCommand
  deriving Repr, BEq, DecidableEq

/-- Closed parse refusal. `emptyToken` covers an empty argument where a token is expected. -/
inductive CliParseError where
  | unknownToken (token : NonEmptyText)
  | unexpectedExtraArgs (extra : NonEmptyText)
  | emptyRepoPath
  | missingModuleName
  | missingPackageSubDir
  | invalidPackageSubDir (detail : NonEmptyText)
  | missingBaseDir
  | missingTargetDir
  | missingCapValue
  | invalidCapValue (raw : NonEmptyText)
  | duplicateFlag (flag : NonEmptyText)
  | emptyToken
  deriving Repr, BEq, DecidableEq

namespace CliParseError

def render : CliParseError → String
  | .unknownToken t          => s!"unrecognized argument '{t.raw}'"
  | .unexpectedExtraArgs t   => s!"unexpected extra argument '{t.raw}'"
  | .emptyRepoPath           => "repository path must not be empty"
  | .missingModuleName       => "flag '--module' requires a non-empty module name or comma-separated batch"
  | .missingPackageSubDir    => "flag '--package' requires a relative subdirectory path"
  | .invalidPackageSubDir d  => s!"invalid '--package' subdirectory: {d.raw}"
  | .missingBaseDir          => "flag '--base-dir' requires a non-empty directory path"
  | .missingTargetDir        => "flag '--target-dir' requires a non-empty directory path"
  | .missingCapValue         => "flag '--cap' requires a non-negative integer value"
  | .invalidCapValue raw     =>
    s!"invalid '--cap' value '{raw.raw}' (expected uint64 non-negative integer)"
  | .duplicateFlag flag      => s!"duplicate flag '{flag.raw}'"
  | .emptyToken              => "empty argument"

end CliParseError

def refuseWith (ctor : NonEmptyText → CliParseError) (tok : String) : CliParseError :=
  match NonEmptyText.parse tok with
  | .ok t    => ctor t
  | .error _ => .emptyToken

/-- Parse a `--package` value via `WorkspaceLayout.parsePackageSubDir`. -/
def parsePackageSubDirArg (raw : String) : Except CliParseError PackageScope :=
  match parsePackageSubDir raw with
  | .ok scope => .ok scope
  | .error e  => .error (.invalidPackageSubDir (NonEmptyText.ofOr "invalid package subdir" e))

/-- Arguments after `-h`/`--help`/`help`: none allowed. -/
def parseHelpTail (mode : OutputMode) : List String → Except CliParseError CliInvocation
  | []       => .ok ⟨mode, .help⟩
  | x :: _   => .error (refuseWith .unexpectedExtraArgs x)

/-- Arguments after `check`: optional `--package <SUBDIR>`, `--replay-external`, `--json` anywhere,
    and at most one repository path. -/
def parseCheckTail (mode : OutputMode) (pkgScope : PackageScope)
    (replayExternal : ExternalReplayPolicy) (repo : RepoSelection) :
    List String → Except CliParseError CliInvocation
  | []        => .ok ⟨mode, .check pkgScope replayExternal repo⟩
  | a :: rest =>
    if a = GlobalFlag.json.token then parseCheckTail .json pkgScope replayExternal repo rest
    else
      match lookupToken CheckFlag.token allCheckFlags a with
      | some .replayExternal => parseCheckTail mode pkgScope .replayCached repo rest
      | some .package =>
        match rest with
        | []         => .error .missingPackageSubDir
        | s :: rest' =>
          match parsePackageSubDirArg s with
          | .ok scope => parseCheckTail mode scope replayExternal repo rest'
          | .error e  => .error e
      | none =>
        match repo with
        | .explicit _ => .error (refuseWith .unexpectedExtraArgs a)
        | .currentDir =>
          match NonEmptyText.parse a with
          | .ok p    => parseCheckTail mode pkgScope replayExternal (.explicit p) rest
          | .error _ => .error .emptyRepoPath

/-- Parse a `--module` value into `.single m` or `.batch ms`, rejecting empty names or segments. -/
def parseModuleSelection (raw : String) : Except CliParseError ModuleSelection :=
  let parts := raw.splitOn ","
  match parts.mapM (fun s => NonEmptyText.parse s.trimAscii.toString) with
  | .error _      => .error .missingModuleName
  | .ok []        => .error .missingModuleName
  | .ok [m]       => .ok (.single m)
  | .ok (m :: ms) => .ok (.batch ⟨m, ms⟩)

/-- Arguments after `temper`: optional `--check`, `--module <Name[,Name...]>`, `--no-rebuild`,
    `--package <SUBDIR>`, `--json` anywhere, at most one repository path. -/
def parseTemperTail (mode : OutputMode) (tMode : TemperMode)
    (modSel : ModuleSelection) (rebuild : RebuildPolicy) (pkgScope : PackageScope)
    (repo : RepoSelection) :
    List String → Except CliParseError CliInvocation
  | []        => .ok ⟨mode, .temper tMode modSel rebuild pkgScope repo⟩
  | a :: rest =>
    if a = GlobalFlag.json.token then
      parseTemperTail .json tMode modSel rebuild pkgScope repo rest
    else if a = CheckFlag.package.token then
      match rest with
      | []         => .error .missingPackageSubDir
      | s :: rest' =>
        match parsePackageSubDirArg s with
        | .ok scope => parseTemperTail mode tMode modSel rebuild scope repo rest'
        | .error e  => .error e
    else
      match lookupToken TemperFlag.token allTemperFlags a with
      | some .check => parseTemperTail mode .checkOnly modSel rebuild pkgScope repo rest
      | some .noRebuild => parseTemperTail mode tMode modSel .skipRebuild pkgScope repo rest
      | some .module =>
        match rest with
        | [] => .error .missingModuleName
        | m :: rest' =>
          match parseModuleSelection m with
          | .ok ms => parseTemperTail mode tMode ms rebuild pkgScope repo rest'
          | .error e => .error e
      | none =>
        match repo with
        | .explicit _ => .error (refuseWith .unexpectedExtraArgs a)
        | .currentDir =>
          match NonEmptyText.parse a with
          | .ok p    => parseTemperTail mode tMode modSel rebuild pkgScope (.explicit p) rest
          | .error _ => .error .emptyRepoPath

/-- Parse a `--cap` value strictly into a validated `FiniteCount`. -/
def parseCapArg (raw : String) : Except CliParseError FiniteCount :=
  if raw.isEmpty then .error .missingCapValue
  else
    match raw.toNat? with
    | none => .error (refuseWith .invalidCapValue raw)
    | some n =>
      match FiniteCount.parse n with
      | .ok c    => .ok c
      | .error _ => .error (refuseWith .invalidCapValue raw)

/-- Arguments after `budget`: required `--base-dir <DIR>` and `--target-dir <DIR>`, optional
    `--cap <N>` (default `defaultMaxAddedCstNodes`), and `--json` anywhere; duplicate value
    flags are refused fail-closed. -/
def parseBudgetTail (mode : OutputMode) (baseDir? targetDir? : Option NonEmptyText)
    (cap? : Option FiniteCount) : List String → Except CliParseError CliInvocation
  | [] =>
    match baseDir?, targetDir? with
    | none, _       => .error .missingBaseDir
    | some _, none  => .error .missingTargetDir
    | some b, some t =>
      let effCap := match cap? with | some c => c | none => defaultMaxAddedCstNodesCount
      .ok ⟨mode, .budget b t effCap⟩
  | a :: rest =>
    if a = GlobalFlag.json.token then
      parseBudgetTail .json baseDir? targetDir? cap? rest
    else
      match lookupToken BudgetFlag.token allBudgetFlags a with
      | some .baseDir =>
        if baseDir?.isSome then .error (.duplicateFlag (NonEmptyText.ofLiteral "--base-dir"))
        else
          match rest with
          | []         => .error .missingBaseDir
          | p :: rest' =>
            match NonEmptyText.parse p with
            | .ok ne   => parseBudgetTail mode (some ne) targetDir? cap? rest'
            | .error _ => .error .missingBaseDir
      | some .targetDir =>
        if targetDir?.isSome then .error (.duplicateFlag (NonEmptyText.ofLiteral "--target-dir"))
        else
          match rest with
          | []         => .error .missingTargetDir
          | p :: rest' =>
            match NonEmptyText.parse p with
            | .ok ne   => parseBudgetTail mode baseDir? (some ne) cap? rest'
            | .error _ => .error .missingTargetDir
      | some .cap =>
        if cap?.isSome then .error (.duplicateFlag (NonEmptyText.ofLiteral "--cap"))
        else
          match rest with
          | []         => .error .missingCapValue
          | v :: rest' =>
            match parseCapArg v with
            | .ok c    => parseBudgetTail mode baseDir? targetDir? (some c) rest'
            | .error e => .error e
      | none => .error (refuseWith .unknownToken a)

/-- Dispatch on the leading token via the closed tables. -/
def parseFrom (mode : OutputMode) : List String → Except CliParseError CliInvocation
  | []         => .ok ⟨mode, .help⟩
  | tok :: rest =>
    match lookupToken GlobalFlag.token allGlobalFlags tok with
    | some .json      => parseFrom .json rest
    | some .helpShort => parseHelpTail mode rest
    | some .helpLong  => parseHelpTail mode rest
    | some .helpWord  => parseHelpTail mode rest
    | none =>
      match lookupToken CliSubcommand.token allSubcommands tok with
      | some .check  => parseCheckTail mode .repoRoot .localOnly .currentDir rest
      | some .temper => parseTemperTail mode .apply .allModules .rebuildAndVerify .repoRoot .currentDir rest
      | some .budget => parseBudgetTail mode none none none rest
      | none         => .error (refuseWith .unknownToken tok)

/-- Total pure parser: `[]`, `-h`, `--help`, `help`,
    `[--json] check [--package SUBDIR] [--replay-external] [REPO_PATH]`,
    `[--json] temper [--check] [--module MODULE] [--no-rebuild] [--package SUBDIR] [REPO_PATH]`,
    `[--json] budget --base-dir DIR --target-dir DIR [--cap N]`.
    Enforces: INV-CONTRACT-01 -/
def parseArgs (args : List String) : Except CliParseError CliInvocation :=
  parseFrom .text args

@[simp] theorem parseArgs_nil : parseArgs [] = .ok ⟨.text, .help⟩ := rfl

/-- `INV-ARCH-07`: any leading token outside the derived token table is refused.
    Enforces: INV-ARCH-07 -/
theorem cli_unknown_leading_token_refused (tok : String) (rest : List String)
    (h : tok ∉ allKnownLeadingTokens) :
    ∃ e, parseArgs (tok :: rest) = .error e := by
  have hf : tok ∉ allGlobalFlags.map GlobalFlag.token := fun hm =>
    h (List.mem_append_left _ hm)
  have hs : tok ∉ allSubcommands.map CliSubcommand.token := fun hm =>
    h (List.mem_append_right _ hm)
  exact ⟨refuseWith .unknownToken tok, by
    simp only [parseArgs, parseFrom, lookupToken_eq_none hf, lookupToken_eq_none hs]⟩

private theorem parseArgs_check_package_step (raw : String) (rest : List String) :
    parseArgs ("check" :: "--package" :: raw :: rest) =
      match parsePackageSubDirArg raw with
      | .ok scope => parseCheckTail .text scope .localOnly .currentDir rest
      | .error e  => .error e := by
  have hg : lookupToken GlobalFlag.token allGlobalFlags "check" = none := rfl
  have hs : lookupToken CliSubcommand.token allSubcommands "check" = some .check := rfl
  have hne : "--package" ≠ GlobalFlag.json.token := by decide
  have hc : lookupToken CheckFlag.token allCheckFlags "--package" = some .package := rfl
  rw [parseArgs, parseFrom, hg, hs]
  dsimp only
  rw [parseCheckTail, ite_eq_right_iff.mpr (fun h => absurd h hne), hc]

/-- Any `--package <raw>` argument rejected by `parsePackageSubDir` is refused by `parseArgs`. -/
theorem parseArgs_check_package_invalid_refused (raw msg : String) (rest : List String)
    (herr : parsePackageSubDir raw = .error msg) :
    ∃ e, parseArgs ("check" :: "--package" :: raw :: rest) = .error e := by
  refine ⟨.invalidPackageSubDir (NonEmptyText.ofOr "invalid package subdir" msg), ?_⟩
  rw [parseArgs_check_package_step, parsePackageSubDirArg, herr]

/-- `parseArgs ["check", "--package", raw]` can never produce a `.subDir` scope containing `..`. -/
theorem parseArgs_check_package_no_parent_escape (raw : String)
    (mode : OutputMode) (ne : NonEmptyText) (rp : ExternalReplayPolicy) (repo : RepoSelection)
    (h : parseArgs ["check", "--package", raw] = .ok ⟨mode, .check (.subDir ne) rp repo⟩) :
    ".." ∉ ne.raw.splitOn "/" := by
  rw [parseArgs_check_package_step, parsePackageSubDirArg] at h
  cases hsub : parsePackageSubDir raw with
  | error _ => rw [hsub] at h; cases h
  | ok sc =>
    rw [hsub] at h
    unfold parseCheckTail at h
    cases h
    exact parsePackageSubDir_no_parent_escape raw ne hsub

end AspergillusV2.Cli
