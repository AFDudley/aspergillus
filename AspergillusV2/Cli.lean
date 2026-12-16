import AspergillusV2.Types.Values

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

open AspergillusV2.Types.Values

/-- Closed output rendering mode. -/
inductive OutputMode where
  | text
  | json
  deriving Repr, BEq, DecidableEq

/-- Closed Slice-0 subcommands. -/
inductive Slice0Subcommand where
  | check
  deriving Repr, BEq, DecidableEq

/-- Closed global flags recognised as the leading token of an invocation. -/
inductive GlobalFlag where
  | helpShort
  | helpLong
  | helpWord
  | json
  deriving Repr, BEq, DecidableEq

namespace Slice0Subcommand

def token : Slice0Subcommand → String
  | .check => "check"

def summary : Slice0Subcommand → String
  | .check => "Run TypeDoctrine over a repository (default: current directory)"

end Slice0Subcommand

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

def allSubcommands : List Slice0Subcommand := [.check]

@[simp] theorem mem_allSubcommands (c : Slice0Subcommand) : c ∈ allSubcommands := by
  cases c <;> simp [allSubcommands]

theorem allSubcommands_nodup : allSubcommands.Nodup := by decide

def allGlobalFlags : List GlobalFlag := [.helpShort, .helpLong, .helpWord, .json]

@[simp] theorem mem_allGlobalFlags (f : GlobalFlag) : f ∈ allGlobalFlags := by
  cases f <;> simp [allGlobalFlags]

theorem allGlobalFlags_nodup : allGlobalFlags.Nodup := by decide

/-- Every token that may begin an invocation, derived from the two closed tables. -/
def allKnownLeadingTokens : List String :=
  (allGlobalFlags.map GlobalFlag.token) ++ (allSubcommands.map Slice0Subcommand.token)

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

@[simp] theorem lookupToken_subcommand (c : Slice0Subcommand) :
    lookupToken Slice0Subcommand.token allSubcommands c.token = some c := by
  cases c <;> decide

/-- `--help` text, derived directly from `allSubcommands` and `allGlobalFlags`. -/
def helpText : String :=
  String.intercalate "\n" (
    [ "aspergillus v2 — pure Lean 4.35.0 doctrine checker"
    , ""
    , "Usage:"
    , s!"  aspergillus [{GlobalFlag.json.token}] {Slice0Subcommand.check.token} [REPO_PATH]"
    , s!"  aspergillus {GlobalFlag.helpLong.token}"
    , ""
    , "Commands:" ]
    ++ allSubcommands.map (fun c => s!"  {c.token}  {c.summary}")
    ++ ["", "Flags:"]
    ++ allGlobalFlags.map (fun f => s!"  {f.token}  {f.description}"))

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
  | check (repo : RepoSelection)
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
  | emptyToken
  deriving Repr, BEq, DecidableEq

namespace CliParseError

def render : CliParseError → String
  | .unknownToken t          => s!"unrecognized argument '{t.raw}'"
  | .unexpectedExtraArgs t   => s!"unexpected extra argument '{t.raw}'"
  | .emptyRepoPath           => "repository path must not be empty"
  | .emptyToken              => "empty argument"

end CliParseError

def refuseWith (ctor : NonEmptyText → CliParseError) (tok : String) : CliParseError :=
  match NonEmptyText.parse tok with
  | .ok t    => ctor t
  | .error _ => .emptyToken

/-- Arguments after `-h`/`--help`/`help`: none allowed. -/
def parseHelpTail (mode : OutputMode) : List String → Except CliParseError CliInvocation
  | []       => .ok ⟨mode, .help⟩
  | x :: _   => .error (refuseWith .unexpectedExtraArgs x)

/-- Arguments after `check`: at most one repository path, `--json` accepted anywhere. -/
def parseCheckTail (mode : OutputMode) (repo : RepoSelection) :
    List String → Except CliParseError CliInvocation
  | []        => .ok ⟨mode, .check repo⟩
  | a :: rest =>
    if a = GlobalFlag.json.token then parseCheckTail .json repo rest
    else
      match repo with
      | .explicit _ => .error (refuseWith .unexpectedExtraArgs a)
      | .currentDir =>
        match NonEmptyText.parse a with
        | .ok p    => parseCheckTail mode (.explicit p) rest
        | .error _ => .error .emptyRepoPath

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
      match lookupToken Slice0Subcommand.token allSubcommands tok with
      | some .check => parseCheckTail mode .currentDir rest
      | none        => .error (refuseWith .unknownToken tok)

/-- Total pure parser: `[]`, `-h`, `--help`, `help`, `[--json] check [REPO_PATH]`,
    `check --json [REPO_PATH]`, `check [REPO_PATH] --json`.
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
  have hs : tok ∉ allSubcommands.map Slice0Subcommand.token := fun hm =>
    h (List.mem_append_right _ hm)
  exact ⟨refuseWith .unknownToken tok, by
    simp only [parseArgs, parseFrom, lookupToken_eq_none hf, lookupToken_eq_none hs]⟩

end AspergillusV2.Cli
