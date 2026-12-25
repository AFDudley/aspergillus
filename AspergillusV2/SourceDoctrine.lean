import Lean
import AspergillusV2.Types.Values
import AspergillusV2.Types.NonEmpty
import AspergillusV2.Types.Domain
import AspergillusV2.KernelEnv
import AspergillusV2.TypeDoctrine

/-!
  Role-aware source command scanner and resource-budget override detector
  (`AspergillusV2.SourceDoctrine`).

  - Zero `IO`, zero `Lean.Json`, zero `partial`, zero `sorry`, zero `unsafe`.
  - Zero raw primitives (`String`, `Nat`, `Bool`, `Option`) in any `structure` or `inductive` field.
  - Zero arbitrary fuel: every parser loop and lexical scanner terminates structurally on remaining
    UTF-8 bytes (`bs.size - i` / `totalBytes - st.pos.byteIdx`).
  - Dual-layer inspection:
    1. `Lean.Parser.parseCommand` AST inspection looking recursively through `<cmd> in <cmd>`
       wrappers on both sides;
    2. Comment/string/raw-string/interpolation/guillemet-aware lexical scan catching `#…`,
       `set_option` (including `weak.*`, comments before the option key, and `«...»` escaped option
       keys), `unlock_limits`, `run_cmd`/`run_meta`/`run_elab`/`run_tac`, `initialize`,
       `builtin_initialize`, and (in `.prodCoreOrShell`) `macro`/`elab` even when `loadExts := false`
       triggers parser error recovery.
  - Role policy:
    - `.prodCoreOrShell`: strict declaration/scoping allowlist classifying resource-budget overrides
      (`maxHeartbeats`, `maxRecDepth`, `synthInstance.maxHeartbeats`, `synthInstance.maxSize`,
      `tactic.simp.maxSteps`, `grind.maxSteps`, `heartbeats`, `unlock_limits`, including `weak.*`
      prefixes) as `.budgetOverride` and all other non-allowlisted commands / `set_option` as
      `.disallowedCommand`.
    - `.metaLib`: additionally permits Lean 4 DSL/metaprogramming definition commands (`syntax`,
      `syntaxAbbrev`, `declare_syntax_cat`, `macro`, `macro_rules`, `elab`, `elab_rules`,
      `notation`, `infix`/`infixl`/`infixr`/`prefix`/`postfix`, including `scoped`/`local`
      modifiers) and benign non-weakening `set_option`, while STILL refusing ALL resource-budget
      overrides as `.budgetOverride`, ALL soundness/checking-weakening `set_option`
      (`autoImplicit`, `relaxedAutoImplicit`, `warningAsError`, `debug.*`, `sorryAsError`,
      `linter.*`, `weak.*`) as `.disallowedCommand`, and ALL `#…` / `run_*` / `initialize` /
      `builtin_initialize` / `*simproc*` commands as `.disallowedCommand`.
-/

namespace AspergillusV2.SourceDoctrine

open Lean
open AspergillusV2.Types
open AspergillusV2.Types.Values
open AspergillusV2.Types.Domain

/-! ### Section 1: Closed Domain Types (Zero Raw Primitives) -/

/-- Closed source-module role controlling top-level command and option policy. -/
inductive ModuleSourceRole where
  | prodCoreOrShell
  | metaLib
  deriving Repr, BEq, DecidableEq

/-- Closed classification of a source-level doctrine violation. -/
inductive SourceFindingKind where
  | budgetOverride
  | disallowedCommand
  | compressedGolfSyntax
  deriving Repr, BEq, DecidableEq

/-- Structured source-level doctrine finding (zero raw primitives). -/
structure SourceFinding where
  kind    : SourceFindingKind
  modName : NonEmptyText
  detail  : NonEmptyText
  deriving Repr, BEq, DecidableEq

/-- Project a `SourceFinding` into `TypeDoctrine.ViolationKind` using caller-supplied tags for
    resource-budget overrides vs. other disallowed commands. -/
def SourceFinding.toViolationWithTags (budgetTag evalTag golfTag : TypeDoctrine.ViolationTag)
    (f : SourceFinding) : TypeDoctrine.ViolationKind :=
  match f.kind with
  | .budgetOverride    => { tag := budgetTag, target := f.modName, detail := f.detail }
  | .disallowedCommand => { tag := evalTag,   target := f.modName, detail := f.detail }
  | .compressedGolfSyntax => { tag := golfTag, target := f.modName, detail := f.detail }

/-! ### Section 2: Option & Command Classification Policy -/

private def roleLabel : ModuleSourceRole → String
  | .prodCoreOrShell => "production"
  | .metaLib         => "meta-library"

private def mkFinding (kind : SourceFindingKind) (modName : NonEmptyText) (detail : String) :
    SourceFinding :=
  { kind    := kind
    modName := modName
    detail  := NonEmptyText.ofOr "source doctrine violation" detail }

private def stripWeakChars : List Char → List Char
  | 'w' :: 'e' :: 'a' :: 'k' :: '.' :: rest => stripWeakChars rest
  | cs => cs

private def hasPrefixChars : List Char → List Char → Bool
  | [], _ => true
  | _ :: _, [] => false
  | p :: ps, c :: cs => p == c && hasPrefixChars ps cs

/-- Strip any leading `weak.` namespace segments so `weak.maxHeartbeats` resolves to
    `maxHeartbeats` and can never bypass option classification. -/
def canonicalOptionName (raw : String) : String :=
  String.ofList (stripWeakChars raw.toList)

/-- Resource, elaboration, and checking budget option names whose `set_option` overrides are
    refused as `.budgetOverride` in every role (both `.prodCoreOrShell` and `.metaLib`). -/
def budgetOptionNames : List String := [
  "maxHeartbeats",
  "maxRecDepth",
  "synthInstance.maxHeartbeats",
  "synthInstance.maxSize",
  "tactic.simp.maxSteps",
  "grind.maxSteps",
  "heartbeats"
]

/-- Non-budget Lean options that weaken typechecking, linting, or soundness and are therefore
    refused even in `.metaLib` (as well as `.prodCoreOrShell`). -/
def weakeningOptionNames : List String := [
  "autoImplicit",
  "relaxedAutoImplicit",
  "warningAsError",
  "debug.skipKernelTC",
  "sorryAsError"
]

/-- True iff `opt` (after stripping any leading `weak.` namespace segments) names a resource or
    checker budget option. -/
def isBudgetOptionName (opt : String) : Bool :=
  budgetOptionNames.contains (canonicalOptionName opt)

/-- True iff `opt` weakens Lean checking/soundness (`autoImplicit`, `relaxedAutoImplicit`,
    `warningAsError`, `debug.skipKernelTC`, `sorryAsError`, `debug.*`, `linter.*`, `weak.*`, or an
    empty/malformed key). -/
def isWeakeningOptionName (opt : String) : Bool :=
  let canon := canonicalOptionName opt
  let canonChars := canon.toList
  opt.isEmpty ||
  weakeningOptionNames.contains canon ||
  hasPrefixChars "debug.".toList canonChars ||
  hasPrefixChars "linter.".toList canonChars ||
  hasPrefixChars "weak.".toList opt.toList

/-- Closed internal classification of a `set_option` key. -/
private inductive SetOptionClass where
  | budget
  | weakening
  | other
  deriving Repr, BEq, DecidableEq

private def classifyOptionKey (opt : String) : SetOptionClass :=
  match isBudgetOptionName opt, isWeakeningOptionName opt with
  | true, _      => .budget
  | false, true  => .weakening
  | false, false => .other

/-- Role-aware classification of `set_option <opt> ...`:
    - Any budget option is ALWAYS `some .budgetOverride`, independent of `role`.
    - Any checking/soundness-weakening option is ALWAYS `some .disallowedCommand`.
    - In `.prodCoreOrShell`, every remaining `set_option` is `some .disallowedCommand`.
    - In `.metaLib`, remaining benign options (e.g. `pp.*`) are permitted (`none`). -/
def classifySetOption (role : ModuleSourceRole) (opt : String) : Option SourceFindingKind :=
  match classifyOptionKey opt with
  | .budget    => some .budgetOverride
  | .weakening => some .disallowedCommand
  | .other     =>
    match role with
    | .prodCoreOrShell => some .disallowedCommand
    | .metaLib         => none

/-- Closed allowlist of legal production module/declaration top-level command syntax kinds.
    `Command.in` is deliberately absent so `<cmd> in <cmd>` wrappers are inspected structurally
    on both sides. -/
def prodBaseCommandKinds : List SyntaxNodeKind := [
  ``Lean.Parser.Command.declaration,
  ``Lean.Parser.Command.deriving,
  ``Lean.Parser.Command.namespace,
  ``Lean.Parser.Command.section,
  ``Lean.Parser.Command.end,
  ``Lean.Parser.Command.open,
  ``Lean.Parser.Command.export,
  ``Lean.Parser.Command.variable,
  ``Lean.Parser.Command.universe,
  ``Lean.Parser.Command.attribute,
  ``Lean.Parser.Command.moduleDoc,
  ``Lean.Parser.Command.mutual,
  ``Lean.Parser.Command.eoi
]

/-- Additional top-level DSL/metaprogramming definition command syntax kinds allowed in `.metaLib`
    (covering `syntax`, `syntaxAbbrev`, `declare_syntax_cat`, `macro`, `macro_rules`, `elab`,
    `elab_rules`, `notation`, `infix`/`infixl`/`infixr`/`prefix`/`postfix`, including `scoped` and
    `local` modifiers). -/
def metaLibExtraCommandKinds : List SyntaxNodeKind := [
  ``Lean.Parser.Command.syntax,
  ``Lean.Parser.Command.syntaxAbbrev,
  ``Lean.Parser.Command.syntaxCat,
  ``Lean.Parser.Command.macro,
  ``Lean.Parser.Command.macro_rules,
  ``Lean.Parser.Command.elab,
  ``Lean.Parser.Command.elab_rules,
  ``Lean.Parser.Command.notation,
  ``Lean.Parser.Command.mixfix
]

/-- True iff top-level command syntax kind `k` is directly allowed in `role`. -/
def isAllowedCommandKind (role : ModuleSourceRole) (k : SyntaxNodeKind) : Bool :=
  match role with
  | .prodCoreOrShell => prodBaseCommandKinds.contains k
  | .metaLib         => prodBaseCommandKinds.contains k || metaLibExtraCommandKinds.contains k

/-- Execution/elaboration-time command keywords refused in every role (both `.prodCoreOrShell` and
    `.metaLib`). -/
def alwaysForbiddenExecWords : List String := [
  "run_cmd",
  "run_meta",
  "run_elab",
  "run_tac",
  "initialize",
  "builtin_initialize",
  "simproc",
  "dsimproc",
  "simproc_decl",
  "dsimproc_decl",
  "builtin_simproc",
  "builtin_dsimproc",
  "cbv_simproc",
  "builtin_cbv_simproc"
]

/-- DSL/metaprogramming definition keywords refused in `.prodCoreOrShell` and allowed in
    `.metaLib`. -/
def prodOnlyMetaWords : List String := [
  "macro",
  "macro_rules",
  "elab",
  "elab_rules"
]

private inductive CommandWordClass where
  | unlockLimits
  | alwaysExec
  | prodOnlyMeta
  | other
  deriving Repr, BEq, DecidableEq

private def classifyWordKind (w : String) : CommandWordClass :=
  match w == "unlock_limits", alwaysForbiddenExecWords.contains w, prodOnlyMetaWords.contains w with
  | true, _, _      => .unlockLimits
  | false, true, _  => .alwaysExec
  | false, false, true => .prodOnlyMeta
  | false, false, false => .other

/-- Role-aware classification of non-`set_option` command keywords seen by the lexical scanner. -/
def classifyCommandWord (role : ModuleSourceRole) (w : String) : Option SourceFindingKind :=
  match classifyWordKind w with
  | .unlockLimits => some .budgetOverride
  | .alwaysExec   => some .disallowedCommand
  | .prodOnlyMeta =>
    match role with
    | .prodCoreOrShell => some .disallowedCommand
    | .metaLib         => none
  | .other => none

/-! ### Section 3: AST Command Inspection (`<cmd> in <cmd>` Recursive) -/

private inductive CommandSyntaxClass where
  | wrapperIn
  | setOption
  | unlockLimits
  | allowed
  | disallowed

private def classifyCommandSyntaxKind (role : ModuleSourceRole) (k : SyntaxNodeKind) :
    CommandSyntaxClass :=
  if k == ``Lean.Parser.Command.in then .wrapperIn
  else if k == ``Lean.Parser.Command.set_option then .setOption
  else if k == ``Lean.Parser.Command.unlock_limits then .unlockLimits
  else if isAllowedCommandKind role k then .allowed
  else .disallowed

private def setOptionIdentName? (args : Array Syntax) : Option String :=
  args.findSome? fun
    | .ident _ _ val _ => some val.toString
    | _ => none

/-- Recursively inspect a parsed top-level command syntax node for `role`, descending into both
    sides of `<cmd> in <cmd>` wrappers so no wrapper can hide a budget override or disallowed
    command. Terminates structurally on `Syntax`. -/
private def inspectCommandSyntax (role : ModuleSourceRole) (modName : NonEmptyText) :
    Syntax → List SourceFinding
  | .node _ k args =>
    match classifyCommandSyntaxKind role k with
    | .wrapperIn =>
      args.attach.toList.flatMap fun ⟨a, _⟩ => inspectCommandSyntax role modName a
    | .setOption =>
      match setOptionIdentName? args with
      | some opt =>
        match classifySetOption role opt with
        | some .budgetOverride =>
          [mkFinding .budgetOverride modName
            s!"resource-budget `set_option {opt}` override is forbidden"]
        | some .disallowedCommand =>
          [mkFinding .disallowedCommand modName
            s!"disallowed `set_option {opt}` in {roleLabel role} module"]
        | some .compressedGolfSyntax | none => []
      | none =>
        [mkFinding .disallowedCommand modName
          s!"malformed `set_option` command in {roleLabel role} module"]
    | .unlockLimits =>
      [mkFinding .budgetOverride modName
        "resource-budget `unlock_limits` override is forbidden"]
    | .allowed => []
    | .disallowed =>
      [mkFinding .disallowedCommand modName
        s!"disallowed command '{k}' in {roleLabel role} module"]
  | .atom .. => []
  | .ident .. => []
  | .missing =>
    [mkFinding .disallowedCommand modName
      s!"missing syntax node (parser recovery) in {roleLabel role} module"]
decreasing_by
  have := Array.sizeOf_lt_of_mem ‹_ ∈ args›
  simp_wf
  omega

private def sameSourceLine (fm : FileMap) (p1 p2 : Option String.Pos.Raw) : Bool :=
  match p1, p2 with
  | some a, some b => (fm.toPosition a).line == (fm.toPosition b).line
  | _, _ => false

private def termLetKinds : List SyntaxNodeKind :=
  [``Lean.Parser.Term.let, ``Lean.Parser.Term.letrec, ``Lean.Parser.Term.let_fun]

private def doLetKinds : List SyntaxNodeKind :=
  [``Lean.Parser.Term.doLet, ``Lean.Parser.Term.doLetArrow,
   ``Lean.Parser.Term.doLetRec, ``Lean.Parser.Term.doLetElse]

private def inspectCompressedGolf (fm : FileMap) (modName : NonEmptyText) (inBy : Bool) :
    Syntax → List SourceFinding
  | stx@(.node _ k args) =>
    let skipSeq := inBy ||
      ((k == ``Lean.Parser.Term.byTactic || k == ``Lean.Parser.Term.byTactic') &&
        sameSourceLine fm stx.getPos? stx.getTailPos?)
    let isDoLet (s : Syntax) : Bool :=
      (s.getArgs[0]?).any fun e => doLetKinds.contains e.getKind
    let doItems := args.toList.filter fun a => a.getKind == ``Lean.Parser.Term.doSeqItem
    let sameLineDo := !skipSeq && (doItems.zip doItems.tail).any fun (a, b) =>
      (isDoLet a || isDoLet b) && sameSourceLine fm a.getPos? b.getPos?
    let sameLineLet := !skipSeq && termLetKinds.contains k &&
      args.back?.any fun b =>
        termLetKinds.contains b.getKind && sameSourceLine fm stx.getPos? b.getPos?
    let tupleLet := k == ``Lean.Parser.Term.letPatDecl &&
      (args[0]?).any (·.getKind == ``Lean.Parser.Term.tuple) &&
      (args[4]?).any (·.getKind == ``Lean.Parser.Term.tuple)
    let here :=
      if sameLineDo || sameLineLet then
        [mkFinding .compressedGolfSyntax modName "same-line semicolon-chained `let`/`do`"]
      else if tupleLet then
        [mkFinding .compressedGolfSyntax modName "irrefutable literal-tuple `let` packing"]
      else []
    here ++ args.attach.toList.flatMap fun ⟨a, _⟩ => inspectCompressedGolf fm modName skipSeq a
  | .atom .. | .ident .. | .missing => []
decreasing_by
  have := Array.sizeOf_lt_of_mem ‹_ ∈ args›
  simp_wf
  omega

/-! ### Section 4: Comment/String/Interpolation-Aware Lexical Scanner (Zero Arbitrary Fuel) -/

/-- Lexical scanner mode relative to comments, string/char literals, interpolated strings, and
    guillemet-escaped identifiers. `interpStack` tracks nested `{...}` brace depths inside active
    interpolated strings (`s!"..."`, `m!"..."`, etc.). -/
private inductive ScanMode where
  | code
  | lineComment
  | blockComment
  | string
  | interpString
  | rawString
  | charEscape
  | guillemetIdent

private inductive SkipMode where
  | ws
  | lineComment
  | blockComment

private inductive OptKeyMode where
  | plain
  | guillemet

private def byteIs (bs : ByteArray) (i : Nat) (c : Char) : Bool :=
  bs[i]? == some c.toUInt8

private def isAsciiLetter (b : UInt8) : Bool :=
  ('a'.toUInt8 ≤ b && b ≤ 'z'.toUInt8) || ('A'.toUInt8 ≤ b && b ≤ 'Z'.toUInt8)

private def isWordByte (b : UInt8) : Bool :=
  isAsciiLetter b || ('0'.toUInt8 ≤ b && b ≤ '9'.toUInt8) || b == '_'.toUInt8

private def isWsByte (b : UInt8) : Bool :=
  b == ' '.toUInt8 || b == '\t'.toUInt8 || b == '\r'.toUInt8 || b == '\n'.toUInt8

private def isOptionKeyByte (b : UInt8) : Bool :=
  isWordByte b || b == '.'.toUInt8

/-- Bytes that continue an identifier (so a keyword immediately after them is not a token start). -/
private def isIdentByte (b : UInt8) : Bool :=
  isWordByte b || b == '\''.toUInt8 || b == '!'.toUInt8 || b == '?'.toUInt8 || b == '.'.toUInt8 || b ≥ 128

private def prevIsIdent (bs : ByteArray) : Nat → Bool
  | 0     => false
  | k + 1 => (bs[k]?).any isIdentByte

/-- True iff the byte immediately preceding `i` is an ASCII identifier byte (`[A-Za-z0-9_]`), as
    required for Lean interpolated-string prefixes (`s!"..."`, `m!"..."`, not negation `!"{"`). -/
private def prevIsAsciiIdent (bs : ByteArray) : Nat → Bool
  | 0     => false
  | k + 1 => (bs[k]?).any isWordByte

/-- Width of the UTF-8 sequence introduced by lead byte `b`. -/
private def utf8Width (b : UInt8) : Nat :=
  if b < 128 then 1 else if b < 0xE0 then 2 else if b < 0xF0 then 3 else 4

/-- End of the `[A-Za-z0-9_]` run starting at `i`. -/
private def wordEnd (bs : ByteArray) (i : Nat) : Nat :=
  if h : i < bs.size then
    if isWordByte bs[i] then wordEnd bs (i + 1) else i
  else i
termination_by bs.size - i

/-- Number of consecutive `#` bytes from `i`. -/
private def hashRun (bs : ByteArray) (i : Nat) : Nat :=
  if h : i < bs.size then
    if bs[i] == '#'.toUInt8 then hashRun bs (i + 1) + 1 else 0
  else 0
termination_by bs.size - i

private def wordText (bs : ByteArray) (i e : Nat) : String :=
  match String.fromUTF8? (bs.extract i e) with
  | some t => t
  | none   => ""

/-- Skip whitespace, `--` line comments, and nested `/- ... -/` block comments between `set_option`
    and its option key. Terminates structurally on `bs.size - i`. -/
private def skipWsAndComments (bs : ByteArray) (i : Nat) (mode : SkipMode) (depth : Nat) : Nat :=
  if h : i < bs.size then
    let b := bs[i]
    match mode with
    | .ws =>
      if isWsByte b then skipWsAndComments bs (i + 1) .ws 0
      else if b == '-'.toUInt8 && byteIs bs (i + 1) '-' then
        skipWsAndComments bs (i + 2) .lineComment 0
      else if b == '/'.toUInt8 && byteIs bs (i + 1) '-' then
        skipWsAndComments bs (i + 2) .blockComment 1
      else i
    | .lineComment =>
      if b == '\n'.toUInt8 then skipWsAndComments bs (i + 1) .ws 0
      else skipWsAndComments bs (i + 1) .lineComment 0
    | .blockComment =>
      if byteIs bs i '-' && byteIs bs (i + 1) '/' then
        if depth ≤ 1 then skipWsAndComments bs (i + 2) .ws 0
        else skipWsAndComments bs (i + 2) .blockComment (depth - 1)
      else if byteIs bs i '/' && byteIs bs (i + 1) '-' then
        skipWsAndComments bs (i + 2) .blockComment (depth + 1)
      else skipWsAndComments bs (i + 1) .blockComment depth
  else i
termination_by bs.size - i

/-- Read a Lean option key (`[A-Za-z0-9_.]` plus `«...»` guillemet-escaped identifier segments,
    stripping the guillemet delimiters) starting at `i`. Terminates structurally on `bs.size - i`. -/
private def readOptionKeyLoop (bs : ByteArray) (i : Nat) (mode : OptKeyMode) (out : ByteArray) :
    ByteArray :=
  if h : i < bs.size then
    let b := bs[i]
    match mode with
    | .plain =>
      if isOptionKeyByte b then
        readOptionKeyLoop bs (i + 1) .plain (out.push b)
      else if b == 0xC2 && bs[i + 1]? == some 0xAB then
        readOptionKeyLoop bs (i + 2) .guillemet out
      else out
    | .guillemet =>
      if b == 0xC2 && bs[i + 1]? == some 0xBB then
        readOptionKeyLoop bs (i + 2) .plain out
      else
        readOptionKeyLoop bs (i + 1) .guillemet (out.push b)
  else out
termination_by bs.size - i

private def readOptionKey (bs : ByteArray) (i : Nat) : String :=
  match String.fromUTF8? (readOptionKeyLoop bs i .plain ByteArray.empty) with
  | some t => t
  | none   => ""

/-- Classification of a single leading byte in `.code` mode (closed sum + table lookup, avoiding
    raw-scalar `if`/`else if` chains). -/
private inductive CodeByteKind where
  | dash
  | slash
  | backslash
  | lbrace
  | rbrace
  | bang
  | dquote
  | squote
  | rawPrefix
  | hash
  | utf8C2
  | alpha
  | other

private def codeByteTable : List (UInt8 × CodeByteKind) := [
  ('-'.toUInt8,  .dash),
  ('/'.toUInt8,  .slash),
  ('\\'.toUInt8, .backslash),
  ('{'.toUInt8,  .lbrace),
  ('}'.toUInt8,  .rbrace),
  ('!'.toUInt8,  .bang),
  ('"'.toUInt8,  .dquote),
  ('\''.toUInt8, .squote),
  ('r'.toUInt8,  .rawPrefix),
  ('#'.toUInt8,  .hash),
  (0xC2,         .utf8C2)
]

private def classifyCodeByte (b : UInt8) : CodeByteKind :=
  match codeByteTable.lookup b with
  | some k => k
  | none   => if isAsciiLetter b then .alpha else .other

private def checkLexicalWord (role : ModuleSourceRole) (modName : NonEmptyText)
    (bs : ByteArray) (i : Nat) : List SourceFinding :=
  let e := wordEnd bs i
  let w := wordText bs i e
  if w == "set_option" then
    let keyStart := skipWsAndComments bs e .ws 0
    let opt := readOptionKey bs keyStart
    match classifySetOption role opt with
    | some .budgetOverride =>
      [mkFinding .budgetOverride modName
        s!"resource-budget `set_option {opt}` override (byte {i}) is forbidden"]
    | some .disallowedCommand =>
      let label := if opt.isEmpty then "set_option" else s!"set_option {opt}"
      [mkFinding .disallowedCommand modName
        s!"command token '{label}' (byte {i}) is not allowed in a {roleLabel role} module"]
    | some .compressedGolfSyntax | none => []
  else
    match classifyCommandWord role w with
    | some .budgetOverride =>
      [mkFinding .budgetOverride modName
        s!"resource-budget command token '{w}' (byte {i}) is forbidden"]
    | some .disallowedCommand =>
      [mkFinding .disallowedCommand modName
        s!"command token '{w}' (byte {i}) is not allowed in a {roleLabel role} module"]
    | some .compressedGolfSyntax | none => []

/-- Comment/string/raw-string/interpolation/guillemet-aware lexical scan for `role`.
    Finds every `#<word>` command token (excluding `#[`, `#v[`, and bit-vector literals `5#8`),
    `set_option` (classifying budget vs. weakening vs. role-disallowed option keys),
    `unlock_limits`, `run_*`, `initialize`, `builtin_initialize`, `*simproc*`, and (in
    `.prodCoreOrShell`) `macro`/`macro_rules`/`elab`/`elab_rules`.
    Terminates structurally on remaining bytes (`bs.size - i`, zero arbitrary fuel). -/
private def scanSourceForRole (role : ModuleSourceRole) (modName : NonEmptyText)
    (bs : ByteArray) : List SourceFinding :=
  let rec go (i : Nat) (mode : ScanMode) (depth : Nat)
      (interpStack : List Nat) (acc : List SourceFinding) : List SourceFinding :=
    if h : i < bs.size then
      let b := bs[i]
      match mode with
      | .lineComment =>
        go (i + 1) (if b == '\n'.toUInt8 then .code else .lineComment) 0 interpStack acc
      | .blockComment =>
        if byteIs bs i '-' && byteIs bs (i + 1) '/' then
          if depth ≤ 1 then go (i + 2) .code 0 interpStack acc
          else go (i + 2) .blockComment (depth - 1) interpStack acc
        else if byteIs bs i '/' && byteIs bs (i + 1) '-' then
          go (i + 2) .blockComment (depth + 1) interpStack acc
        else go (i + 1) .blockComment depth interpStack acc
      | .string =>
        match classifyCodeByte b with
        | .backslash => go (i + 2) .string 0 interpStack acc
        | .dquote    => go (i + 1) .code 0 interpStack acc
        | _          => go (i + 1) .string 0 interpStack acc
      | .interpString =>
        match classifyCodeByte b with
        | .backslash => go (i + 2) .interpString 0 interpStack acc
        | .dquote    => go (i + 1) .code 0 interpStack acc
        | .lbrace    => go (i + 1) .code 0 (0 :: interpStack) acc
        | _          => go (i + 1) .interpString 0 interpStack acc
      | .rawString =>
        if b == '"'.toUInt8 && (List.range depth).all (fun k => byteIs bs (i + 1 + k) '#') then
          go (i + 1 + depth) .code 0 interpStack acc
        else go (i + 1) .rawString depth interpStack acc
      | .charEscape =>
        go (i + 1) (if b == '\''.toUInt8 then .code else .charEscape) 0 interpStack acc
      | .guillemetIdent =>
        if b == 0xC2 && bs[i + 1]? == some 0xBB then go (i + 2) .code 0 interpStack acc
        else go (i + 1) .guillemetIdent 0 interpStack acc
      | .code =>
        match classifyCodeByte b with
        | .dash =>
          if byteIs bs (i + 1) '-' then go (i + 2) .lineComment 0 interpStack acc
          else go (i + 1) .code 0 interpStack acc
        | .slash =>
          if byteIs bs (i + 1) '-' then go (i + 2) .blockComment 1 interpStack acc
          else go (i + 1) .code 0 interpStack acc
        | .lbrace =>
          let stk' := match interpStack with | d :: rest => (d + 1) :: rest | [] => []
          go (i + 1) .code 0 stk' acc
        | .rbrace =>
          match interpStack with
          | 0 :: rest       => go (i + 1) .interpString 0 rest acc
          | (d + 1) :: rest => go (i + 1) .code 0 (d :: rest) acc
          | []              => go (i + 1) .code 0 [] acc
        | .bang =>
          if prevIsAsciiIdent bs i && byteIs bs (i + 1) '"' then
            go (i + 2) .interpString 0 interpStack acc
          else go (i + 1) .code 0 interpStack acc
        | .dquote => go (i + 1) .string 0 interpStack acc
        | .squote =>
          if !prevIsIdent bs i then
            if byteIs bs (i + 1) '\\' then go (i + 3) .charEscape 0 interpStack acc
            else
              match bs[i + 1]? with
              | some lead =>
                if byteIs bs (i + 1 + utf8Width lead) '\'' then
                  go (i + 2 + utf8Width lead) .code 0 interpStack acc
                else go (i + 1) .code 0 interpStack acc
              | none => go (i + 1) .code 0 interpStack acc
          else go (i + 1) .code 0 interpStack acc
        | .rawPrefix =>
          if !prevIsIdent bs i && byteIs bs (i + 1 + hashRun bs (i + 1)) '"' then
            let hashes := hashRun bs (i + 1)
            go (i + 2 + hashes) .rawString hashes interpStack acc
          else if !prevIsIdent bs i then
            go (i + 1) .code 0 interpStack ((checkLexicalWord role modName bs i).reverse ++ acc)
          else go (i + 1) .code 0 interpStack acc
        | .hash =>
          let acc' :=
            match bs[i + 1]? with
            | some c =>
              if isAsciiLetter c then
                let e := wordEnd bs (i + 1)
                let w := wordText bs (i + 1) e
                if w == "v" && byteIs bs e '[' then acc
                else mkFinding .disallowedCommand modName
                  s!"command token '#{w}' (byte {i}) is not allowed in a {roleLabel role} module" :: acc
              else acc
            | none => acc
          go (i + 1) .code 0 interpStack acc'
        | .utf8C2 =>
          if bs[i + 1]? == some 0xAB then go (i + 2) .guillemetIdent 0 interpStack acc
          else go (i + 1) .code 0 interpStack acc
        | .alpha =>
          let acc' :=
            if !prevIsIdent bs i then (checkLexicalWord role modName bs i).reverse ++ acc
            else acc
          go (i + 1) .code 0 interpStack acc'
        | .backslash | .other => go (i + 1) .code 0 interpStack acc
    else acc
  termination_by bs.size - i
  go 0 .code 0 [] []

/-! ### Section 5: Role-Aware Source Command Entrypoint -/

/-- Inspect every top-level command in a `.lean` source file under `role` using Lean's real parser
    (`Lean.Parser.parseCommand`) plus a comment/string/raw-string/interpolation/guillemet-aware
    lexical scan. Terminates structurally on remaining input bytes (zero arbitrary fuel). -/
def checkSourceCommandsForRole (role : ModuleSourceRole) (env : Lean.Environment)
    (modName : NonEmptyText) (inputCtx : Lean.Parser.InputContext)
    (initState : Lean.Parser.ModuleParserState) : List SourceFinding :=
  let pmctx : Lean.Parser.ParserModuleContext := { env := env, options := {} }
  let bytes := inputCtx.inputString.toUTF8
  let totalBytes := bytes.size
  let lexical := (scanSourceForRole role modName bytes).reverse
  let rec go (st : Lean.Parser.ModuleParserState) (acc : List SourceFinding) : List SourceFinding :=
    if _hlt : st.pos.byteIdx < totalBytes then
      let (cmd, st', msgs) := Lean.Parser.parseCommand inputCtx pmctx st {}
      let found : List SourceFinding :=
        if msgs.hasErrors || cmd.hasMissing then []
        else inspectCommandSyntax role modName cmd ++
          inspectCompressedGolf inputCtx.fileMap modName false cmd
      let acc1 := found.reverse ++ acc
      if _hprog : st.pos.byteIdx < st'.pos.byteIdx then
        go st' acc1
      else
        if cmd.getKind == ``Lean.Parser.Command.eoi then acc1
        else
          mkFinding .disallowedCommand modName
            s!"Lean parser stalled at byte {st.pos.byteIdx}" :: acc1
    else
      acc
  termination_by totalBytes - st.pos.byteIdx
  decreasing_by omega
  (go initState []).reverse ++ lexical

/-! ### Section 6: Kernel-Checked Policy Theorems -/

@[simp] theorem toViolationWithTags_budget (budgetTag evalTag golfTag : TypeDoctrine.ViolationTag)
    (modName detail : NonEmptyText) :
    (SourceFinding.mk .budgetOverride modName detail).toViolationWithTags
      budgetTag evalTag golfTag =
      { tag := budgetTag, target := modName, detail := detail } := rfl

@[simp] theorem toViolationWithTags_disallowed
    (budgetTag evalTag golfTag : TypeDoctrine.ViolationTag) (modName detail : NonEmptyText) :
    (SourceFinding.mk .disallowedCommand modName detail).toViolationWithTags
      budgetTag evalTag golfTag =
      { tag := evalTag, target := modName, detail := detail } := rfl

@[simp] theorem toViolationWithTags_compressedGolf
    (budgetTag evalTag golfTag : TypeDoctrine.ViolationTag) (modName detail : NonEmptyText) :
    (SourceFinding.mk .compressedGolfSyntax modName detail).toViolationWithTags
      budgetTag evalTag golfTag =
      { tag := golfTag, target := modName, detail := detail } := rfl

/-- Stripping a leading `"weak."` prefix leaves `canonicalOptionName` invariant for every option. -/
@[simp] theorem canonicalOptionName_weak_prefix (opt : String) :
    canonicalOptionName ("weak." ++ opt) = canonicalOptionName opt := by
  simp [canonicalOptionName, String.toList_append, stripWeakChars]

/-- Any `weak.`-prefixed alias of a budget option is itself a budget option. -/
@[simp] theorem isBudgetOptionName_weak_prefix (opt : String) :
    isBudgetOptionName ("weak." ++ opt) = isBudgetOptionName opt := by
  simp [isBudgetOptionName]

/-- Any resource-budget option classifies as `.budgetOverride` regardless of `ModuleSourceRole`. -/
@[simp] theorem classifySetOption_budget_independent_of_role (role : ModuleSourceRole)
    (opt : String) (h : isBudgetOptionName opt = true) :
    classifySetOption role opt = some .budgetOverride := by
  simp [classifySetOption, classifyOptionKey, h]

/-- Every canonical budget option (and its `weak.`-prefixed alias) is recognized by
    `isBudgetOptionName`. -/
theorem budgetOptionNames_detected :
    ∀ opt ∈ budgetOptionNames,
      isBudgetOptionName opt = true ∧ isBudgetOptionName ("weak." ++ opt) = true := by
  decide

/-- In `.metaLib`, every resource-budget option (bare and `weak.`-prefixed) and `unlock_limits`
    are refused as `.budgetOverride`, every execution keyword (`run_cmd`, `run_meta`, `run_elab`,
    `run_tac`, `initialize`, `builtin_initialize`, `*simproc*`) is refused as `.disallowedCommand`,
    every checking-weakening option is refused as `.disallowedCommand`, and `#eval`/`#guard`/
    `#check`/`#print`/`initialize` AST kinds remain outside `isAllowedCommandKind .metaLib`. -/
theorem metaLib_forbids_budget_and_eval :
    (∀ opt ∈ budgetOptionNames,
      classifySetOption .metaLib opt = some .budgetOverride ∧
      classifySetOption .metaLib ("weak." ++ opt) = some .budgetOverride) ∧
    (∀ opt ∈ weakeningOptionNames,
      classifySetOption .metaLib opt = some .disallowedCommand) ∧
    classifyCommandWord .metaLib "unlock_limits" = some .budgetOverride ∧
    (∀ w ∈ alwaysForbiddenExecWords,
      classifyCommandWord .metaLib w = some .disallowedCommand) ∧
    isAllowedCommandKind .metaLib ``Lean.Parser.Command.eval = false ∧
    isAllowedCommandKind .metaLib ``Lean.Parser.Command.guardCmd = false ∧
    isAllowedCommandKind .metaLib ``Lean.Parser.Command.check = false ∧
    isAllowedCommandKind .metaLib ``Lean.Parser.Command.print = false ∧
    isAllowedCommandKind .metaLib ``Lean.Parser.Command.initialize = false := by
  decide

/-- `.prodCoreOrShell` refuses every DSL/metaprogramming command syntax kind (`syntax`,
    `syntaxAbbrev`, `declare_syntax_cat`, `macro`, `macro_rules`, `elab`, `elab_rules`, `notation`,
    `mixfix`) and every meta-definition lexical keyword (`macro`, `macro_rules`, `elab`,
    `elab_rules`), whereas `.metaLib` allows them. -/
theorem prodCoreOrShell_forbids_syntax_elab :
    (∀ k ∈ metaLibExtraCommandKinds,
      isAllowedCommandKind .prodCoreOrShell k = false ∧
      isAllowedCommandKind .metaLib k = true) ∧
    (∀ w ∈ prodOnlyMetaWords,
      classifyCommandWord .prodCoreOrShell w = some .disallowedCommand ∧
      classifyCommandWord .metaLib w = none) := by
  decide

/-- Every AST command kind allowed in `.prodCoreOrShell` is also allowed in `.metaLib`. -/
theorem prodCoreOrShell_allowed_subset_metaLib (k : SyntaxNodeKind)
    (h : isAllowedCommandKind .prodCoreOrShell k = true) :
    isAllowedCommandKind .metaLib k = true := by
  simp [isAllowedCommandKind] at h ⊢
  exact Or.inl h

end AspergillusV2.SourceDoctrine
