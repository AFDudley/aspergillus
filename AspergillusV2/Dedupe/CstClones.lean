import Lean
import AspergillusV2.Types.Values
import AspergillusV2.Types.Values.Count
import AspergillusV2.Dedupe.AntiUnify

/-!
  Engine 5: Pure, total, deterministic rolling Merkle-subtree Type-2 clone hashing over parsed
  `Lean.Syntax` CST blocks (`AspergillusV2.Dedupe.CstClones`).

  Targets:
  - `tacticBlock`: `by ...` tactic blocks (`Lean.Parser.Term.byTactic`).
  - `fixtureBuilder`: top-level test/fixture builder commands (`Lean.Parser.Command.declaration`
    carrying `def`/`abbrev` bodies in test/fixture contexts or `do` blocks).

  Type-2 normalization:
  - Completely strips `Lean.SourceInfo` trivia (whitespace, comments, line/column offsets).
  - Canonicalizes locally bound unqualified identifiers (introduced via `let`, `have`, `intro`,
    `fun`, `for`, `←`, explicit/implicit/simple binders, `match`/`cases`/`rcases`/`obtain`
    patterns, and the command's own `declId` in `fixtureBuilder` commands) to sequential
    placeholders (`$v0`, `$v1`, ... and `$decl`) in deterministic first-occurrence order.
  - Preserves keywords, syntax node kinds, qualified names, tactic names, and all literals verbatim.
  - Groups by 64-bit rolling Merkle hash AND verifies exact canonical string equality so hash
    collisions can never cause a false positive.

  Invariants:
  - Zero `IO`, zero `Lean.Json`, zero `partial`, zero `unsafe`, zero `sorry`, zero fuel,
    zero `!`/`getD`/`headD`/`getLastD`/`getDM`/`panic*`/`outOfBounds`, zero raw primitives in
    any `structure` or `inductive` field, standard axioms only.
-/

namespace AspergillusV2.Dedupe.CstClones

open Lean
open AspergillusV2.Types.Values
open AspergillusV2.Dedupe.AntiUnify

/-! ### Section 1: Constants & Closed Domain Types (Zero Raw Primitives) -/

/-- Default minimum CST node count for `by ...` tactic-block Type-2 clones (excludes trivial
    one-liners like `by rfl`, `by decide`, `by simp`, `by omega`). -/
def defaultMinTacticCstNodes : Nat := 12

/-- Default minimum CST node count for `fixtureBuilder` command Type-2 clones. -/
def defaultMinFixtureCstNodes : Nat := 24

/-- Closed category of CST block scanned by Engine 5. -/
inductive CstBlockKind where
  | tacticBlock
  | fixtureBuilder
  deriving Repr, BEq, DecidableEq

namespace CstBlockKind

def code : CstBlockKind → NonEmptyText
  | .tacticBlock    => NonEmptyText.ofLiteral "tacticBlock"
  | .fixtureBuilder => NonEmptyText.ofLiteral "fixtureBuilder"

end CstBlockKind

/-- One concrete CST source span belonging to a Type-2 clone group. -/
structure CstCloneSite where
  filePath  : NonEmptyText
  declName  : NonEmptyText
  startByte : ByteOffset
  endByte   : ByteOffset
  deriving Repr, BEq, DecidableEq

/-- One extracted Type-2-normalized CST block ready for cross-file clone bucketing. -/
structure CstBlockEntry where
  blockKind  : CstBlockKind
  site       : CstCloneSite
  merkleHash : FiniteCount
  cstNodes   : PosNat
  canonical  : NonEmptyText
  deriving Repr, BEq, DecidableEq

/-- Proof-carrying Engine 5 Type-2 CST clone group:
    - `first`, `second`, `rest` guarantee ≥ 2 distinct sites by construction.
    - `cstNodes : PosNat` guarantees positive CST node count.
    - `estimatedSavings : PosNat` guarantees `(sites.length - 1) * cstNodes > 0`. -/
structure CstCloneGroup where
  blockKind        : CstBlockKind
  merkleHash       : FiniteCount
  cstNodes         : PosNat
  estimatedSavings : PosNat
  first            : CstCloneSite
  second           : CstCloneSite
  rest             : List CstCloneSite
  deriving Repr, BEq, DecidableEq

namespace CstCloneGroup

/-- All clone sites in `g` (always length ≥ 2 by construction). -/
def sites (g : CstCloneGroup) : List CstCloneSite :=
  g.first :: g.second :: g.rest

@[simp] theorem sites_eq (g : CstCloneGroup) :
    g.sites = g.first :: g.second :: g.rest := rfl

@[simp] theorem sites_length_eq (g : CstCloneGroup) :
    g.sites.length = 2 + g.rest.length := by
  simp [sites]; omega

end CstCloneGroup

/-- Output summary of Engine 5 (`analyzeCstClones`), keeping tactic-block and fixture-builder
    clones cleanly partitioned. -/
structure CstCloneReport where
  scannedFiles  : FiniteCount
  scannedBlocks : FiniteCount
  tacticClones  : List CstCloneGroup
  fixtureClones : List CstCloneGroup
  deriving Repr, BEq, DecidableEq

/-! ### Section 2: Type-2 Local Binder Canonicalization State -/

/-- Pure canonicalization scope tuple: `(renames, nextIdx, ownDeclName)`. -/
private abbrev CanonScope := Std.HashMap String String × Nat × Option String

private def emptyScope (ownDecl : Option String := none) : CanonScope :=
  ({}, 0, ownDecl)

private def isSimpleBinderIdent (nm : Name) : Option String :=
  match nm with
  | .str .anonymous s =>
    if s.isEmpty || s == "_" then none else some s
  | _ => none

private def registerBinderName (sc : CanonScope) (nm : Name) : CanonScope :=
  match isSimpleBinderIdent nm with
  | none => sc
  | some s =>
    let (m, nxt, own) := sc
    if m.contains s then sc
    else (m.insert s s!"$v{nxt}", nxt + 1, own)

private def lookupIdentToken (sc : CanonScope) (nm : Name) : String :=
  let (m, _, own) := sc
  match nm with
  | .str .anonymous s =>
    if own == some s then "$decl"
    else
      match m[s]? with
      | some canon => canon
      | none       => s
  | other => other.toString

/-- Node kinds whose identifier children introduce new local variables/hypotheses. -/
private def isBinderIntroKind (k : SyntaxNodeKind) : Bool :=
  k == ``Lean.Parser.Term.letIdDecl ||
  k == `Lean.Parser.Term.haveIdDecl ||
  k == ``Lean.Parser.Term.explicitBinder ||
  k == ``Lean.Parser.Term.implicitBinder ||
  k == `Lean.Parser.Term.simpleBinder ||
  k == ``Lean.Parser.Term.funBinder ||
  k == ``Lean.Parser.Term.doIdDecl ||
  k == ``Lean.Parser.Term.doForDecl ||
  k == `Lean.Parser.Term.doLetExpr ||
  k == `Lean.Parser.Term.letPatDecl ||
  k == `Lean.Parser.Term.binderIdent ||
  k == `Lean.Parser.Tactic.tacticIntro ||
  k == `Lean.Parser.Tactic.rintro ||
  k == `Lean.Parser.Tactic.rcasesPatLo ||
  k == `Lean.Parser.Tactic.tacticObtain ||
  k == `Lean.Parser.Tactic.inductionAltLHS ||
  k == `Lean.Parser.Tactic.case

/-- Node kinds representing literal tokens (preserved verbatim in Type-2 hashing). -/
private def isLiteralNodeKind (k : SyntaxNodeKind) : Bool :=
  k == numLitKind ||
  k == strLitKind ||
  k == charLitKind ||
  k == scientificLitKind ||
  k == interpolatedStrKind

/-- Node kinds representing `let`/`have`/`doIdDecl`-like syntax where the first identifier slot
    introduces a binder (not the RHS expression after `:=` or `←`). -/
private def isLeadingBinderKind (k : SyntaxNodeKind) : Bool :=
  k == ``Lean.Parser.Term.letIdDecl ||
  k == `Lean.Parser.Term.haveIdDecl ||
  k == ``Lean.Parser.Term.doIdDecl ||
  k == ``Lean.Parser.Term.doForDecl

private def isValueSepAtom : Syntax → Bool
  | .atom _ v => v == ":=" || v == "←" || v == "<-" || v == "in" || v == ":"
  | _         => false

/-- Extract simple local binder identifiers from a syntax subtree (terminates strictly on
    `sizeOf stx`). Stops before value separators (`:=`, `←`, `:`, `in`) when scanning leading
    binder clauses so RHS variables are not falsely treated as newly bound. -/
private def collectBinderNamesGo (stopAtSep : Bool) (stx : Syntax) (sc : CanonScope) : CanonScope :=
  match stx with
  | .ident _ _ val _ => registerBinderName sc val
  | .node _ kind args =>
    if isLiteralNodeKind kind || kind == ``Lean.Parser.Term.byTactic then sc
    else
      let (_, scEnd) :=
        args.attach.foldl (init := (false, sc)) fun (stopped, cur) ⟨a, _⟩ =>
          if stopped then (true, cur)
          else if stopAtSep && isValueSepAtom a then (true, cur)
          else (false, collectBinderNamesGo stopAtSep a cur)
      scEnd
  | _ => sc
termination_by sizeOf stx
decreasing_by
  have := Array.sizeOf_lt_of_mem ‹_›
  simp_wf
  omega

/-- Pre-scan a block's syntax tree in deterministic left-to-right order to register all locally
    bound unqualified identifiers introduced inside binder syntax positions. -/
private def collectLocalBinders (stx : Syntax) (sc : CanonScope) : CanonScope :=
  match stx with
  | .node _ kind args =>
    let sc1 :=
      if isBinderIntroKind kind then
        if isLeadingBinderKind kind then
          match args[0]? with
          | some firstArg => collectBinderNamesGo true firstArg sc
          | none          => sc
        else if kind == ``Lean.Parser.Term.explicitBinder || kind == ``Lean.Parser.Term.implicitBinder then
          match args[1]? with
          | some namesArg => collectBinderNamesGo true namesArg sc
          | none          => sc
        else if kind == `Lean.Parser.Tactic.tacticIntro then
          match args[1]? with
          | some namesArg => collectBinderNamesGo false namesArg sc
          | none          => sc
        else if kind == `Lean.Parser.Term.simpleBinder || kind == ``Lean.Parser.Term.funBinder then
          collectBinderNamesGo true stx sc
        else
          -- `rcases`/`obtain`/`rintro`/`letPatDecl`/`case`/`inductionAltLHS`
          match args[1]? with
          | some patArg => collectBinderNamesGo true patArg sc
          | none        => collectBinderNamesGo true stx sc
      else sc
    args.attach.foldl (init := sc1) fun cur ⟨a, _⟩ =>
      collectLocalBinders a cur
  | _ => sc
termination_by sizeOf stx
decreasing_by
  all_goals first
    | (have := Array.sizeOf_lt_of_mem (by assumption); simp_wf; omega)
    | (match h : args[0]? with | some _ => skip | none => skip)

/-- Extract the unqualified declaration name from a `Lean.Parser.Command.declaration` node. -/
private def findDeclIdName : Syntax → Option String
  | .node _ kind args =>
    if kind == ``Lean.Parser.Command.declId then
      match args[0]? with
      | some (Syntax.ident _ _ val _) =>
        match val with
        | .str _ s => if s.isEmpty then none else some s
        | _        => none
      | _ => none
    else
      args.attach.findSome? fun ⟨a, _⟩ => findDeclIdName a
  | _ => none
termination_by stx => sizeOf stx
decreasing_by
  have := Array.sizeOf_lt_of_mem ‹_›
  simp_wf
  omega

/-- Detect whether a `declaration` command carries a `def`/`abbrev`/`private def` header
    (excluding `theorem`/`lemma`/`structure`/`inductive`/`class`/`instance`). -/
private def isDefLikeDeclaration (stx : Syntax) : Bool :=
  match stx with
  | .node _ kind args =>
    if kind == ``Lean.Parser.Command.declaration then
      args.any fun a =>
        match a with
        | .node _ ak _ =>
          ak == ``Lean.Parser.Command.definition ||
          ak == ``Lean.Parser.Command.abbrev
        | _ => false
    else false
  | _ => false

/-- Detect whether a syntax subtree contains a `do` block (`Lean.Parser.Term.do`). -/
private def containsDoBlock (stx : Syntax) : Bool :=
  match stx with
  | .node _ kind args =>
    if kind == ``Lean.Parser.Term.do then true
    else args.attach.any fun ⟨a, _⟩ => containsDoBlock a
  | _ => false
termination_by sizeOf stx
decreasing_by
  have := Array.sizeOf_lt_of_mem ‹_›
  simp_wf
  omega

private def hasSubstr (haystack needle : String) : Bool :=
  (haystack.splitOn needle).length ≥ 2

/-- Detect whether a file path or declaration name indicates test/fixture builder code. -/
private def isFixtureContext (filePath : String) (declName : String) (stx : Syntax) : Bool :=
  let lowerPath := filePath.toLower
  let lowerDecl := declName.toLower
  hasSubstr lowerPath "test" ||
  hasSubstr lowerPath "fixture" ||
  hasSubstr lowerDecl "fixture" ||
  lowerDecl.startsWith "mk" ||
  lowerDecl.startsWith "run" && containsDoBlock stx

/-! ### Section 3: Rolling Merkle-Subtree Type-2 Hasher (Zero Trivia, Exact Canonical Key) -/

/-- Compute `(merkleHash, cstNodeCount, canonicalString)` over `stx` under Type-2 binder scope `sc`.
    Completely ignores `SourceInfo` trivia (whitespace, comments, line numbers) and empty `null`
    wrappers while preserving keywords, command/tactic structure, qualified names, and literals.
    Terminates strictly on `sizeOf stx` (zero fuel, zero `partial`). -/
private def hashAndCanonSyntax (sc : CanonScope) (stx : Syntax) : UInt64 × Nat × String :=
  match stx with
  | .missing => (0x7001, 0, "")
  | .atom _ val =>
    let h := mix64 0x7002 (hash val)
    (h, 1, s!"A{val.length}:{val}")
  | .ident _ _ val _ =>
    let tok := lookupIdentToken sc val
    let h := mix64 0x7003 (hash tok)
    (h, 1, s!"I{tok.length}:{tok}")
  | .node _ kind args =>
    if kind == nullKind && args.isEmpty then
      (0x7004, 0, "")
    else if isLiteralNodeKind kind then
      -- Preserve literal text exactly (stripping only SourceInfo trivia).
      let (childHashes, childCnt, childKeys) :=
        args.attach.foldl (init := (([] : List UInt64), 0, ([] : List String)))
          fun (hs, cnt, ks) ⟨a, _⟩ =>
            let (ha, na, ka) := hashAndCanonSyntax sc a
            (ha :: hs, cnt + na, ka :: ks)
      let baseH := mix64 0x7005 (hashName64 kind)
      let h := hashList64 baseH childHashes.reverse
      let key := s!"L({kind.toString})[{",".intercalate childKeys.reverse}]"
      (h, 1 + childCnt, key)
    else
      -- For `declaration` nodes, hide the command's own `declId` name from the hash when
      -- canonicalizing `fixtureBuilder` blocks (handled by `sc.ownDecl`).
      let (childHashes, childCnt, childKeys) :=
        args.attach.foldl (init := (([] : List UInt64), 0, ([] : List String)))
          fun (hs, cnt, ks) ⟨a, _⟩ =>
            let (ha, na, ka) := hashAndCanonSyntax sc a
            if na == 0 then (hs, cnt, ks)
            else (ha :: hs, cnt + na, ka :: ks)
      let hsRev := childHashes.reverse
      let ksRev := childKeys.reverse
      let baseH := mix64 0x7006 (hashName64 kind)
      let h := hashList64 baseH hsRev
      let key := s!"N({kind.toString})[{",".intercalate ksRev}]"
      (h, 1 + childCnt, key)
termination_by sizeOf stx
decreasing_by
  all_goals
    have := Array.sizeOf_lt_of_mem ‹_›
    simp_wf
    omega

/-! ### Section 4: Extracting `CstBlockEntry` Candidates from Parsed `Lean.Syntax` Commands -/

private def mkCloneSite? (filePath : NonEmptyText) (declName : NonEmptyText)
    (src : SourceBytes) (stx : Syntax) : Option CstCloneSite :=
  match stx.getPos?, stx.getTailPos? with
  | some p, some q =>
    let rawStart := p.byteIdx
    let rawEnd := q.byteIdx
    if h : rawStart ≤ rawEnd ∧ rawEnd ≤ src.raw.size then
      have hEndMax : rawEnd ≤ maxFileBytes := Nat.le_trans h.2 src.valid
      have hStartMax : rawStart ≤ maxFileBytes := Nat.le_trans h.1 hEndMax
      some {
        filePath  := filePath
        declName  := declName
        startByte := ByteOffset.ofProof rawStart hStartMax
        endByte   := ByteOffset.ofProof rawEnd hEndMax
      }
    else none
  | _, _ => none

private def buildBlockEntry? (kind : CstBlockKind) (filePath declName : NonEmptyText)
    (src : SourceBytes) (minNodes : Nat) (initialScope : CanonScope) (stx : Syntax) :
    Option CstBlockEntry :=
  match mkCloneSite? filePath declName src stx with
  | none => none
  | some site =>
    let scope := collectLocalBinders stx initialScope
    let (h, cnt, canon) := hashAndCanonSyntax scope stx
    if hMin : 0 < cnt ∧ minNodes ≤ cnt then
      some {
        blockKind  := kind
        site       := site
        merkleHash := FiniteCount.ofUInt64 h
        cstNodes   := PosNat.ofProof cnt hMin.1
        canonical  := NonEmptyText.ofOr "<empty>" canon
      }
    else none

/-- Collect top-level binder names declared in a command's signature (before `:=` / `where`),
    so theorem/def parameters referenced inside a `by ...` tactic block canonicalize cleanly. -/
private def collectHeaderBinders (stx : Syntax) (sc : CanonScope) : CanonScope :=
  match stx with
  | .node _ kind args =>
    if kind == ``Lean.Parser.Term.byTactic || kind == ``Lean.Parser.Term.do then sc
    else
      let sc1 :=
        if kind == ``Lean.Parser.Term.explicitBinder || kind == ``Lean.Parser.Term.implicitBinder then
          match args[1]? with
          | some namesArg => collectBinderNamesGo true namesArg sc
          | none          => sc
        else sc
      args.attach.foldl (init := sc1) fun cur ⟨a, _⟩ =>
        collectHeaderBinders a cur
  | _ => sc
termination_by sizeOf stx
decreasing_by
  have := Array.sizeOf_lt_of_mem ‹_›
  simp_wf
  omega

/-- Recursively harvest all `by ...` tactic blocks (`Lean.Parser.Term.byTactic`) inside `stx`,
    terminating strictly on `sizeOf stx`. -/
private def harvestTacticBlocksGo (filePath declName : NonEmptyText) (src : SourceBytes)
    (minTacticNodes : Nat) (headerScope : CanonScope) (stx : Syntax) (acc : List CstBlockEntry) :
    List CstBlockEntry :=
  match stx with
  | .node _ kind args =>
    let acc1 :=
      if kind == ``Lean.Parser.Term.byTactic then
        match buildBlockEntry? .tacticBlock filePath declName src minTacticNodes headerScope stx with
        | some entry => entry :: acc
        | none       => acc
      else acc
    args.attach.foldl (init := acc1) fun cur ⟨a, _⟩ =>
      harvestTacticBlocksGo filePath declName src minTacticNodes headerScope a cur
  | _ => acc
termination_by sizeOf stx
decreasing_by
  have := Array.sizeOf_lt_of_mem ‹_›
  simp_wf
  omega

/-- True iff `rhs` is a trivial identifier or single-function call with only ident/literal args
    (i.e. already a 1-line delegation rather than a duplicated fixture builder body). -/
def isTrivialCallRhs : Syntax → Bool
  | .ident .. => true
  | .node _ kind args =>
    if kind == ``Lean.Parser.Term.app then
      match (args[0]? : Option Syntax), (args[1]? : Option Syntax) with
      | some (.ident ..), some (.node _ `null callArgs) =>
        callArgs.all fun
          | .ident .. => true
          | .node _ ak _ => ak == numLitKind || ak == strLitKind || ak == charLitKind
          | _ => false
      | _, _ => false
    else if kind == ``Lean.Parser.Term.paren then
      match _h1 : (args[1]? : Option Syntax) with
      | some inner => isTrivialCallRhs inner
      | none       => false
    else false
  | _ => false
termination_by stx => sizeOf stx
decreasing_by
  have hmem : inner ∈ args := Array.mem_of_getElem? _h1
  have := Array.sizeOf_lt_of_mem hmem
  simp_wf; omega

/-- True iff `cmd` is a `def`/`abbrev` whose `declValSimple` RHS is already a trivial 1-line
    delegation (`f` or `f arg1 arg2 ...`). -/
private def isDelegationDeclaration (cmd : Syntax) : Bool :=
  match cmd with
  | .node _ kind args =>
    if kind == ``Lean.Parser.Command.declaration then
      args.any fun a =>
        match a with
        | .node _ ak defArgs =>
          if ak == ``Lean.Parser.Command.definition || ak == ``Lean.Parser.Command.abbrev then
            defArgs.any fun da =>
              match da with
              | .node _ `Lean.Parser.Command.declValSimple valArgs =>
                match (valArgs[1]? : Option Syntax) with
                | some rhs => isTrivialCallRhs rhs
                | none     => false
              | _ => false
          else false
        | _ => false
    else false
  | _ => false

/-- Extract Type-2-hashed `tacticBlock` and `fixtureBuilder` `CstBlockEntry` records from one
    parsed top-level Lean command (`Lean.Parser.parseCommand` output). -/
def extractCstBlocksFromCommand (filePath : NonEmptyText) (src : SourceBytes) (cmd : Syntax)
    (minTacticNodes : Nat := defaultMinTacticCstNodes)
    (minFixtureNodes : Nat := defaultMinFixtureCstNodes) : List CstBlockEntry :=
  let declStr := match findDeclIdName cmd with | some s => s | none => "<cmd>"
  let declName := NonEmptyText.ofOr "<cmd>" declStr
  let headerScope := collectHeaderBinders cmd (emptyScope none)
  let tacticEntries :=
    (harvestTacticBlocksGo filePath declName src minTacticNodes headerScope cmd []).reverse
  let fixtureEntries :=
    if isDefLikeDeclaration cmd && !isDelegationDeclaration cmd &&
        isFixtureContext filePath.raw declStr cmd then
      let ownDecl := findDeclIdName cmd
      (buildBlockEntry? .fixtureBuilder filePath declName src minFixtureNodes (emptyScope ownDecl) cmd).toList
    else []
  fixtureEntries ++ tacticEntries

/-! ### Section 5: Pure Grouping, Verification & Report Construction -/

private def cloneSiteLe (a b : CstCloneSite) : Bool :=
  a.filePath.raw < b.filePath.raw ||
  (a.filePath.raw == b.filePath.raw &&
    (a.startByte.val < b.startByte.val ||
      (a.startByte.val == b.startByte.val &&
        (a.endByte.val < b.endByte.val ||
          (a.endByte.val == b.endByte.val && a.declName.raw ≤ b.declName.raw)))))

private def dedupSites (sites : List CstCloneSite) : List CstCloneSite :=
  let sorted := sites.mergeSort cloneSiteLe
  let (_, acc) :=
    sorted.foldl (init := (({} : Std.HashSet (String × Nat × Nat)), ([] : List CstCloneSite)))
      fun (seen, out) s =>
        let k := (s.filePath.raw, s.startByte.val, s.endByte.val)
        if seen.contains k then (seen, out)
        else (seen.insert k, s :: out)
  acc.reverse

private def cloneGroupLe (a b : CstCloneGroup) : Bool :=
  a.estimatedSavings.val > b.estimatedSavings.val ||
  (a.estimatedSavings.val == b.estimatedSavings.val &&
    (a.cstNodes.val > b.cstNodes.val ||
      (a.cstNodes.val == b.cstNodes.val &&
        (a.sites.length > b.sites.length ||
          (a.sites.length == b.sites.length && cloneSiteLe a.first b.first)))))

private def buildGroupFromBucket (kind : CstBlockKind) (bucket : List CstBlockEntry) :
    List CstCloneGroup :=
  if bucket.length < 2 then []
  else
    let byCanon : Std.HashMap String (FiniteCount × PosNat × List CstCloneSite) :=
      bucket.foldl (init := {}) fun m e =>
        match m[e.canonical.raw]? with
        | none => m.insert e.canonical.raw (e.merkleHash, e.cstNodes, [e.site])
        | some (h, sz, ss) => m.insert e.canonical.raw (h, sz, e.site :: ss)
    byCanon.toList.filterMap fun (_, (h, sz, rawSites)) =>
      match hSites : dedupSites rawSites with
      | s1 :: s2 :: sRest =>
        let sites := s1 :: s2 :: sRest
        let sav := (sites.length - 1) * sz.val
        have hSavPos : 0 < sav := Nat.mul_pos (by simp [sites]) sz.valid
        some {
          blockKind        := kind
          merkleHash       := h
          cstNodes         := sz
          estimatedSavings := PosNat.ofProof sav hSavPos
          first            := s1
          second           := s2
          rest             := sRest
        }
      | _ => none

private def groupEntriesByKind (kind : CstBlockKind) (entries : List CstBlockEntry) :
    List CstCloneGroup :=
  let filtered := entries.filter fun e => e.blockKind == kind
  -- Stage 1: O(N) bucketing by 64-bit Merkle hash.
  let hashBuckets : Std.HashMap UInt64 (List CstBlockEntry) :=
    filtered.foldl (init := {}) fun m e =>
      let h := e.merkleHash.val.toUInt64
      let prev := match m[h]? with | some xs => xs | none => []
      m.insert h (e :: prev)
  -- Stage 2: exact canonical string partitioning inside buckets of size ≥ 2 (zero hash collisions).
  (hashBuckets.toList.flatMap fun (_, bucket) => buildGroupFromBucket kind bucket).mergeSort cloneGroupLe

/-- Analyze extracted Type-2 CST block entries into deterministic, collision-free `CstCloneGroup`s
    partitioned strictly into `tacticClones` and `fixtureClones`. -/
def analyzeCstClones (fileCount : Nat) (entries : List CstBlockEntry) : CstCloneReport :=
  { scannedFiles  := FiniteCount.saturate fileCount
    scannedBlocks := FiniteCount.saturate entries.length
    tacticClones  := groupEntriesByKind .tacticBlock entries
    fixtureClones := groupEntriesByKind .fixtureBuilder entries }

/-! ### Section 6: Kernel Theorems (`Enforces: INV-DEDUPE-05`, Standard Axioms Only) -/

/-- Every `CstCloneGroup` carries at least two distinct sites by construction.
    Enforces: INV-DEDUPE-05 -/
theorem cstCloneGroup_sites_ge_two (g : CstCloneGroup) :
    2 ≤ g.sites.length := by
  simp

/-- Every `CstCloneGroup` guarantees strictly positive CST node count and estimated savings.
    Enforces: INV-DEDUPE-05 -/
theorem cstCloneGroup_positive_metrics (g : CstCloneGroup) :
    0 < g.cstNodes.val ∧ 0 < g.estimatedSavings.val :=
  ⟨g.cstNodes.valid, g.estimatedSavings.valid⟩

/-- `groupEntriesByKind` only emits clone groups belonging strictly to the requested `CstBlockKind`.
    Enforces: INV-DEDUPE-05 -/
theorem analyzeCstClones_channels_disjoint (fileCount : Nat) (entries : List CstBlockEntry) :
    (∀ g ∈ (analyzeCstClones fileCount entries).tacticClones, g.blockKind = .tacticBlock) ∧
    (∀ g ∈ (analyzeCstClones fileCount entries).fixtureClones, g.blockKind = .fixtureBuilder) := by
  have hbucket : ∀ (k : CstBlockKind) (b : List CstBlockEntry) (g : CstCloneGroup),
      g ∈ buildGroupFromBucket k b → g.blockKind = k := by
    intro k b g hg
    unfold buildGroupFromBucket at hg
    by_cases hlt : b.length < 2
    · simp [hlt] at hg
    · simp only [hlt, ↓reduceIte] at hg
      rcases List.mem_filterMap.mp hg with ⟨⟨_, h, sz, rawSites⟩, _, hsome⟩
      dsimp only at hsome
      split at hsome
      · injection hsome with heq
        subst heq
        rfl
      · cases hsome
  have hkind : ∀ (k : CstBlockKind) (es : List CstBlockEntry) (g : CstCloneGroup),
      g ∈ groupEntriesByKind k es → g.blockKind = k := by
    intro k es g hg
    unfold groupEntriesByKind at hg
    have hg' := (List.mergeSort_perm _ cloneGroupLe).subset hg
    rcases List.mem_flatMap.mp hg' with ⟨⟨_, bucket⟩, _, hmemB⟩
    exact hbucket k bucket g hmemB
  exact ⟨hkind .tacticBlock entries, hkind .fixtureBuilder entries⟩

/-- Scanning an empty entry list yields zero clone groups across both channels. -/
theorem analyzeCstClones_empty (fileCount : Nat) :
    (analyzeCstClones fileCount []).tacticClones = [] ∧
    (analyzeCstClones fileCount []).fixtureClones = [] := by
  have hempty : ∀ k : CstBlockKind, groupEntriesByKind k [] = [] := fun k => by
    unfold groupEntriesByKind
    change (({} : Std.HashMap UInt64 (List CstBlockEntry)).toList.flatMap _).mergeSort cloneGroupLe = []
    simp [Std.HashMap.toList_empty]
  exact ⟨hempty .tacticBlock, hempty .fixtureBuilder⟩

end AspergillusV2.Dedupe.CstClones
