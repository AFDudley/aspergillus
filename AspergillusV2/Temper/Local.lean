import Lean
import AspergillusV2.Types.Values
import AspergillusV2.Types.Values.Count
import AspergillusV2.KernelEnv
import AspergillusV2.TypeDoctrine
import AspergillusV2.ProofQuality
import AspergillusV2.Certificate
import AspergillusV2.Dedupe
import AspergillusV2.SyntaxPatch
import AspergillusV2.ShellSupport

/-!
  Pure deterministic local mechanical rewriting planners (`AspergillusV2.Temper.Local`,
  `INV-TEMP-06`).

  Implements three mechanical cleanups producing verified `SyntaxPatch.RawSpanPatch` /
  `DisjointPatches` / `ChangeSet` values without `IO`, `Lean.Json`, `partial`, `unsafe`,
  `sorry`, arbitrary fuel, or raw primitives in domain structures:
  1. **`reexportWrapperTheorem` deletion:** deletes non-protected 1-line wrapper theorems after
     rewriting callers to reference the underlying theorem directly. Protected roots from
     `AspergillusV2.Certificate` are preserved by construction.
  2. **`aliasHypothesis` elimination (zero `Eq.ndrec` / beta-redex adapters):**
     - Unused `(v : T) (hv : v = rhs)` / `(hv : rhs = v)` (`v` not free in `rhs` or remaining
       signature/body): deletes alias binder and hypothesis cleanly and adjusts call sites in
       topological order.
     - Used `hv`: substitutes parenthesized `rhs` for `v` across the remaining signature & body,
       strips no-op `subst hv` / `clear hv` / `rw [hv]` steps identified via tactic AST, updates
       call sites in topological order, and exposes the fixed deterministic fallback sequence
       `[.rfl, .simp, .omega, .grind, .aesop]` for locally broken subgoals.
     - Genuine `v`-indexed inductions / case splits fail closed untouched.
  3. **`rawScalarIfChain` lowering:** detects multi-branch literal/constructor `if x == k then ...`
     ladders over a single scrutinee and lowers them into a single `match x with | ... => ...`.

  Invariants:
  - Zero `IO`, zero `Lean.Json`, zero `partial`, zero `unsafe`, zero `sorry`, zero fuel,
    zero `!`/`getD`/`headD`/`getLastD`/`getDM`/`panic*`/`outOfBounds`, zero raw primitives in
    any `structure` or `inductive` field, standard axioms only.
-/

namespace AspergillusV2.Temper.Local

open Lean
open AspergillusV2.Types.Values
open AspergillusV2.KernelEnv
open AspergillusV2.TypeDoctrine
open AspergillusV2.ProofQuality
open AspergillusV2.Certificate
open AspergillusV2.Dedupe
open AspergillusV2.SyntaxPatch
open AspergillusV2.ShellSupport

/-! ### Section 1: Closed Domain Types (Zero Raw Primitives) -/

/-- Closed classification of whether an alias binder variable `v` occurs outside its defining
    equality hypothesis `hv`. -/
inductive AliasUseKind where
  | unused
  | used
  deriving Repr, BEq, DecidableEq

/-- Closed parenthesization requirement when substituting `rhs` for `v`. -/
inductive RhsParenKind where
  | atomic
  | needsParens
  deriving Repr, BEq, DecidableEq

/-- Closed outcome for `aliasHypothesis` elimination. Note there is NO constructor capable of
    emitting `Eq.ndrec`, `Eq.rec`, or `(fun v hv => ...) rhs rfl` rebinding adapters. -/
inductive AliasPlanOutcome where
  | deleteUnused
  | substituteUsed
  | failClosedIndexedInduction
  deriving Repr, BEq, DecidableEq

namespace AliasPlanOutcome

/-- Structural predicate asserting whether an outcome emits any rebinding adapter.
    Zero constructors in `AliasPlanOutcome` admit `Eq.ndrec`, `Eq.rec`, or beta-redex adapters. -/
def emitsAdapter : AliasPlanOutcome → Bool
  | .deleteUnused               => false
  | .substituteUsed             => false
  | .failClosedIndexedInduction => false

end AliasPlanOutcome

/-- Closed fixed deterministic tactic fallback sequence for locally broken subgoals after
    stripping no-op `subst` / `clear` / `rw [hv]` steps. -/
inductive TacticFallbackStep where
  | rfl
  | simp
  | omega
  | grind
  | aesop
  deriving Repr, BEq, DecidableEq

namespace TacticFallbackStep

def all : List TacticFallbackStep := [.rfl, .simp, .omega, .grind, .aesop]

def render : TacticFallbackStep → NonEmptyText
  | .rfl   => NonEmptyText.ofLiteral "rfl"
  | .simp  => NonEmptyText.ofLiteral "simp"
  | .omega => NonEmptyText.ofLiteral "omega"
  | .grind => NonEmptyText.ofLiteral "grind"
  | .aesop => NonEmptyText.ofLiteral "aesop"

@[simp] theorem mem_all (s : TacticFallbackStep) : s ∈ all := by
  cases s <;> simp [all]

theorem all_nodup : all.Nodup := by decide

theorem render_injective (a b : TacticFallbackStep) (h : a.render = b.render) : a = b := by
  cases a <;> cases b <;> first | rfl | (exfalso; revert h; decide)

/-- None of the deterministic fallback tactics emit `Eq.ndrec` / `Eq.rec` / beta adapters. -/
def isAdapterTactic : TacticFallbackStep → Bool
  | .rfl | .simp | .omega | .grind | .aesop => false

end TacticFallbackStep

/-- Closed category of no-op proof tactic stripped during `aliasHypothesis` elimination. -/
inductive NoopTacticKind where
  | substHyp
  | clearHyp
  | rwHyp
  deriving Repr, BEq, DecidableEq

/-- Closed category of local mechanical rewrite pass. -/
inductive LocalRewriteKind where
  | reexportWrapper
  | aliasHypothesis
  | rawScalarIfChain
  deriving Repr, BEq, DecidableEq

/-- Equality orientation of `(hv : v = rhs)` vs `(hv : rhs = v)`. -/
inductive AliasOrientation where
  | varLeft
  | varRight
  deriving Repr, BEq, DecidableEq

/-- Exact specification of a single detected alias binder pair `(v : T)` and `(hv : v = rhs)`
    (or `rhs = v`) inside a declaration signature. -/
structure AliasBinderSpec where
  declName     : Name
  varName      : Name
  varBinderIdx : FiniteCount
  hypName      : Name
  hypBinderIdx : FiniteCount
  orientation  : AliasOrientation
  rhsText      : NonEmptyText
  rhsParens    : RhsParenKind
  useKind      : AliasUseKind
  outcome      : AliasPlanOutcome
  deriving Repr, BEq, DecidableEq

/-- Detected non-protected 1-line reexport wrapper theorem eligible for deletion. -/
structure ReexportCandidate where
  wrapperName   : Name
  targetName    : Name
  wrapperAnchor : SubtreeAnchor
  callerCount   : FiniteCount
  deriving Repr, BEq, DecidableEq

/-- One rewritten caller occurrence redirecting `wrapperName` to `targetName`. -/
structure ReexportCallSite where
  callerName  : Name
  anchor      : SubtreeAnchor
  replacement : SourceBytes
  deriving Repr, DecidableEq

/-- Proof-carrying plan for deleting non-protected reexport wrapper theorems while preserving
    every `Certificate` `ProtectedRoot`. -/
structure ReexportPlan where
  protectedRoots     : List ProtectedRoot
  deleted            : List ReexportCandidate
  rewritten          : List ReexportCallSite
  skippedProtected   : List Name
  patches            : DisjointPatches
  protectedPreserved : ∀ r ∈ protectedRoots, ∀ c ∈ deleted, c.wrapperName ≠ r.name

/-- One lowered branch arm `| pattern => body` of a `rawScalarIfChain`. -/
structure ScalarBranchArm where
  patternText : NonEmptyText
  bodyText    : NonEmptyText
  deriving Repr, BEq, DecidableEq

/-- Detected multi-branch literal/constructor `if x == k then ...` ladder eligible for lowering
    to a single `match x with | ... => ...`. -/
structure ScalarIfChainCandidate where
  declName      : Name
  anchor        : SubtreeAnchor
  scrutineeText : NonEmptyText
  arms          : List ScalarBranchArm
  fallbackText  : NonEmptyText
  armCountGeTwo : 2 ≤ arms.length

/-- Planned replacement for one `aliasHypothesis` elimination action. -/
structure AliasPlanResult where
  spec            : AliasBinderSpec
  outcome         : AliasPlanOutcome
  patches         : DisjointPatches
  strippedTactics : List NoopTacticKind

/-- Non-protected exact α-equal duplicate theorem scheduled for deletion and caller redirection. -/
structure DupTheoremDeletion where
  dupMember    : CloneMember
  dupKernel    : Name
  canonMember  : CloneMember
  canonKernel  : Name
  canonCallTxt : NonEmptyText
  deriving Repr, BEq, DecidableEq

/-- Proof-carrying plan for deleting non-protected exact α-equal duplicate theorems while
    preserving every `Certificate` `ProtectedRoot`. -/
structure DupTheoremPlan where
  protectedRoots      : List ProtectedRoot
  deletions           : List DupTheoremDeletion
  skippedProtected    : List Name
  skippedIncompatible : FiniteCount
  protectedPreserved  : ∀ r ∈ protectedRoots, ∀ d ∈ deletions, d.dupKernel ≠ r.name

/-- Summary of a pure local rewrite planning run. -/
structure LocalRewriteReport where
  kind         : LocalRewriteKind
  patches      : DisjointPatches
  appliedCount : FiniteCount
  skippedCount : FiniteCount
  deriving Repr

/-! ### Section 2: General Pure Helpers (String, Span, Syntax, Topological Order) -/

/-- Exact byte slice from a `SourceBytes` buffer as a UTF-8 `String` (empty on invalid range). -/
def sliceSourceUtf8 (src : SourceBytes) (startByte endByte : Nat) : String :=
  if startByte ≤ endByte && endByte ≤ src.raw.size then
    match String.fromUTF8? (src.raw.extract startByte endByte) with
    | some s => s
    | none   => ""
  else ""

/-- Extract trimmed text of a `Lean.Syntax` node from `src` using its exact `getPos?`/`getTailPos?`. -/
def syntaxText (src : SourceBytes) (stx : Lean.Syntax) : String :=
  match stx.getPos?, stx.getTailPos? with
  | some p, some q => (sliceSourceUtf8 src p.byteIdx q.byteIdx).trimAscii.toString
  | _, _           => ""

/-- Extract `ByteSpan` of a `Lean.Syntax` node without line snapping. -/
def syntaxSpan? (src : SourceBytes) (stx : Lean.Syntax) : Option ByteSpan :=
  (mkExactAnchor? src stx).map (·.span)

/-- Return the line-leading indentation prefix immediately preceding byte offset `pos`. -/
def lineIndentAt (src : SourceBytes) (pos : Nat) : String :=
  let rec walkBack (i : Nat) (acc : List UInt8) : List UInt8 :=
    match i with
    | 0 => acc
    | k + 1 =>
      match src.raw[k]? with
      | some b =>
        if b == ' '.toUInt8 || b == '\t'.toUInt8 then walkBack k (b :: acc)
        else acc
      | none => acc
  let bytes := walkBack (min pos src.raw.size) []
  match String.fromUTF8? (ByteArray.mk bytes.toArray) with
  | some s => s
  | none   => ""

/-- Expand a byte span left/right to absorb one full standalone line (leading horizontal spaces +
    trailing `\n`) when removing a binder or tactic line cleanly. -/
def expandToFullLineIfAlone (src : SourceBytes) (s e : Nat) : Nat × Nat :=
  let rec walkLeft (i : Nat) : Nat :=
    match i with
    | 0 => 0
    | k + 1 =>
      match src.raw[k]? with
      | some b =>
        if b == ' '.toUInt8 || b == '\t'.toUInt8 then walkLeft k else k + 1
      | none => k + 1
  let left := walkLeft (min s src.raw.size)
  let atLineStart :=
    match left with
    | 0 => true
    | k + 1 => src.raw[k]? == some '\n'.toUInt8
  if atLineStart && e < src.raw.size && src.raw[e]? == some '\n'.toUInt8 then
    (left, e + 1)
  else
    -- If inline (e.g. a binder in a signature), swallow one trailing ASCII space if present.
    let e' := if e < src.raw.size && src.raw[e]? == some ' '.toUInt8 then e + 1 else e
    (s, e')

/-- Construct a validated `SubtreeAnchor` for `[s, e)` inside `src`. -/
def mkRangeAnchor? (src : SourceBytes) (kindLabel : NonEmptyText) (s e : Nat) :
    Option SubtreeAnchor :=
  if h : s ≤ e ∧ e ≤ src.raw.size then
    have hEndMax : e ≤ maxFileBytes := Nat.le_trans h.2 src.valid
    have hStartMax : s ≤ maxFileBytes := Nat.le_trans h.1 hEndMax
    some {
      nodeKind := kindLabel
      span     := ByteSpan.ofProof (ByteOffset.ofProof s hStartMax) (ByteOffset.ofProof e hEndMax) h.1
    }
  else none

/-- Construct a validated `SourceBytes` patch replacing `anchor` with UTF-8 `text`. -/
def mkTextPatch? (anchor : SubtreeAnchor) (text : String) : Option RawSpanPatch :=
  match SourceBytes.parse text.toUTF8 with
  | .ok sb   => some { anchor := anchor, replacement := sb }
  | .error _ => none

/-- Check whether a candidate replacement string contains a forbidden rebinding adapter pattern
    (`Eq.ndrec`, `Eq.rec`, or `(fun ... => ...) ... rfl`). -/
def containsSubstring (haystack needle : String) : Bool :=
  let h := haystack.toList
  let n := needle.toList
  let rec go : List Char → Bool
    | []      => n.isEmpty
    | x :: xs =>
      if (x :: xs).take n.length == n then true else go xs
  go h

def containsForbiddenAdapter (text : String) : Bool :=
  containsSubstring text "Eq.ndrec" ||
  containsSubstring text "Eq.rec" ||
  (containsSubstring text "(fun " && containsSubstring text " rfl")

/-- True iff `nm` is one of the equality recursors a rebinding adapter elaborates to. -/
def isForbiddenRecursor (nm : Name) : Bool :=
  nm == ``Eq.ndrec || nm == ``Eq.rec

/-- True iff the kernel term `e` references `Eq.ndrec` or `Eq.rec`.
    A bare constant is matched directly because `Expr.getUsedConstants` is `opaque` to the kernel;
    compound terms use its pointer-cached traversal, which stays linear on shared proof DAGs. -/
def exprUsesForbiddenRecursor (e : Lean.Expr) : Bool :=
  match e with
  | .const nm _ => isForbiddenRecursor nm
  | _           => e.getUsedConstants.any isForbiddenRecursor

/-- True iff `nm` is, or is derived from (`match_1.splitter`), a compiled `match` auxiliary.
    Lean compiles indexed `match`es into `match_N` helpers using `Eq.ndrec`, and hoisting
    renames `member.match_1` to `helper.match_1`. -/
private def isMatcherAuxName : Name → Bool
  | .str p s   => AspergillusV2.KernelEnv.isNumberedAuxSuffix "match_" s || isMatcherAuxName p
  | .num p _   => isMatcherAuxName p
  | .anonymous => false

/-- True iff the type or value of `ci` references `Eq.ndrec` or `Eq.rec`. `allowOpaque := true`
    is required: by default `ConstantInfo.value?` hides theorem proofs. -/
def constUsesForbiddenRecursor (ci : Lean.ConstantInfo) : Bool :=
  exprUsesForbiddenRecursor ci.type ||
  (ci.value? (allowOpaque := true)).any exprUsesForbiddenRecursor

/-- True iff some non-matcher constant of `candConsts` references `Eq.ndrec` / `Eq.rec` in its
    type or value while the same-named constant of `baseConsts` is absent or does not. -/
def candIntroducesForbiddenRecursor
    (baseConsts candConsts : Std.HashMap Lean.Name Lean.ConstantInfo) : Bool :=
  candConsts.any fun nm ci =>
    !isMatcherAuxName nm && constUsesForbiddenRecursor ci &&
    !(baseConsts[nm]?).any constUsesForbiddenRecursor

/-- Extract the declared `Name` from a top-level `Lean.Parser.Command.declaration` syntax node. -/
def commandDeclName? (cmd : Lean.Syntax) : Option Name :=
  match cmd with
  | .node _ kind args =>
    if kind == ``Lean.Parser.Command.declaration then
      match (args[1]? : Option Lean.Syntax) with
      | some (.node _ _ innerArgs) =>
        match (innerArgs[1]? : Option Lean.Syntax) with
        | some (.node _ dKind dArgs) =>
          if dKind == ``Lean.Parser.Command.declId then
            match (dArgs[0]? : Option Lean.Syntax) with
            | some (.ident _ _ nm _) => some nm
            | _                      => none
          else none
        | _ => none
      | _ => none
    else none
  | _ => none

/-- Extract the declaration body syntax (`declValSimple` RHS or `declValEqns`) and signature node
    from a `theorem`/`def`/`abbrev` command. -/
def commandSigAndVal? (cmd : Lean.Syntax) : Option (Lean.Syntax × Lean.Syntax) :=
  match cmd with
  | .node _ kind args =>
    if kind == ``Lean.Parser.Command.declaration then
      match (args[1]? : Option Lean.Syntax) with
      | some (.node _ _ innerArgs) =>
        match (innerArgs[2]? : Option Lean.Syntax), (innerArgs[3]? : Option Lean.Syntax) with
        | some sig, some val => some (sig, val)
        | _, _               => none
      | _ => none
    else none
  | _ => none

/-- Extract the binder list node (`null` node of bracketed binders) from a `declSig`/`optDeclSig`. -/
def sigBinderList (sig : Lean.Syntax) : List Lean.Syntax :=
  match sig with
  | .node _ _ args =>
    match (args[0]? : Option Lean.Syntax) with
    | some (.node _ `null bs) => bs.toList
    | _                       => []
  | _ => []

/-- Extract the return type spec syntax (`typeSpec`) from a `declSig`/`optDeclSig`. -/
def sigTypeSpec? (sig : Lean.Syntax) : Option Lean.Syntax :=
  match sig with
  | .node _ kind args =>
    if kind == ``Lean.Parser.Command.declSig then
      args[1]?
    else if kind == ``Lean.Parser.Command.optDeclSig then
      match (args[1]? : Option Lean.Syntax) with
      | some (.node _ `null ts) => ts[0]?
      | other                   => other
    else none
  | _ => none

/-- Extract the simple RHS expression from a `declValSimple` (`:= rhs ...`). -/
def declValSimpleRhs? (val : Lean.Syntax) : Option Lean.Syntax :=
  match val with
  | .node _ kind args =>
    if kind == ``Lean.Parser.Command.declValSimple then
      args[1]?
    else none
  | _ => none

/-- True iff `nm` matches `target` directly or via its final component (for unqualified calls in
    the same namespace/file). -/
def nameMatches (nm target : Name) : Bool :=
  nm == target || (nm.getPrefix == .anonymous && lastNameComponent nm == lastNameComponent target && !nm.isAnonymous)

/-- Collect all `.ident` token spans inside `stx` matching `target` (structural recursion). -/
def collectIdentSpansMatching (src : SourceBytes) (stx : Lean.Syntax) (target : Name) :
    List SubtreeAnchor :=
  match stx with
  | .ident _ _ nm _ =>
    if nameMatches nm target then (mkExactAnchor? src stx).toList else []
  | .node _ _ args =>
    (args.attach.toList.map fun ⟨a, _⟩ => collectIdentSpansMatching src a target).flatten
  | _ => []
termination_by sizeOf stx
decreasing_by
  have := Array.sizeOf_lt_of_mem ‹_›
  simp_wf
  omega

/-- Collect all `.ident` names referenced inside `stx` (structural recursion). -/
def collectAllIdentNames (stx : Lean.Syntax) : List Name :=
  match stx with
  | .ident _ _ nm _ => [nm]
  | .node _ _ args =>
    (args.attach.toList.map fun ⟨a, _⟩ => collectAllIdentNames a).flatten
  | _ => []
termination_by sizeOf stx
decreasing_by
  have := Array.sizeOf_lt_of_mem ‹_›
  simp_wf
  omega

/-- Deterministic topological ordering over `(declName, referencedDeclNames)` pairs so call-site
    updates proceed cleanly from callees to callers (zero fuel, terminates on remaining list). -/
def topologicalDeclOrder (edges : List (Name × List Name)) : List Name :=
  let known : Std.HashSet Name := edges.foldl (fun s (n, _) => s.insert n) {}
  let rec go (remaining : List (Name × List Name)) (placed : Std.HashSet Name) (acc : List Name) :
      List Name :=
    match remaining with
    | [] => acc.reverse
    | head :: tail =>
      let cur := head :: tail
      let ready := cur.filter fun (_, deps) =>
        deps.all fun d => !known.contains d || placed.contains d
      match ready with
      | [] =>
        -- Cycle fallback: emit remaining in deterministic source order.
        acc.reverse ++ cur.map (·.1)
      | r :: _ =>
        let placed' := placed.insert r.1
        let rem' := cur.filter (fun p => p.1 != r.1)
        if _h : rem'.length < cur.length then
          go rem' placed' (r.1 :: acc)
        else
          acc.reverse ++ cur.map (·.1)
  termination_by remaining.length
  decreasing_by
    simpa [rem', cur] using _h
  go edges {} []

/-- Compute a deterministic topological order of `cmds` by inspecting `.ident` references. -/
def topologicalCommandOrder (cmds : List ParsedCommand) : List Name :=
  let edges := cmds.filterMap fun c =>
    commandDeclName? c.stx |>.map fun nm =>
      let refs := (collectAllIdentNames c.stx).filter (· != nm)
      (nm, refs)
  topologicalDeclOrder edges

/-! ### Section 3: Cleanup 1 — `reexportWrapperTheorem` Deletion (`INV-TEMP-06`) -/

/-- True iff `nm` (or its user-facing name) is listed in `protectedRoots`. -/
def isProtectedName (protectedRoots : List ProtectedRoot) (nm : Name) : Bool :=
  let un := userName nm
  protectedRoots.any fun r =>
    r.name == nm || r.name == un || userName r.name == un

theorem isProtectedName_false_iff (protectedRoots : List ProtectedRoot) (nm : Name) :
    isProtectedName protectedRoots nm = false ↔
      ∀ r ∈ protectedRoots, r.name ≠ nm ∧ r.name ≠ userName nm ∧ userName r.name ≠ userName nm := by
  unfold isProtectedName
  simp only [List.any_eq_false, Bool.or_eq_true, beq_iff_eq, not_or, Ne, and_assoc]

/-- Detect whether theorem `nm` in `env` is a direct 1-line reexport wrapper of another theorem
    with α-identical statement (reusing `ProofQuality.peelProofWrappers` and
    `Certificate.alphaEqExpr`). -/
def reexportTargetOf? (env : Environment) (nm : Name) : Option Name :=
  match env.find? nm with
  | some (.thmInfo tv) =>
    match (ProofQuality.peelProofWrappers (stripLams tv.value)).getAppFn with
    | .const c _ =>
      if c == nm || isStructuralAuxDecl env c || c == ``True.intro || c == ``trivial then none
      else
        match env.find? c with
        | some (.thmInfo other) =>
          if alphaEqExpr other.type tv.type then some c else none
        | _ => none
    | _ => none
  | _ => none

/-- Look up a command's declaration name in `env`, checking O(1) direct lookup and the current
    file's `constants.map₂` first (avoiding scanning 100k+ imported constants in `map₁` on every
    namespaced declaration). -/
private def resolveEnvDeclName? (env : Environment) (cmdsName : Name) : Option Name :=
  if (env.find? cmdsName).isSome then some cmdsName
  else
    let want := lastNameComponent cmdsName
    let matchEntry (acc : Option Name) (nm : Name) (ci : ConstantInfo) : Option Name :=
      match acc with
      | some _ => acc
      | none =>
        match ci with
        | .thmInfo _ | .defnInfo _ =>
          let u := userName nm
          if (u == cmdsName || lastNameComponent u == want) && !isStructuralAuxDecl env nm then
            some nm
          else none
        | _ => none
    let fromLocal := env.constants.map₂.foldl matchEntry none
    if fromLocal.isSome then fromLocal
    else env.constants.map₁.fold matchEntry none

/-- Resolve `rawNm` in `env`, returning `rawNm` unchanged if absent. -/
private def resolveOrRaw (env : Environment) (rawNm : Name) : Name :=
  match resolveEnvDeclName? env rawNm with
  | some nm => nm
  | none    => rawNm

/-- Detect reexport wrappers in `cmds` against `env`, splitting eligible deletions from
    `Certificate`-protected roots. -/
private def collectReexportCandidatesClean
    (env : Environment) (cmds : List ParsedCommand)
    (protectedRoots : List ProtectedRoot) :
    { pair : List (Name × Name × SubtreeAnchor) × List Name //
      ∀ r ∈ protectedRoots, ∀ entry ∈ pair.1, entry.1 ≠ r.name } :=
  let rec go : List ParsedCommand →
      { pair : List (Name × Name × SubtreeAnchor) × List Name //
        ∀ r ∈ protectedRoots, ∀ entry ∈ pair.1, entry.1 ≠ r.name }
    | [] => ⟨([], []), by intro _ _ _ h; cases h⟩
    | cmd :: rest =>
      let ⟨(dels, skips), hRest⟩ := go rest
      match commandDeclName? cmd.stx with
      | none => ⟨(dels, skips), hRest⟩
      | some rawNm =>
        let envNm := resolveOrRaw env rawNm
        match reexportTargetOf? env envNm with
        | none => ⟨(dels, skips), hRest⟩
        | some target =>
          if hProt : isProtectedName protectedRoots envNm = true then
            ⟨(dels, envNm :: skips), hRest⟩
          else
            have hFalse : isProtectedName protectedRoots envNm = false := by
              cases h : isProtectedName protectedRoots envNm with
              | false => rfl
              | true  => exact absurd h hProt
            have hNe : ∀ r ∈ protectedRoots, envNm ≠ r.name := by
              intro r hr heq
              have hAll := (isProtectedName_false_iff protectedRoots envNm).mp hFalse r hr
              exact hAll.1 heq.symm
            ⟨((envNm, target, cmd.anchor) :: dels, skips), by
              intro r hr entry hMem
              rcases List.mem_cons.mp hMem with rfl | hTail
              · exact hNe r hr
              · exact hRest r hr entry hTail⟩
  go cmds

/-- Plan deletion of non-protected 1-line `reexportWrapperTheorem` declarations and redirect all
    caller references in `cmds` to their underlying theorem directly.
    Never deletes any root listed in `protectedRoots`. -/
def planReexportDeletion
    (env : Environment) (src : SourceBytes) (cmds : List ParsedCommand)
    (protectedRoots : List ProtectedRoot) : Except String ReexportPlan :=
  let ⟨(rawDels, skippedProtected), hPres⟩ :=
    collectReexportCandidatesClean env cmds protectedRoots
  let deletedSet : Std.HashSet Name := rawDels.foldl (fun s (nm, _, _) => s.insert nm) {}
  let targetMap : Std.HashMap Name Name := rawDels.foldl (fun m (nm, tgt, _) => m.insert nm tgt) {}
  -- Rewrite callers (skipping any command that is itself being deleted).
  let rewritten : List ReexportCallSite :=
    cmds.flatMap fun cmd =>
      match commandDeclName? cmd.stx with
      | some rawCaller =>
        let callerNm := resolveOrRaw env rawCaller
        if deletedSet.contains callerNm then []
        else
          rawDels.flatMap fun (wrapNm, tgtNm, _) =>
            let replText :=
              match targetMap[tgtNm]? with
              | some chained => (userName chained).toString
              | none         => (userName tgtNm).toString
            let anchors := collectIdentSpansMatching src cmd.stx wrapNm
            anchors.filterMap fun anc =>
              match SourceBytes.parse replText.toUTF8 with
              | .ok sb   => some { callerName := callerNm, anchor := anc, replacement := sb }
              | .error _ => none
      | none => []
  let deleted : List ReexportCandidate :=
    rawDels.map fun (wrapNm, tgtNm, anc) =>
      let count := (rewritten.filter (fun cs =>
        match targetMap[wrapNm]? with
        | some t =>
          match SourceBytes.parse (userName t).toString.toUTF8 with
          | .ok sb => cs.replacement == sb
          | .error _ => false
        | none => false)).length
      -- Expand wrapper deletion anchor to consume trailing newline cleanly when alone on line.
      let (ls, le) := expandToFullLineIfAlone src anc.span.startByte.val anc.span.endByte.val
      let delAnchor :=
        match mkRangeAnchor? src anc.nodeKind ls le with
        | some a => a
        | none   => anc
      { wrapperName := wrapNm, targetName := tgtNm, wrapperAnchor := delAnchor,
        callerCount := FiniteCount.saturate count }
  let delPatches : List RawSpanPatch := deleted.map fun c => RawSpanPatch.delete c.wrapperAnchor
  let callPatches : List RawSpanPatch :=
    rewritten.map fun cs => { anchor := cs.anchor, replacement := cs.replacement }
  match DisjointPatches.fromList (delPatches ++ callPatches) with
  | .error e => .error e
  | .ok dp =>
    have hDelPres : ∀ r ∈ protectedRoots, ∀ c ∈ deleted, c.wrapperName ≠ r.name := by
      intro r hr c hc
      simp only [deleted, List.mem_map] at hc
      rcases hc with ⟨⟨w, t, a⟩, hMem, rfl⟩
      exact hPres r hr (w, t, a) hMem
    .ok {
      protectedRoots     := protectedRoots
      deleted            := deleted
      rewritten          := rewritten
      skippedProtected   := skippedProtected
      patches            := dp
      protectedPreserved := hDelPres
    }

/-! ### Section 3b: Exact Duplicate Theorem Statement Deduplication (`INV-TEMP-06`) -/

/-- Resolve the kernel constant name of a theorem inside module `modName` from its `Dedupe`
    user-facing name (`CloneMember.declName`). -/
def findTheoremKernelName? (env : Environment) (modName : String) (userDeclName : String) :
    Option Name :=
  match env.header.moduleNames.findIdx? (fun mn => mn.toString == modName) with
  | none => none
  | some idx =>
    if h : idx < env.header.moduleData.size then
      let md := env.header.moduleData[idx]
      (md.constNames.zip md.constants).findSome? fun (nm, ci) =>
        match ci with
        | .thmInfo _ =>
          if (userName nm).toString == userDeclName then some nm else none
        | _ => none
    else none

/-- True iff `nm` is protected by either `protectedRoots` or `protectedExtraNames`. -/
def isProtectedTheoremName (protectedRoots : List ProtectedRoot) (protectedExtraNames : List Name)
    (nm : Name) : Bool :=
  isProtectedName protectedRoots nm ||
  let u := userName nm
  protectedExtraNames.any fun p => p == nm || p == u || userName p == u

/-- Return all modules in `checkedModules` whose declarations mention `target` in their
    elaborated type or value (excluding `target` itself). -/
def findReferencingModules (env : Environment) (checkedModules : List NonEmptyText)
    (target : Name) : List String :=
  checkedModules.filterMap fun modNe =>
    match env.header.moduleNames.findIdx? (fun mn => mn.toString == modNe.raw) with
    | none => none
    | some idx =>
      if h : idx < env.header.moduleData.size then
        let md := env.header.moduleData[idx]
        let hits := (md.constNames.zip md.constants).any fun (nm, ci) =>
          nm != target &&
          (ci.type.getUsedConstants.contains target ||
            match ci.value? with
            | some v => v.getUsedConstants.contains target
            | none   => false)
        if hits then some modNe.raw else none
      else none

private theorem isProtectedTheoremName_false_not_root
    (protectedRoots : List ProtectedRoot) (protectedExtraNames : List Name) (nm : Name)
    (h : isProtectedTheoremName protectedRoots protectedExtraNames nm = false) :
    ∀ r ∈ protectedRoots, nm ≠ r.name := by
  unfold isProtectedTheoremName at h
  have hLeft := (Bool.or_eq_false_iff.mp h).1
  intro r hr heq
  exact ((isProtectedName_false_iff protectedRoots nm).mp hLeft r hr).1 heq.symm

/-- Resolved duplicate-theorem candidate entry `(member, kernelName, thmVal)`. -/
private abbrev ResolvedThm := CloneMember × Name × TheoremVal

private def renderCanonTheoremCall (canonKernel : Name) (sameModule : Bool) : NonEmptyText :=
  let u := userName canonKernel
  let s :=
    if sameModule && isPrivateName canonKernel then
      lastNameComponent u
    else if u.getPrefix.isAnonymous then
      u.toString
    else
      "_root_." ++ u.toString
  NonEmptyText.ofOr "thm" s

private def canRedirectThmTo
    (transImportsOf : String → List String)
    (sameModOrder : Std.HashMap String (List Name))
    (dup canon : ResolvedThm) : Bool :=
  let (dMem, dNm, dTv) := dup
  let (cMem, cNm, cTv) := canon
  if dNm == cNm then false
  else if !(cTv.levelParams == dTv.levelParams && alphaEqExpr cTv.type dTv.type) then false
  else if cMem.moduleName == dMem.moduleName then
    match sameModOrder[dMem.moduleName.raw]? with
    | none => false
    | some ord =>
      let cIdx? := ord.findIdx? (fun n => n == cNm || userName n == userName cNm)
      let dIdx? := ord.findIdx? (fun n => n == dNm || userName n == userName dNm)
      match cIdx?, dIdx? with
      | some ci, some di => ci < di
      | _, _             => false
  else
    !isPrivateName cNm &&
    (transImportsOf dMem.moduleName.raw).contains cMem.moduleName.raw

/-- Pick a canonical theorem to preserve for a non-protected duplicate `dup` from `allEntries`,
    preferring protected non-private theorems, then non-private theorems, then protected
    same-module theorems, and never picking an already-scheduled deletion. -/
private def selectCanonForDup
    (protectedRoots : List ProtectedRoot) (protectedExtraNames : List Name)
    (transImportsOf : String → List String)
    (sameModOrder : Std.HashMap String (List Name))
    (scheduledDels : List Name)
    (allEntries : List ResolvedThm)
    (dup : ResolvedThm) : Option ResolvedThm :=
  let compatible := allEntries.filter fun c =>
    !scheduledDels.contains c.2.1 &&
    canRedirectThmTo transImportsOf sameModOrder dup c
  let tierOf (c : ResolvedThm) : Nat :=
    let prot := isProtectedTheoremName protectedRoots protectedExtraNames c.2.1
    let pub  := !isPrivateName c.2.1
    if prot && pub then 0
    else if pub then 1
    else if prot then 2
    else 3
  let rankLe (a b : ResolvedThm) : Bool :=
    let ta := tierOf a
    let tb := tierOf b
    if ta < tb then true
    else if ta > tb then false
    else
      let aSame := a.1.moduleName == dup.1.moduleName
      let bSame := b.1.moduleName == dup.1.moduleName
      if aSame && !bSame then true
      else if !aSame && bSame then false
      else cloneMemberLe a.1 b.1
  (compatible.mergeSort rankLe).head?

/-- Plan deletions of non-protected exact α-equal duplicate theorems across `groups`:
    - Never deletes any theorem in `protectedRoots` or `protectedExtraNames`.
    - Requires exact `levelParams` equality and `alphaEqExpr` on elaborated types (fails closed on
      Di Cosmo type-order permutations that would need argument reordering).
    - Requires `T_canon` to be either earlier in the same module or non-`private` in a strictly
      transitively imported module (via `transImportsOf`, supplied from `Hoist.transitiveImports`). -/
def planDupTheoremDeletions
    (env : Environment)
    (groups : List ExactTheoremCloneGroup)
    (protectedRoots : List ProtectedRoot)
    (protectedExtraNames : List Name)
    (transImportsOf : String → List String)
    (sameModOrder : Std.HashMap String (List Name)) : DupTheoremPlan :=
  let resolvedPerGroup : List (List ResolvedThm) :=
    groups.map fun g =>
      g.members.filterMap fun m =>
        match findTheoremKernelName? env m.moduleName.raw m.declName.raw with
        | none => none
        | some kn =>
          match env.find? kn with
          | some (.thmInfo tv) => some (m, kn, tv)
          | _                  => none
  let rec goGroup (remaining : List ResolvedThm) (allEntries : List ResolvedThm)
      (scheduledDels : List Name) :
      { out : List DupTheoremDeletion × List Name × Nat //
        ∀ r ∈ protectedRoots, ∀ d ∈ out.1, d.dupKernel ≠ r.name } :=
    match remaining with
    | [] => ⟨([], [], 0), by intro _ _ _ h; cases h⟩
    | entry :: rest =>
      let (dupMem, dupNm, _) := entry
      if hProt : isProtectedTheoremName protectedRoots protectedExtraNames dupNm = true then
        let ⟨(dels, skips, nIncomp), hPres⟩ := goGroup rest allEntries scheduledDels
        ⟨(dels, dupNm :: skips, nIncomp), hPres⟩
      else
        have hFalse : isProtectedTheoremName protectedRoots protectedExtraNames dupNm = false := by
          cases hb : isProtectedTheoremName protectedRoots protectedExtraNames dupNm with
          | false => rfl
          | true  => exact absurd hb hProt
        have hNe : ∀ r ∈ protectedRoots, dupNm ≠ r.name :=
          isProtectedTheoremName_false_not_root protectedRoots protectedExtraNames dupNm hFalse
        match selectCanonForDup protectedRoots protectedExtraNames transImportsOf sameModOrder
            scheduledDels allEntries entry with
        | none =>
          let ⟨(dels, skips, nIncomp), hPres⟩ := goGroup rest allEntries scheduledDels
          ⟨(dels, skips, nIncomp + 1), hPres⟩
        | some (canonMem, canonNm, _) =>
          let sameMod := canonMem.moduleName == dupMem.moduleName
          let del : DupTheoremDeletion := {
            dupMember    := dupMem
            dupKernel    := dupNm
            canonMember  := canonMem
            canonKernel  := canonNm
            canonCallTxt := renderCanonTheoremCall canonNm sameMod
          }
          let ⟨(dels, skips, nIncomp), hPres⟩ :=
            goGroup rest allEntries (dupNm :: scheduledDels)
          ⟨(del :: dels, skips, nIncomp), by
            intro r hr d hMem
            rcases List.mem_cons.mp hMem with rfl | hTail
            · exact hNe r hr
            · exact hPres r hr d hTail⟩
  let rec goAll (gs : List (List ResolvedThm)) (scheduledDels : List Name) :
      { out : List DupTheoremDeletion × List Name × Nat //
        ∀ r ∈ protectedRoots, ∀ d ∈ out.1, d.dupKernel ≠ r.name } :=
    match gs with
    | [] => ⟨([], [], 0), by intro _ _ _ h; cases h⟩
    | g :: rest =>
      let ⟨(d1, s1, n1), h1⟩ := goGroup g g scheduledDels
      let nextSched := d1.map (·.dupKernel) ++ scheduledDels
      let ⟨(d2, s2, n2), h2⟩ := goAll rest nextSched
      ⟨(d1 ++ d2, s1 ++ s2, n1 + n2), by
        intro r hr d hMem
        cases List.mem_append.mp hMem with
        | inl hm1 => exact h1 r hr d hm1
        | inr hm2 => exact h2 r hr d hm2⟩
  let ⟨(dels, skips, nIncomp), hPres⟩ := goAll resolvedPerGroup []
  { protectedRoots      := protectedRoots
    deletions           := dels
    skippedProtected    := skips
    skippedIncompatible := FiniteCount.saturate nIncomp
    protectedPreserved  := hPres }

/-! ### Section 4: Cleanup 2 — `aliasHypothesis` Elimination (Zero `Eq.ndrec` Adapters) -/

/-- Check if `e` (at binder depth `k`) is `Eq _ lhs rhs` with one side being `.bvar i` (`i < k`)
    not occurring free in the other side. Returns `(varBinderIdx, orientation, rhsExpr)`. -/
private def aliasEqParts? (k : Nat) (dom : Expr) : Option (Nat × AliasOrientation × Expr) :=
  match (peelMData dom).getAppFn with
  | .const nm _ =>
    if nm == ``Eq then
      match (peelMData dom).getAppArgs.toList with
      | [_, lhs, rhs] =>
        match peelMData lhs, peelMData rhs with
        | .bvar i, rhs' =>
          if i < k && !rhs'.hasLooseBVar i then some (k - 1 - i, .varLeft, rhs') else none
        | lhs', .bvar i =>
          if i < k && !lhs'.hasLooseBVar i then some (k - 1 - i, .varRight, lhs') else none
        | _, _ => none
      | _ => none
    else none
  | _ => none

/-- Walk a declaration's `forallE` telescope into `(binderName, domainExpr, depthFromOutermost)`. -/
private def exprTelescopeGo : Nat → List (Name × Expr × Nat) → Expr →
    List (Name × Expr × Nat) × Expr
  | k, acc, .forallE nm d b _ => exprTelescopeGo (k + 1) ((nm, d, k) :: acc) b
  | k, acc, .mdata _ b        => exprTelescopeGo k acc b
  | _, acc, e                 => (acc.reverse, e)

/-- Pure pre-filter check: true iff `ty` contains any equality binder `(hv : v = rhs)` or
    `(hv : rhs = v)` referencing an earlier binder variable `v` not free in `rhs`. -/
def hasAliasBinderInType (ty : Expr) : Bool :=
  let (telescope, _) := exprTelescopeGo 0 [] ty
  telescope.any fun (_, dom, hypDepth) => (aliasEqParts? hypDepth dom).isSome

/-- True iff `e` contains `bvar` index matching binder `varAbsIdx` (0-based from outermost) at
    current depth `curDepth`. -/
private def exprUsesBinder (varAbsIdx curDepth : Nat) : Expr → Bool
  | .bvar i => i < curDepth && (curDepth - 1 - i == varAbsIdx)
  | .app f a => exprUsesBinder varAbsIdx curDepth f || exprUsesBinder varAbsIdx curDepth a
  | .lam _ d b _ => exprUsesBinder varAbsIdx curDepth d || exprUsesBinder varAbsIdx (curDepth + 1) b
  | .forallE _ d b _ =>
    exprUsesBinder varAbsIdx curDepth d || exprUsesBinder varAbsIdx (curDepth + 1) b
  | .letE _ t v b _ =>
    exprUsesBinder varAbsIdx curDepth t ||
    exprUsesBinder varAbsIdx curDepth v ||
    exprUsesBinder varAbsIdx (curDepth + 1) b
  | .mdata _ b => exprUsesBinder varAbsIdx curDepth b
  | .proj _ _ b => exprUsesBinder varAbsIdx curDepth b
  | _ => false

/-- True iff `tacticStx` is `induction <v>` or `cases <v>` referencing `varName`. -/
private def syntaxInductsOnVar (stx : Lean.Syntax) (varName : Name) : Bool :=
  match stx with
  | .node _ kind args =>
    let isIndOrCases :=
      kind == `Lean.Parser.Tactic.induction ||
      kind == `Lean.Parser.Tactic.cases ||
      kind == `Lean.Parser.Tactic.tacticInduction_ ||
      kind == `Lean.Parser.Tactic.tacticCases_
    let here :=
      if isIndOrCases then
        match args[1]? with
        | some targets => (collectAllIdentNames targets).any (fun n => nameMatches n varName)
        | none         => false
      else false
    here || args.attach.any (fun ⟨a, _⟩ => syntaxInductsOnVar a varName)
  | _ => false
termination_by sizeOf stx
decreasing_by
  have := Array.sizeOf_lt_of_mem ‹_›
  simp_wf
  omega

private def isRecOrCasesConst (env : Environment) (nm : Name) : Bool :=
  let l := lastNameComponent nm
  l == "rec" || l == "recOn" || l == "casesOn" || l == "brecOn" ||
    l == "binductionOn" || isCasesOnRecursor env nm

private def isBinderBVar (varAbsIdx curDepth : Nat) (e : Expr) : Bool :=
  match peelMData e with
  | .bvar i => i < curDepth && (curDepth - 1 - i == varAbsIdx)
  | _       => false

private def exprInductsOnBinderClean (env : Environment) (varAbsIdx curDepth : Nat) : Expr → Bool
  | e@(.app f a) =>
    let headHit :=
      match e.getAppFn with
      | .const nm _ =>
        isRecOrCasesConst env nm && e.getAppArgs.any (isBinderBVar varAbsIdx curDepth)
      | _ => false
    headHit ||
    exprInductsOnBinderClean env varAbsIdx curDepth f ||
    exprInductsOnBinderClean env varAbsIdx curDepth a
  | .lam _ d b _ =>
    exprInductsOnBinderClean env varAbsIdx curDepth d ||
    exprInductsOnBinderClean env varAbsIdx (curDepth + 1) b
  | .letE _ t v b _ =>
    exprInductsOnBinderClean env varAbsIdx curDepth t ||
    exprInductsOnBinderClean env varAbsIdx curDepth v ||
    exprInductsOnBinderClean env varAbsIdx (curDepth + 1) b
  | .mdata _ b => exprInductsOnBinderClean env varAbsIdx curDepth b
  | _ => false

/-- Scan the text following an opening `(`, with `depth` further parentheses open inside it: true
    iff the matching `)` is the very last character. Delimiters inside string literals (`inString`)
    and character literals are skipped. -/
def closesOuterParenAtEnd : (depth : Nat) → (inString : Bool) → List Char → Bool
  | _,     _,     []                                => false
  | d,     true,  '\\' :: _ :: rest                 => closesOuterParenAtEnd d true rest
  | d,     inStr, '"' :: rest                       => closesOuterParenAtEnd d (!inStr) rest
  | d,     true,  _ :: rest                         => closesOuterParenAtEnd d true rest
  | d,     false, '\'' :: '\\' :: _ :: '\'' :: rest => closesOuterParenAtEnd d false rest
  | d,     false, '\'' :: _ :: '\'' :: rest         => closesOuterParenAtEnd d false rest
  | d,     false, '(' :: rest                       => closesOuterParenAtEnd (d + 1) false rest
  | 0,     false, ')' :: rest                       => rest.isEmpty
  | d + 1, false, ')' :: rest                       => closesOuterParenAtEnd d false rest
  | d,     false, _ :: rest                         => closesOuterParenAtEnd d false rest

/-- True iff one matching pair of parentheses encloses all of `s`: `"(a + b)"` but not
    `"(a) + (b)"`. -/
def isOuterParenthesized (s : String) : Bool :=
  match s.toList with
  | '(' :: rest => closesOuterParenAtEnd 0 false rest
  | _           => false

/-- Determine whether an expression string needs parentheses when substituted as an argument. -/
def classifyRhsParens (rhsText : String) : RhsParenKind :=
  let t := rhsText.trimAscii.toString
  if t.isEmpty then .atomic
  else if isOuterParenthesized t then .atomic
  else if t.any (fun c => c == '(' || c == ' ' || c == '\n' || c == '\t' || c == '+' || c == '-' ||
      c == '*' || c == '/' || c == ':' || c == '=' || c == '∧' || c == '∨' || c == '→') then
    .needsParens
  else .atomic

/-- Format `rhsText` for substitution: parenthesized iff `needsParens`. -/
def formatSubstRhs (spec : AliasBinderSpec) : String :=
  match spec.rhsParens with
  | .atomic      => spec.rhsText.raw
  | .needsParens => "(" ++ spec.rhsText.raw ++ ")"

/-- Closed classification of whether a parsed binder declares one name or multiple names. -/
private inductive BinderSharing where
  | standalone
  | multiVar
  deriving BEq, DecidableEq

/-- Flatten parsed bracketed binders into `(binderName, binderSyntax, sharing)`. -/
private structure FlatBinderEntry where
  name    : Name
  stx     : Lean.Syntax
  sharing : BinderSharing

private def extractBinderNamesFromNode (stx : Lean.Syntax) : List Name :=
  match stx with
  | .node _ kind args =>
    if kind == ``Lean.Parser.Term.explicitBinder || kind == ``Lean.Parser.Term.implicitBinder then
      match (args[1]? : Option Lean.Syntax) with
      | some (.node _ `null ns) =>
        ns.toList.filterMap fun
          | .ident _ _ nm _ => some nm
          | _               => none
      | _ => []
    else if kind == `Lean.Parser.Term.strictImplicitBinder then
      match (args[1]? : Option Lean.Syntax) with
      | some (.node _ `null ns) =>
        ns.toList.filterMap fun
          | .ident _ _ nm _ => some nm
          | _               => none
      | _ => []
    else if kind == `Lean.Parser.Term.instBinder then
      match (args[1]? : Option Lean.Syntax) with
      | some (.node _ `null ns) =>
        ns.toList.filterMap fun
          | .ident _ _ nm _ => some nm
          | _               => none
      | _ => [`_inst]
    else if kind == `Lean.Parser.Term.simpleBinder then
      match (args[0]? : Option Lean.Syntax) with
      | some (.ident _ _ nm _) => [nm]
      | _                      => []
    else []
  | _ => []

private def flattenBinders (sig : Lean.Syntax) : List FlatBinderEntry :=
  (sigBinderList sig).flatMap fun b =>
    let nms := extractBinderNamesFromNode b
    let sharing : BinderSharing :=
      match nms with
      | [] | [_] => .standalone
      | _ :: _ :: _ => .multiVar
    nms.map fun nm => { name := nm, stx := b, sharing := sharing }

/-- Extract the RHS text of an equality binder `(hv : v = rhs)` or `(hv : rhs = v)` directly from
    its parsed `Lean.Syntax` node. -/
private def extractEqBinderRhsText (src : SourceBytes) (hypStx : Lean.Syntax)
    (orient : AliasOrientation) : Option String :=
  let rec findEqNode : Lean.Syntax → Option (Lean.Syntax × Lean.Syntax)
    | .node _ kind args =>
      if kind == `«term_=_» then
        match args[0]?, args[2]? with
        | some lhs, some rhs => some (lhs, rhs)
        | _, _               => none
      else
        args.attach.findSome? fun ⟨a, _⟩ => findEqNode a
    | _ => none
  termination_by stx => sizeOf stx
  decreasing_by
    have := Array.sizeOf_lt_of_mem ‹_›
    simp_wf
    omega
  match findEqNode hypStx with
  | some (lhs, rhs) =>
    let target := match orient with
      | .varLeft  => rhs
      | .varRight => lhs
    let txt := syntaxText src target
    if txt.isEmpty then none else some txt
  | none => none

/-- Strip up to `n` leading lambda binders (and `mdata`) so `exprUsesBinder` inspects the
    declaration body rather than the deleted alias hypothesis's own lambda domain type. -/
private def stripNLams : Nat → Expr → Expr
  | 0, e => e
  | n + 1, .lam _ _ b _ => stripNLams n b
  | n, .mdata _ b => stripNLams n b
  | _, e => e

/-- Check whether `cmd` is a non-auxiliary theorem or definition carrying an alias binder
    `(v : T)` paired with `(hv : v = rhs)` or `(hv : rhs = v)`. -/
def detectAliasBindersInCommand (env : Environment) (src : SourceBytes) (cmd : ParsedCommand) :
    List AliasBinderSpec :=
  match commandDeclName? cmd.stx, commandSigAndVal? cmd.stx with
  | some rawNm, some (sig, val) =>
    let envNm := resolveOrRaw env rawNm
    let tyVal? :=
      match env.find? envNm with
      | some (.thmInfo tv)  => some (tv.type, tv.value)
      | some (.defnInfo dv) => some (dv.type, dv.value)
      | _                   => none
    match tyVal? with
    | none => []
    | some (ty, valExpr) =>
      let (telescope, bodyTy) := exprTelescopeGo 0 [] ty
      let bodyVal := stripNLams telescope.length valExpr
      let flat := flattenBinders sig
      telescope.filterMap fun (_, dom, hypDepth) =>
        match aliasEqParts? hypDepth dom with
        | none => none
        | some (varIdx, orient, _) =>
          match telescope[varIdx]?, flat[varIdx]?, flat[hypDepth]? with
          | some (varNm, _, _), some varEntry, some hypEntry =>
            -- Check RHS text directly from CST binder.
            match extractEqBinderRhsText src hypEntry.stx orient with
            | none => none
            | some rhsStr =>
              let usedInOtherBinders :=
                telescope.any fun (_, bdom, bd) =>
                  bd != hypDepth && bd != varIdx && exprUsesBinder varIdx bd bdom
              let usedInConcl := exprUsesBinder varIdx telescope.length bodyTy
              let usedInVal := exprUsesBinder varIdx telescope.length bodyVal
              let isIndexed :=
                syntaxInductsOnVar val varNm || exprInductsOnBinderClean env varIdx 0 valExpr
              let useKind : AliasUseKind :=
                if usedInOtherBinders || usedInConcl || usedInVal then .used else .unused
              let outcome : AliasPlanOutcome :=
                if isIndexed then .failClosedIndexedInduction
                else match useKind with
                  | .unused => .deleteUnused
                  | .used   => .substituteUsed
              some {
                declName     := envNm
                varName      := varEntry.name
                varBinderIdx := FiniteCount.saturate varIdx
                hypName      := hypEntry.name
                hypBinderIdx := FiniteCount.saturate hypDepth
                orientation  := orient
                rhsText      := NonEmptyText.ofOr "rhs" rhsStr
                rhsParens    := classifyRhsParens rhsStr
                useKind      := useKind
                outcome      := outcome
              }
          | _, _, _ => none
  | _, _ => []

/-- Collect no-op `subst hv` / `clear hv` / `rw [hv]` / `rw [← hv]` tactic spans inside `stx`
    that reference `hypName`. -/
private def collectNoopHypTacticPatches (src : SourceBytes) (stx : Lean.Syntax) (hypName : Name) :
    List (RawSpanPatch × NoopTacticKind) :=
  let rec go (node : Lean.Syntax) : List (RawSpanPatch × NoopTacticKind) :=
    match node with
    | .node _ kind args =>
      let here? : Option NoopTacticKind :=
        if kind == `Lean.Parser.Tactic.subst then
          match args[1]? with
          | some target =>
            let names := collectAllIdentNames target
            if names.length == 1 && names.all (fun n => nameMatches n hypName) then
              some .substHyp
            else none
          | none => none
        else if kind == `Lean.Parser.Tactic.clear then
          match args[1]? with
          | some target =>
            let names := collectAllIdentNames target
            if names.length == 1 && names.all (fun n => nameMatches n hypName) then
              some .clearHyp
            else none
          | none => none
        else if kind == `Lean.Parser.Tactic.rwSeq then
          match (args[2]? : Option Lean.Syntax) with
          | some (.node _ `Lean.Parser.Tactic.rwRuleSeq rArgs) =>
            match (rArgs[1]? : Option Lean.Syntax) with
            | some (.node _ `null rules) =>
              -- Strip single-rule `rw [hv]` / `rw [← hv]` with no `at ...` location clause.
              let noLoc :=
                match (args[3]? : Option Lean.Syntax) with
                | some (.node _ `null locArgs) => locArgs.isEmpty
                | _                             => true
              if noLoc && rules.size == 1 then
                match (rules[0]? : Option Lean.Syntax) with
                | some (.node _ `Lean.Parser.Tactic.rwRule rrArgs) =>
                  match (rrArgs[1]? : Option Lean.Syntax) with
                  | some (.ident _ _ rn _) =>
                    if nameMatches rn hypName then some .rwHyp else none
                  | _ => none
                | _ => none
              else none
            | _ => none
          | _ => none
        else none
      match here? with
      | some tKind =>
        match mkExactAnchor? src node with
        | some anc =>
          let (ls, le) := expandToFullLineIfAlone src anc.span.startByte.val anc.span.endByte.val
          let delAnc :=
            match mkRangeAnchor? src anc.nodeKind ls le with
            | some a => a
            | none   => anc
          [(RawSpanPatch.delete delAnc, tKind)]
        | none => []
      | none =>
        (args.attach.toList.map fun ⟨a, _⟩ => go a).flatten
    | _ => []
  termination_by sizeOf node
  decreasing_by
    have := Array.sizeOf_lt_of_mem ‹_›
    simp_wf
    omega
  go stx

/-- Build deletion patches for the `v` and `hv` binders inside `sig`. Handles both separate
    single-variable binders `(v : T) (hv : v = rhs)` and shared multi-variable binders
    `(x v : T) (hv : v = rhs)` cleanly by deleting only the `v` identifier token inside a shared
    binder. -/
private def buildBinderDeletePatches (src : SourceBytes) (sig : Lean.Syntax)
    (spec : AliasBinderSpec) : Except String (List RawSpanPatch) :=
  let flat := flattenBinders sig
  match flat[spec.varBinderIdx.val]?, flat[spec.hypBinderIdx.val]? with
  | some varEntry, some hypEntry =>
    let mkDeleteEntry (entry : FlatBinderEntry) : Except String RawSpanPatch :=
      match entry.sharing with
      | .standalone =>
        match mkExactAnchor? src entry.stx with
        | none => .error "missing byte span for alias binder"
        | some anc =>
          let (ls, le) := expandToFullLineIfAlone src anc.span.startByte.val anc.span.endByte.val
          match mkRangeAnchor? src anc.nodeKind ls le with
          | some a => .ok (RawSpanPatch.delete a)
          | none   => .ok (RawSpanPatch.delete anc)
      | .multiVar =>
        -- Shared multi-variable binder e.g. `(x v : Nat)`: remove only the `v` token + trailing space.
        match entry.stx with
        | .node _ _ args =>
          match (args[1]? : Option Lean.Syntax) with
          | some (.node _ `null ns) =>
            match ns.toList.find? (fun
              | .ident _ _ nm _ => nm == entry.name
              | _               => false) with
            | some idStx =>
              match mkExactAnchor? src idStx with
              | none => .error "missing byte span for shared alias variable token"
              | some anc =>
                let s := anc.span.startByte.val
                let e := anc.span.endByte.val
                let e' := if e < src.raw.size && src.raw[e]? == some ' '.toUInt8 then e + 1 else e
                match mkRangeAnchor? src anc.nodeKind s e' with
                | some a => .ok (RawSpanPatch.delete a)
                | none   => .ok (RawSpanPatch.delete anc)
            | none => .error "could not locate alias variable token inside shared binder"
          | _ => .error "unexpected shared binder syntax"
        | _ => .error "unexpected binder node"
    do
      let pVar ← mkDeleteEntry varEntry
      let pHyp ← mkDeleteEntry hypEntry
      pure [pVar, pHyp]
  | _, _ => .error "alias binder indices out of bounds for declaration signature"

/-- Remove positional arguments `varIdx` and `hypIdx` from any `Lean.Parser.Term.app` call site
    calling `spec.declName` inside `stx`. -/
private def collectCallSiteArgDeletePatches (src : SourceBytes) (stx : Lean.Syntax)
    (spec : AliasBinderSpec) : List RawSpanPatch :=
  let rec go (node : Lean.Syntax) : List RawSpanPatch :=
    match node with
    | .node _ kind args =>
      let here : List RawSpanPatch :=
        if kind == ``Lean.Parser.Term.app then
          match (args[0]? : Option Lean.Syntax), (args[1]? : Option Lean.Syntax) with
          | some (.ident _ _ fnNm _), some (.node _ `null appArgs) =>
            if nameMatches fnNm spec.declName then
              let delIdx (idx : Nat) : List RawSpanPatch :=
                match appArgs[idx]? with
                | some argStx =>
                  match mkExactAnchor? src argStx with
                  | none => []
                  | some anc =>
                    let s := anc.span.startByte.val
                    let e := anc.span.endByte.val
                    -- Consume preceding single space so `f a b c` becomes `f a`.
                    let s' :=
                      if s > 0 && src.raw[s - 1]? == some ' '.toUInt8 then s - 1 else s
                    match mkRangeAnchor? src anc.nodeKind s' e with
                    | some a => [RawSpanPatch.delete a]
                    | none   => [RawSpanPatch.delete anc]
                | none => []
              delIdx spec.varBinderIdx.val ++ delIdx spec.hypBinderIdx.val
            else []
          | _, _ => []
        else []
      if !here.isEmpty then here
      else (args.attach.toList.map fun ⟨a, _⟩ => go a).flatten
    | _ => []
  termination_by sizeOf node
  decreasing_by
    have := Array.sizeOf_lt_of_mem ‹_›
    simp_wf
    omega
  go stx

/-- Plan pure `aliasHypothesis` elimination patches for `spec` inside `cmds` (zero `Eq.ndrec` /
    beta-redex adapters). Fails closed cleanly on `failClosedIndexedInduction`. -/
def planAliasElimination (src : SourceBytes) (cmd : ParsedCommand)
    (spec : AliasBinderSpec) (allCmds : List ParsedCommand) : Except String AliasPlanResult :=
  match spec.outcome with
  | .failClosedIndexedInduction =>
    .ok {
      spec            := spec
      outcome         := .failClosedIndexedInduction
      patches         := DisjointPatches.empty
      strippedTactics := []
    }
  | .deleteUnused =>
    match commandSigAndVal? cmd.stx with
    | none => .error "declaration missing signature or value"
    | some (sig, val) => do
      let binderPatches ← buildBinderDeletePatches src sig spec
      let noopPairs := collectNoopHypTacticPatches src val spec.hypName
      let noopPatches := noopPairs.map (·.1)
      let stripped := noopPairs.map (·.2)
      let callPatches :=
        (topologicalCommandOrder allCmds).flatMap fun callerNm =>
          match allCmds.find? (fun c => commandDeclName? c.stx == some callerNm) with
          | some callerCmd =>
            if commandDeclName? callerCmd.stx == commandDeclName? cmd.stx then []
            else collectCallSiteArgDeletePatches src callerCmd.stx spec
          | none => []
      let dp ← DisjointPatches.fromList (binderPatches ++ noopPatches ++ callPatches)
      .ok {
        spec            := spec
        outcome         := .deleteUnused
        patches         := dp
        strippedTactics := stripped
      }
  | .substituteUsed =>
    match commandSigAndVal? cmd.stx with
    | none => .error "declaration missing signature or value"
    | some (sig, val) => do
      let binderPatches ← buildBinderDeletePatches src sig spec
      let noopPairs := collectNoopHypTacticPatches src val spec.hypName
      let noopPatches := noopPairs.map (·.1)
      let stripped := noopPairs.map (·.2)
      let substText := formatSubstRhs spec
      -- Collect `.ident` spans for `v` strictly outside the deleted `v` and `hv` binders.
      let flat := flattenBinders sig
      let skipRange (anc : SubtreeAnchor) : Bool :=
        let s := anc.span.startByte.val
        let e := anc.span.endByte.val
        let overlapsBinder (idx : Nat) : Bool :=
          match flat[idx]? with
          | some be =>
            match mkExactAnchor? src be.stx with
            | some ba =>
              !(e ≤ ba.span.startByte.val || ba.span.endByte.val ≤ s)
            | none => false
          | none => false
        let overlapsNoop : Bool :=
          noopPatches.any fun np =>
            !(e ≤ np.anchor.span.startByte.val || np.anchor.span.endByte.val ≤ s)
        overlapsBinder spec.varBinderIdx.val ||
        overlapsBinder spec.hypBinderIdx.val ||
        overlapsNoop
      let targetSpans := (collectIdentSpansMatching src cmd.stx spec.varName).filter (!skipRange ·)
      let substPatches := targetSpans.filterMap fun anc => mkTextPatch? anc substText
      let callPatches :=
        (topologicalCommandOrder allCmds).flatMap fun callerNm =>
          match allCmds.find? (fun c => commandDeclName? c.stx == some callerNm) with
          | some callerCmd =>
            if commandDeclName? callerCmd.stx == commandDeclName? cmd.stx then []
            else collectCallSiteArgDeletePatches src callerCmd.stx spec
          | none => []
      let dp ← DisjointPatches.fromList (binderPatches ++ noopPatches ++ substPatches ++ callPatches)
      .ok {
        spec            := spec
        outcome         := .substituteUsed
        patches         := dp
        strippedTactics := stripped
      }

/-! ### Section 5: Cleanup 3 — `rawScalarIfChain` Lowering to `match` (`INV-TEMP-06`) -/

/-- True iff `stx` is a literal (number, char, string) or simple unqualified/qualified constructor
    token safe to place in a `match` arm pattern. -/
private def isLiteralOrCtorPattern (stx : Lean.Syntax) : Bool :=
  match stx with
  | .node _ kind _ =>
    kind == numLitKind || kind == strLitKind || kind == charLitKind || kind == scientificLitKind
  | .ident _ _ nm _ =>
    let s := lastNameComponent nm
    !s.isEmpty && (s.front.isUpper || nm == ``Bool.true || nm == ``Bool.false)
  | _ => false

/-- Match an equality test `x == k`, `k == x`, `x = k`, or `k = x` where one side is a literal or
    constructor pattern. Returns `(scrutineeText, patternText)`. -/
private def extractScalarEqTest (src : SourceBytes) (condStx : Lean.Syntax) :
    Option (String × String) :=
  match condStx with
  | .node _ kind args =>
    if kind == `«term_==_» || kind == `«term_=_» then
      match args[0]?, args[2]? with
      | some lhs, some rhs =>
        let lt := syntaxText src lhs
        let rt := syntaxText src rhs
        if isLiteralOrCtorPattern rhs && !lt.isEmpty && !rt.isEmpty then
          some (lt, rt)
        else if isLiteralOrCtorPattern lhs && !lt.isEmpty && !rt.isEmpty then
          some (rt, lt)
        else none
      | _, _ => none
    else none
  | _ => none

/-- Extract a plain (non-dependent `ite`) `if ... then ... else ...` ladder over a single
    scrutinee, terminating strictly on `sizeOf stx`. -/
private def extractIfLadder (src : SourceBytes) (stx : Lean.Syntax) :
    Option (String × List ScalarBranchArm × String) :=
  match stx with
  | .node _ `termIfThenElse args =>
    match h1 : args[1]?, h3 : args[3]?, h5 : args[5]? with
    | some condStx, some thenStx, some elseStx =>
      match extractScalarEqTest src condStx with
      | none => none
      | some (scrut, pat) =>
        let bodyTxt := syntaxText src thenStx
        if bodyTxt.isEmpty then none
        else
          let arm : ScalarBranchArm := {
            patternText := NonEmptyText.ofOr "_" pat
            bodyText    := NonEmptyText.ofOr "()" bodyTxt
          }
          match extractIfLadder src elseStx with
          | some (scrut', restArms, fallbackTxt) =>
            if scrut' == scrut then
              -- Reject duplicate literal keys rather than silently altering match reachability.
              if restArms.any (fun a => a.patternText.raw == pat) then none
              else some (scrut, arm :: restArms, fallbackTxt)
            else
              let elTxt := syntaxText src elseStx
              if elTxt.isEmpty then none
              else some (scrut, [arm], elTxt)
          | none =>
            let elTxt := syntaxText src elseStx
            if elTxt.isEmpty then none
            else some (scrut, [arm], elTxt)
    | _, _, _ => none
  | _ => none
termination_by sizeOf stx
decreasing_by
  have hmem : elseStx ∈ args := by
    rcases Array.getElem?_eq_some_iff.mp h5 with ⟨hlt, heq⟩
    rw [← heq]
    exact Array.getElem_mem hlt
  have := Array.sizeOf_lt_of_mem hmem
  simp_wf
  omega

/-- Detect outermost `rawScalarIfChain` ladders (`arms.length ≥ minArms`, default `3`) inside a
    command's syntax tree. -/
def detectScalarIfChains (src : SourceBytes) (cmd : ParsedCommand) (minArms : Nat := 3) :
    List ScalarIfChainCandidate :=
  let declNm := match commandDeclName? cmd.stx with | some nm => nm | none => .anonymous
  let rec go (stx : Lean.Syntax) : List ScalarIfChainCandidate :=
    match extractIfLadder src stx with
    | some (scrut, arms, fallback) =>
      if hLen : 2 ≤ arms.length ∧ minArms ≤ arms.length then
        match mkExactAnchor? src stx with
        | some anc =>
          [{
            declName      := declNm
            anchor        := anc
            scrutineeText := NonEmptyText.ofOr "x" scrut
            arms          := arms
            fallbackText  := NonEmptyText.ofOr "()" fallback
            armCountGeTwo := hLen.1
          }]
        | none => []
      else
        match stx with
        | .node _ _ args => (args.attach.toList.map fun ⟨a, _⟩ => go a).flatten
        | _              => []
    | none =>
      match stx with
      | .node _ _ args => (args.attach.toList.map fun ⟨a, _⟩ => go a).flatten
      | _              => []
  termination_by sizeOf stx
  decreasing_by
    all_goals
      have := Array.sizeOf_lt_of_mem ‹_›
      simp_wf
      omega
  go cmd.stx

/-- Render a lowered `match <scrutinee> with` block preserving base indentation. -/
def renderScalarMatch (src : SourceBytes) (cand : ScalarIfChainCandidate) : String :=
  let indent := lineIndentAt src cand.anchor.span.startByte.val
  let armIndent := indent
  let armLines := cand.arms.map fun a =>
    s!"{armIndent}| {a.patternText.raw} => {a.bodyText.raw}"
  let fallbackLine := s!"{armIndent}| _ => {cand.fallbackText.raw}"
  s!"match {cand.scrutineeText.raw} with\n" ++
    String.intercalate "\n" (armLines ++ [fallbackLine])

/-- Plan `rawScalarIfChain` → `match` lowering patches across `cmds`. -/
def planScalarIfChainLowering (src : SourceBytes) (cmds : List ParsedCommand)
    (minArms : Nat := 3) : Except String (List ScalarIfChainCandidate × DisjointPatches) := do
  let cands := cmds.flatMap fun c => detectScalarIfChains src c minArms
  let patches := cands.filterMap fun cand => mkTextPatch? cand.anchor (renderScalarMatch src cand)
  let dp ← DisjointPatches.fromList patches
  pure (cands, dp)

/-- Pure acceptance gate combining in-process elaboration status with transitive
    `Certificate.verifyProtectedClosure`. -/
def verifyCandidateResult (baseElabEnv : Environment) (candRes : ElabCandidateResult)
    (protectedRoots : List ProtectedRoot) : Bool :=
  if !candRes.isAccepted || !candRes.warnings.isEmpty then false
  else if protectedRoots.isEmpty then true
  else
    let closure := computeProtectedClosure baseElabEnv protectedRoots
    (verifyProtectedClosure baseElabEnv candRes.postEnv closure []).isAccepted

/-- Baseline constants of `baseElab` corresponding to those of `candRes`, keyed by candidate name.
    Read from `baseElab.postEnv`, not `baseElab.newConstants`: prebuilt baselines omit private and
    compiler-generated constants from the latter (`Color.ctorElim`, `mk.injEq`, ...), many of which
    legitimately use `Eq.ndrec`. Private names are retried under the baseline's compiled module,
    because candidates may be elaborated under an anonymous main module. -/
def baselineConstsFor (baseElab candRes : ElabCandidateResult)
    (fallbackMod? : Option Lean.Name := none) :
    Std.HashMap Lean.Name Lean.ConstantInfo :=
  let baseModule? :=
    baseElab.newConstants.keys.findSome? (moduleNameOf baseElab.postEnv) <|> fallbackMod?
  candRes.newConstants.filterMap fun nm _ =>
    baseElab.postEnv.find? nm <|> do
      let modName ← baseModule?
      let user ← privateToUserName? nm
      baseElab.postEnv.find? (mkPrivateNameCore modName user)

/-- True iff `candRes` introduces `Eq.ndrec` / `Eq.rec` relative to `baseElab`. -/
def candidateIntroducesAdapter (baseElab candRes : ElabCandidateResult)
    (fallbackMod? : Option Lean.Name := none) : Bool :=
  candIntroducesForbiddenRecursor
    (baselineConstsFor baseElab candRes fallbackMod?) candRes.newConstants

/-- `verifyCandidateResult` plus the kernel-`Expr` adapter guard: refuses any candidate whose
    elaborated constants introduce `Eq.ndrec` / `Eq.rec` relative to `baseElab`. -/
def verifyAdapterFreeCandidate (baseElab candRes : ElabCandidateResult)
    (protectedRoots : List ProtectedRoot) : Bool :=
  verifyCandidateResult baseElab.postEnv candRes protectedRoots &&
  !candidateIntroducesAdapter baseElab candRes

/-- Diagnostic suffix naming the adapter guard when it is what refused `candRes`. -/
def forbiddenRecursorNote (baseElab candRes : ElabCandidateResult) : String :=
  if candidateIntroducesAdapter baseElab candRes then
    " introduces Eq.ndrec/Eq.rec"
  else ""

/-! ### Section 6: Kernel Theorems (`INV-TEMP-06`) -/

/-- No protected root from `Certificate` is ever included in `ReexportPlan.deleted`.
    Enforces: INV-TEMP-06 -/
theorem reexportPlan_preserves_protected (plan : ReexportPlan)
    (r : ProtectedRoot) (hr : r ∈ plan.protectedRoots)
    (c : ReexportCandidate) (hc : c ∈ plan.deleted) :
    c.wrapperName ≠ r.name :=
  plan.protectedPreserved r hr c hc

/-- No protected root from `Certificate` is ever included in `DupTheoremPlan.deletions`.
    Enforces: INV-TEMP-06 -/
theorem dupTheoremPlan_preserves_protected (plan : DupTheoremPlan)
    (r : ProtectedRoot) (hr : r ∈ plan.protectedRoots)
    (d : DupTheoremDeletion) (hd : d ∈ plan.deletions) :
    d.dupKernel ≠ r.name :=
  plan.protectedPreserved r hr d hd

/-- Every `ReexportPlan` carries pairwise non-overlapping sorted patches.
    Enforces: INV-TEMP-06 -/
theorem reexportPlan_patches_disjoint (plan : ReexportPlan) :
    DisjointRawSpans plan.patches.patches :=
  plan.patches.disjoint

/-- No `aliasHypothesis` elimination outcome ever emits `Eq.ndrec`, `Eq.rec`, or beta-redex
    rebinding adapters, and no tactic in `TacticFallbackStep.all` renders a forbidden adapter.
    Enforces: INV-TEMP-06 -/
theorem aliasPlan_never_emits_adapter (res : AliasPlanResult) :
    res.outcome.emitsAdapter = false ∧
    ∀ step ∈ TacticFallbackStep.all,
      step.isAdapterTactic = false ∧ containsForbiddenAdapter step.render.raw = false := by
  refine ⟨?_, ?_⟩
  · cases res.outcome <;> rfl
  · intro step hMem
    simp only [TacticFallbackStep.all, List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨rfl, by decide⟩

/-- The kernel-`Expr` guard detects `Eq.ndrec`.
    Enforces: INV-TEMP-06 -/
theorem exprUsesForbiddenRecursor_eq_ndrec :
    exprUsesForbiddenRecursor (Lean.Expr.const ``Eq.ndrec []) = true := by decide

/-- The kernel-`Expr` guard detects `Eq.rec`.
    Enforces: INV-TEMP-06 -/
theorem exprUsesForbiddenRecursor_eq_rec :
    exprUsesForbiddenRecursor (Lean.Expr.const ``Eq.rec []) = true := by decide

/-- No accepted `Temper.Local` / `Temper.Hoist` candidate introduces `Eq.ndrec` / `Eq.rec`.
    Enforces: INV-TEMP-06 -/
theorem verifyAdapterFreeCandidate_no_recursor (baseElab candRes : ElabCandidateResult)
    (roots : List ProtectedRoot) (h : verifyAdapterFreeCandidate baseElab candRes roots = true) :
    candidateIntroducesAdapter baseElab candRes = false := by
  simp only [verifyAdapterFreeCandidate, Bool.and_eq_true, Bool.not_eq_true'] at h
  exact h.2

/-- If the outer parenthesis closes before the end of the text, the text is not enclosed by it. -/
theorem closesOuterParenAtEnd_early (c : Char) (rest : List Char) :
    closesOuterParenAtEnd 0 false (')' :: c :: rest) = false := rfl

theorem isOuterParenthesized_empty : isOuterParenthesized "" = false := by decide

theorem isOuterParenthesized_split : isOuterParenthesized "(a) + (b)" = false := by decide

theorem isOuterParenthesized_whole : isOuterParenthesized "(a + b)" = true := by decide

/-- Every `AliasPlanResult` carries pairwise non-overlapping sorted patches.
    Enforces: INV-TEMP-06 -/
theorem aliasPlanResult_patches_disjoint (res : AliasPlanResult) :
    DisjointRawSpans res.patches.patches :=
  res.patches.disjoint

/-- Every lowered `ScalarIfChainCandidate` has at least two arms by construction.
    Enforces: INV-TEMP-06 -/
theorem scalarIfChain_arms_ge_two (cand : ScalarIfChainCandidate) :
    2 ≤ cand.arms.length :=
  cand.armCountGeTwo

/-- Fixed fallback tactic order is exact (`rfl`, `simp`, `omega`, `grind`, `aesop`). -/
@[simp] theorem tacticFallback_exact_order :
    TacticFallbackStep.all.map (fun s => s.render.raw) =
      ["rfl", "simp", "omega", "grind", "aesop"] := rfl

end AspergillusV2.Temper.Local
