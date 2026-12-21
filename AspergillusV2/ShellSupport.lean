import Lean
import AspergillusV2.Types.Values
import AspergillusV2.Types.Values.Count
import AspergillusV2.Types.Domain
import AspergillusV2.TypeDoctrine
import AspergillusV2.SyntaxPatch
import AspergillusV2.Contraction
import AspergillusV2.Dedupe.CstClones
import AspergillusV2.Machine.Slice0

/-!
  Pure supporting domain records and helper functions shared by the thin `AspergillusV2Shell`
  adapters (`AspergillusV2.ShellSupport`).
  - Zero `IO`, zero `Lean.Json`, zero `partial`, zero `sorry`, zero `unsafe`, zero arbitrary fuel.
  - Zero raw primitives (`String`, `Nat`, `Bool`, `Option`, `ByteArray`, ...) in any `structure`
    or `inductive` field.
-/

namespace AspergillusV2.ShellSupport

open AspergillusV2.Types.Values
open AspergillusV2.Types.Domain
open AspergillusV2.TypeDoctrine
open AspergillusV2.SyntaxPatch
open AspergillusV2.Contraction
open AspergillusV2.Machine.Slice0

/-! ### Section 1: Closed Doctrine Check Summary & Outcome Records -/

/-- Validated summary of a clean doctrine inspection (zero raw primitives). -/
structure CleanSummary extends CleanReport where
  concepts : List ConceptBinding
  deriving Repr, BEq

namespace CleanSummary

def empty (packageName : PackageName) : CleanSummary :=
  { packageName := packageName, checkedDecls := FiniteCount.zero, checkedTheorems := FiniteCount.zero, concepts := [] }

end CleanSummary

/-- Closed outcome of a doctrine check (zero raw primitives). -/
inductive CheckOutcome where
  | clean      (summary : CleanSummary)
  | violations (items : List ViolationKind)
  deriving Repr, BEq

/-! ### Section 2: Pure Doctrine Path, Option & Module-Claim Helpers -/

def dedupList {α : Type} [BEq α] [Hashable α] (xs : List α) : List α :=
  (xs.foldl (init := (({} : Std.HashSet α), ([] : List α))) fun (seen, acc) x =>
    if seen.contains x then (seen, acc) else (seen.insert x, x :: acc)).2.reverse

/-- Format a prefixed non-empty diagnostic string for shell surfaces. -/
def mkDiag (prefixStr msg : String) : NonEmptyText :=
  NonEmptyText.ofOr "diag" s!"{prefixStr}{msg}"

def trimNonEmpty? (s : String) : Option String :=
  let t := s.trimAscii.toString
  if t.isEmpty then none else some t

def optValToString : Lean.LeanOptionValue → String
  | .ofString s => s
  | .ofBool b   => toString b
  | .ofNat n    => toString n

def decodeLeanOpts (opts : Array Lean.LeanOption) : Except String (List DecodedLeanOption) :=
  opts.toList.mapM fun o => do
    let k ← NonEmptyText.parse o.name.toString
    let v ← NonEmptyText.parse (optValToString o.value)
    pure { key := k, value := v }

def parseNonEmptyList (xs : Array String) : Except String (List NonEmptyText) :=
  xs.toList.mapM NonEmptyText.parse

def joinNormRelDir (a b : String) : String :=
  if a.isEmpty then b
  else if b.isEmpty then a
  else a ++ "/" ++ b

def moduleSlashed (modName : String) : String :=
  String.intercalate "/" (modName.splitOn ".")

def moduleRelPathIn (srcDirNorm : String) (modName : String) : String :=
  joinNormRelDir srcDirNorm (moduleSlashed modName ++ ".lean")

def moduleDirPrefixIn (srcDirNorm : String) (modName : String) : String :=
  joinNormRelDir srcDirNorm (moduleSlashed modName ++ "/")

def relPathToModuleName (srcDirNorm : String) (relPath : String) : String :=
  let stripped :=
    if !srcDirNorm.isEmpty && relPath.startsWith (srcDirNorm ++ "/") then
      (relPath.drop (srcDirNorm.length + 1)).toString
    else relPath
  let noExt := if stripped.endsWith ".lean" then (stripped.dropEnd 5).toString else stripped
  String.intercalate "." ((noExt.splitOn "/").filter (fun s => !s.isEmpty))

def claimTargetModules (effSrcNorm : String) (matchedRelPaths extraModNames : List String)
    (claimedRel : Std.HashSet String) (modToRel : Std.HashMap String String) :
    List String × Std.HashSet String × Std.HashMap String String :=
  let (modsRev, seen, claimed, m2r) := matchedRelPaths.foldl
    (init := ([], ({} : Std.HashSet String), claimedRel, modToRel)) fun (acc, seen, cl, mp) rel =>
      let cl' := cl.insert rel
      let mn := relPathToModuleName effSrcNorm rel
      if !mn.isEmpty && !seen.contains mn then (mn :: acc, seen.insert mn, cl', mp.insert mn rel)
      else (acc, seen, cl', mp)
  let (modsRev', _, claimed', m2r') := extraModNames.foldl
    (init := (modsRev, seen, claimed, m2r)) fun (acc, s, cl, mp) gm =>
      let rel := moduleRelPathIn effSrcNorm gm
      let cl' := cl.insert rel
      if !gm.isEmpty && !s.contains gm then (gm :: acc, s.insert gm, cl', mp.insert gm rel)
      else (acc, s, cl', mp)
  (modsRev'.reverse, claimed', m2r')

/-! ### Section 3: Pure External-Tool Environment Scrub Tables -/

def gitIsolatedConfigEnv : Array (String × Option String) := #[
  ("GIT_CONFIG_GLOBAL", some "/dev/null"),
  ("GIT_CONFIG_SYSTEM", some "/dev/null"),
  ("GIT_CONFIG_NOSYSTEM", some "1"),
  ("GIT_TERMINAL_PROMPT", some "0")
]

def gitSafeArgs : Array String := #[
  "-c", "core.fsmonitor=false",
  "-c", "core.hooksPath=/dev/null",
  "-c", "core.excludesFile=/dev/null",
  "-c", "core.attributesFile=/dev/null"
]

def gitScrubEnv : Array (String × Option String) := #[
  ("GIT_DIR", none),
  ("GIT_WORK_TREE", none),
  ("GIT_INDEX_FILE", none),
  ("GIT_COMMON_DIR", none),
  ("GIT_OBJECT_DIRECTORY", none),
  ("GIT_ALTERNATE_OBJECT_DIRECTORIES", none)
]

def lakeStaticScrubEnv : Array (String × Option String) := #[
  ("LEAN_PATH", none),
  ("LEAN_SYSROOT", none),
  ("LEAN_SRC_PATH", none),
  ("LEAN_AR", none),
  ("LEAN_CC", none),
  ("LAKE", none),
  ("LAKE_HOME", none),
  ("LAKE_CACHE_DIR", none),
  ("LAKE_OVERRIDE_LEAN", none),
  ("LAKE_PKG_URL_MAP", none),
  ("ELAN_HOME", none),
  ("ELAN_TOOLCHAIN", none)
]

/-! ### Section 4: Pure Lean 4 `ParserDescr` Decoding & CST Anchor Harvesting -/

def isRemovableTopLevelKind (k : Lean.SyntaxNodeKind) : Bool :=
  k == ``Lean.Parser.Command.declaration ||
  k == ``Lean.Parser.Command.in ||
  k == ``Lean.Parser.Command.mutual ||
  k == ``Lean.Parser.Command.open

def isRemovableNestedKind (k : Lean.SyntaxNodeKind) : Bool :=
  k == `Lean.Parser.Tactic.tacticHave__ ||
  k == `Lean.Parser.Tactic.tacticHave_

private def decodeStr? : Lean.Expr → Option String
  | .mdata _ e => decodeStr? e
  | .lit (.strVal s) => some s
  | _ => none

private def decodeBool? : Lean.Expr → Option Bool
  | .mdata _ e => decodeBool? e
  | .const nm _ =>
    if nm == ``Bool.true then some true
    else if nm == ``Bool.false then some false
    else none
  | _ => none

private def decodeNat? : Lean.Expr → Option Nat
  | .mdata _ e => decodeNat? e
  | .lit (.natVal n) => some n
  | .const nm _ =>
    if nm == ``Nat.zero then some 0
    else if nm == ``Lean.Parser.maxPrec then some Lean.Parser.maxPrec
    else if nm == ``Lean.Parser.argPrec then some Lean.Parser.argPrec
    else if nm == ``Lean.Parser.leadPrec then some Lean.Parser.leadPrec
    else none
  | .app (.app (.app (.const nm _) _) (.lit (.natVal n))) _ =>
    if nm == ``OfNat.ofNat then some n else none
  | .app (.const nm _) x =>
    if nm == ``Nat.succ then (decodeNat? x).map (· + 1) else none
  | _ => none

private def decodeName? : Lean.Expr → Option Lean.Name
  | .mdata _ e => decodeName? e
  | .const nm _ => if nm == ``Lean.Name.anonymous then some .anonymous else none
  | .app (.const nm _) a =>
    if nm == ``Lean.Name.mkStr1 then (decodeStr? a).map (Lean.Name.str .anonymous) else none
  | .app (.app (.const nm _) a) b =>
    if nm == ``Lean.Name.str then do return Lean.Name.str (← decodeName? a) (← decodeStr? b)
    else if nm == ``Lean.Name.num then do return Lean.Name.num (← decodeName? a) (← decodeNat? b)
    else if nm == ``Lean.Name.mkStr2 then do return Lean.Name.mkStr2 (← decodeStr? a) (← decodeStr? b)
    else none
  | .app (.app (.app (.const nm _) a) b) c =>
    if nm == ``Lean.Name.mkStr3 then do
      return Lean.Name.mkStr3 (← decodeStr? a) (← decodeStr? b) (← decodeStr? c)
    else none
  | .app (.app (.app (.app (.const nm _) a) b) c) d =>
    if nm == ``Lean.Name.mkStr4 then do
      return Lean.Name.mkStr4 (← decodeStr? a) (← decodeStr? b) (← decodeStr? c) (← decodeStr? d)
    else none
  | .app (.app (.app (.app (.app (.const nm _) a) b) c) d) e =>
    if nm == ``Lean.Name.mkStr5 then do
      return Lean.Name.mkStr5 (← decodeStr? a) (← decodeStr? b) (← decodeStr? c) (← decodeStr? d) (← decodeStr? e)
    else none
  | .app (.app (.app (.app (.app (.app (.const nm _) a) b) c) d) e) f =>
    if nm == ``Lean.Name.mkStr6 then do
      return Lean.Name.mkStr6 (← decodeStr? a) (← decodeStr? b) (← decodeStr? c)
        (← decodeStr? d) (← decodeStr? e) (← decodeStr? f)
    else none
  | _ => none

/-- Structurally decode a literal `Lean.ParserDescr` / `Lean.TrailingParserDescr` `Expr` stored
    in `.olean` without `env.evalConst` or `enableInitializersExecution` (zero fuel, zero `unsafe`). -/
def decodeParserDescr? (known : Std.HashMap Lean.Name Lean.ParserDescr) :
    Lean.Expr → Option Lean.ParserDescr
  | .mdata _ inner => decodeParserDescr? known inner
  | .const nm _ => known[nm]?
  | .app (.const nm _) a =>
    if nm == ``Lean.ParserDescr.const then (decodeName? a).map .const
    else if nm == ``Lean.ParserDescr.symbol then (decodeStr? a).map .symbol
    else if nm == ``Lean.ParserDescr.parser then (decodeName? a).bind (known[·]?)
    else none
  | .app (.app (.const nm _) a) b =>
    if nm == ``Lean.ParserDescr.nonReservedSymbol then do
      return .nonReservedSymbol (← decodeStr? a) (← decodeBool? b)
    else if nm == ``Lean.ParserDescr.cat then do
      return .cat (← decodeName? a) (← decodeNat? b)
    else if nm == ``Lean.ParserDescr.unary then do
      return .unary (← decodeName? a) (← decodeParserDescr? known b)
    else none
  | .app (.app (.app (.const nm _) a) b) c =>
    if nm == ``Lean.ParserDescr.unicodeSymbol then do
      return .unicodeSymbol (← decodeStr? a) (← decodeStr? b) (← decodeBool? c)
    else if nm == ``Lean.ParserDescr.binary then do
      return .binary (← decodeName? a) (← decodeParserDescr? known b) (← decodeParserDescr? known c)
    else if nm == ``Lean.ParserDescr.node then do
      return .node (← decodeName? a) (← decodeNat? b) (← decodeParserDescr? known c)
    else if nm == ``Lean.ParserDescr.nodeWithAntiquot then do
      return .nodeWithAntiquot (← decodeStr? a) (← decodeName? b) (← decodeParserDescr? known c)
    else none
  | .app (.app (.app (.app (.const nm _) a) b) c) d =>
    if nm == ``Lean.ParserDescr.trailingNode then do
      return .trailingNode (← decodeName? a) (← decodeNat? b) (← decodeNat? c) (← decodeParserDescr? known d)
    else if nm == ``Lean.ParserDescr.sepBy then do
      return .sepBy (← decodeParserDescr? known a) (← decodeStr? b) (← decodeParserDescr? known c) (← decodeBool? d)
    else if nm == ``Lean.ParserDescr.sepBy1 then do
      return .sepBy1 (← decodeParserDescr? known a) (← decodeStr? b) (← decodeParserDescr? known c) (← decodeBool? d)
    else none
  | _ => none

/-- Fixpoint-resolve all static `ParserDescr` / `TrailingParserDescr` constants regardless of
    module/declaration order. Terminates strictly on `pending.length` (zero fuel, zero `partial`). -/
def resolveDescrs (known : Std.HashMap Lean.Name Lean.ParserDescr)
    (pending : List (Lean.Name × Lean.Expr)) : Std.HashMap Lean.Name Lean.ParserDescr :=
  let (known', stillPending) :=
    pending.foldl (init := (known, ([] : List (Lean.Name × Lean.Expr)))) fun (k, rem) (nm, val) =>
      match decodeParserDescr? k val with
      | some d => (k.insert nm d, rem)
      | none   => (k, (nm, val) :: rem)
  if _h : stillPending.length < pending.length then
    resolveDescrs known' stillPending.reverse
  else
    known'
termination_by pending.length
decreasing_by
  simpa [List.length_reverse] using _h

/-- Walk backwards across ASCII horizontal indentation spaces/tabs on the current line. -/
def walkBackIndent (bs : ByteArray) : Nat → Nat
  | 0 => 0
  | i + 1 =>
    match bs[i]? with
    | some b =>
      if b == ' '.toUInt8 || b == '\t'.toUInt8 then walkBackIndent bs i else i + 1
    | none => i + 1

theorem walkBackIndent_le (bs : ByteArray) : ∀ i : Nat, walkBackIndent bs i ≤ i
  | 0 => Nat.le_refl 0
  | i + 1 => by
    unfold walkBackIndent
    cases bs[i]? with
    | none => exact Nat.le_refl _
    | some b =>
      dsimp only
      split
      · exact Nat.le_trans (walkBackIndent_le bs i) (Nat.le_succ i)
      · exact Nat.le_refl _

/-- Expand `[rawStart, rawEnd)` cleanly to full-line boundaries when `rawStart` is preceded only by
    line-leading horizontal whitespace and `rawEnd` is immediately followed by `'\n'`. Preserves
    UTF-8 boundaries and `start ≤ end ≤ bs.size`. -/
private def snapLineBounds (bs : ByteArray) (rawStart rawEnd : Nat) : Nat × Nat :=
  let lineStart :=
    let p := walkBackIndent bs rawStart
    if p == 0 then 0
    else if bs[p - 1]? == some '\n'.toUInt8 then p
    else rawStart
  let lineEnd :=
    if rawEnd < bs.size && bs[rawEnd]? == some '\n'.toUInt8 then rawEnd + 1 else rawEnd
  (lineStart, lineEnd)

private theorem snapLineBounds_le (bs : ByteArray) (rawStart rawEnd : Nat)
    (hOrd : rawStart ≤ rawEnd) (hBound : rawEnd ≤ bs.size) :
    (snapLineBounds bs rawStart rawEnd).1 ≤ (snapLineBounds bs rawStart rawEnd).2 ∧
    (snapLineBounds bs rawStart rawEnd).2 ≤ bs.size := by
  unfold snapLineBounds
  have hwb := walkBackIndent_le bs rawStart
  dsimp only
  have hStartLe :
      (if walkBackIndent bs rawStart == 0 then 0
       else if bs[walkBackIndent bs rawStart - 1]? == some '\n'.toUInt8 then walkBackIndent bs rawStart
       else rawStart) ≤ rawStart := by
    split
    · exact Nat.zero_le _
    · split
      · exact hwb
      · exact Nat.le_refl _
  have hEndBounds :
      rawEnd ≤ (if rawEnd < bs.size && bs[rawEnd]? == some '\n'.toUInt8 then rawEnd + 1 else rawEnd) ∧
      (if rawEnd < bs.size && bs[rawEnd]? == some '\n'.toUInt8 then rawEnd + 1 else rawEnd) ≤ bs.size := by
    split
    · rename_i hCond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond
      exact ⟨Nat.le_succ _, hCond.1⟩
    · exact ⟨Nat.le_refl _, hBound⟩
  exact ⟨Nat.le_trans hStartLe (Nat.le_trans hOrd hEndBounds.1), hEndBounds.2⟩

/-- Build a verified `SubtreeAnchor` from raw syntax offsets inside `src` (`INV-LIFT-04`). -/
def mkAnchor? (src : SourceBytes) (kind : Lean.SyntaxNodeKind) (stx : Lean.Syntax) :
    Option SubtreeAnchor :=
  match stx.getPos?, stx.getTailPos? with
  | some p, some q =>
    let rawStart := p.byteIdx
    let rawEnd := q.byteIdx
    if hBounds : rawStart ≤ rawEnd ∧ rawEnd ≤ src.raw.size then
      let snapped := snapLineBounds src.raw rawStart rawEnd
      have hSnapped := snapLineBounds_le src.raw rawStart rawEnd hBounds.1 hBounds.2
      have hEndMax : snapped.2 ≤ maxFileBytes := Nat.le_trans hSnapped.2 src.valid
      have hStartMax : snapped.1 ≤ maxFileBytes := Nat.le_trans hSnapped.1 hEndMax
      let startOff := ByteOffset.ofProof snapped.1 hStartMax
      let endOff := ByteOffset.ofProof snapped.2 hEndMax
      let span := ByteSpan.ofProof startOff endOff hSnapped.1
      match NonEmptyText.parse kind.toString with
      | .ok ne => some { nodeKind := ne, span := span }
      | .error _ => none
    else none
  | _, _ => none

/-- Structurally walk a parsed syntax tree to collect removable nested subtrees (e.g. `have`
    blocks inside tactic proofs), terminating strictly on `sizeOf stx`. -/
def collectNestedAnchors (src : SourceBytes) (stx : Lean.Syntax) : List SubtreeAnchor :=
  match stx with
  | .node _ kind args =>
    let here := if isRemovableNestedKind kind then (mkAnchor? src kind stx).toList else []
    let children := (args.attach.toList.map fun ⟨a, _⟩ => collectNestedAnchors src a).flatten
    here ++ children
  | _ => []
termination_by sizeOf stx
decreasing_by
  have := Array.sizeOf_lt_of_mem ‹_›
  simp_wf
  omega

/-- Deduplicate candidate anchors with identical `[startByte, endByte)` byte intervals. -/
def dedupAnchorsBySpan (anchors : List SubtreeAnchor) : List SubtreeAnchor :=
  (anchors.foldl (init := (({} : Std.HashSet (Nat × Nat)), ([] : List SubtreeAnchor))) fun (seen, acc) a =>
    let key := (a.span.startByte.val, a.span.endByte.val)
    if seen.contains key then (seen, acc)
    else (seen.insert key, a :: acc)).2.reverse

/-- Pure command-harvesting loop over `Lean.Parser.parseCommand`, terminating strictly on
    remaining bytes `src.raw.size - st.pos.byteIdx` (zero `IO`, zero fuel, zero `partial`). -/
def harvestSubtreeAnchorsPure (env : Lean.Environment) (inputCtx : Lean.Parser.InputContext)
    (src : SourceBytes) (initSt : Lean.Parser.ModuleParserState) : List SubtreeAnchor :=
  let pmctx : Lean.Parser.ParserModuleContext := { env := env, options := {} }
  let totalBytes := src.raw.size
  let rec go (st : Lean.Parser.ModuleParserState) (acc : List SubtreeAnchor) : List SubtreeAnchor :=
    if _hlt : st.pos.byteIdx < totalBytes then
      let (cmd, st', msgs) := Lean.Parser.parseCommand inputCtx pmctx st {}
      if cmd.getKind == ``Lean.Parser.Command.eoi then
        acc
      else
        let harvested :=
          if msgs.hasErrors || cmd.hasMissing then []
          else
            let top :=
              if isRemovableTopLevelKind cmd.getKind then
                (mkAnchor? src cmd.getKind cmd).toList
              else []
            let nested := collectNestedAnchors src cmd
            top ++ nested
        let acc' := harvested.reverse ++ acc
        if _hprog : st.pos.byteIdx < st'.pos.byteIdx then
          go st' acc'
        else
          acc'
    else
      acc
  termination_by totalBytes - st.pos.byteIdx
  decreasing_by omega
  dedupAnchorsBySpan (go initSt []).reverse

/-- True iff `k` is a nested `have` or `let` tactic syntax node. -/
def isRemovableHaveOrLetKind (k : Lean.SyntaxNodeKind) : Bool :=
  k == `Lean.Parser.Tactic.tacticHave__ ||
  k == `Lean.Parser.Tactic.tacticHave_ ||
  k == `Lean.Parser.Tactic.tacticLet__ ||
  k == `Lean.Parser.Tactic.tacticLet_

/-- True iff `stx` contains a `Lean.Parser.Command.private` modifier marking it `private`. -/
def isPrivateDeclSyntax (stx : Lean.Syntax) : Bool :=
  match stx with
  | .node _ kind args =>
    if kind == ``Lean.Parser.Command.private then true
    else
      args.attach.any fun ⟨a, _⟩ => isPrivateDeclSyntax a
  | _ => false
termination_by sizeOf stx
decreasing_by
  have := Array.sizeOf_lt_of_mem ‹_›
  simp_wf
  omega

/-- Extract the first `declId` identifier inside a command syntax tree. -/
def findCommandDeclIdent? (stx : Lean.Syntax) : Option Lean.Name :=
  match stx with
  | .node _ kind args =>
    if kind == ``Lean.Parser.Command.declId then
      match args[0]? with
      | some (Lean.Syntax.ident _ _ nm _) => some nm
      | _                                  => none
    else
      args.attach.foldl (init := none) fun acc ⟨a, _⟩ =>
        match acc with
        | some r => some r
        | none   => findCommandDeclIdent? a
  | _ => none
termination_by sizeOf stx
decreasing_by
  have := Array.sizeOf_lt_of_mem ‹_›
  simp_wf
  omega

/-- Extract the explicit bound identifier of a `have` or `let` tactic node (returns `none` for
    anonymous `have : ...` or wildcard `_`). -/
def extractHaveLetBinderName? (stx : Lean.Syntax) : Option Lean.Name :=
  let rec findIdent (node : Lean.Syntax) : Option Lean.Name :=
    match node with
    | .node _ kind args =>
      if kind == `Lean.Parser.Term.haveId || kind == `Lean.Parser.Term.letId then
        match args[0]? with
        | some (Lean.Syntax.ident _ _ nm _) => if nm.isAnonymous then none else some nm
        | _                                  => none
      else if kind == `Lean.Parser.Term.haveIdDecl || kind == `Lean.Parser.Term.letIdDecl then
        match _h0 : args[0]? with
        | some (Lean.Syntax.ident _ _ nm _) => if nm.isAnonymous then none else some nm
        | some child                         => findIdent child
        | none                               => none
      else
        args.attach.foldl (init := none) fun acc ⟨a, _⟩ =>
          match acc with
          | some r => some r
          | none   => findIdent a
    | _ => none
  termination_by sizeOf node
  decreasing_by
    · have hmem : child ∈ args := Array.mem_of_getElem? _h0
      have := Array.sizeOf_lt_of_mem hmem
      simp_wf
      omega
    · have := Array.sizeOf_lt_of_mem ‹_›
      simp_wf
      omega
  findIdent stx

/-- True iff `target` occurs as an identifier anywhere inside `stx` outside `[exclStart, exclEnd)`. -/
def identOccursOutsideSpan (stx : Lean.Syntax) (exclStart exclEnd : Nat) (target : Lean.Name) : Bool :=
  match stx with
  | .ident _ _ nm _ =>
    if nm == target then
      match stx.getPos?, stx.getTailPos? with
      | some p, some q => q.byteIdx ≤ exclStart || exclEnd ≤ p.byteIdx
      | _, _           => true
    else false
  | .node _ _ args =>
    args.attach.any fun ⟨a, _⟩ => identOccursOutsideSpan a exclStart exclEnd target
  | _ => false
termination_by sizeOf stx
decreasing_by
  have := Array.sizeOf_lt_of_mem ‹_›
  simp_wf
  omega

/-- True iff `span` is contained within any span in `ranges`. -/
def spanInsideAny (span : ByteSpan) (ranges : List ByteSpan) : Bool :=
  ranges.any fun r => r.startByte.val ≤ span.startByte.val && span.endByte.val ≤ r.endByte.val

/-- True iff `rawNm` (possibly qualified by `curNs`) matches a dead private name in `deadPrivNames`. -/
private def matchesDeadPrivateName (deadPrivNames : Std.HashSet String) (curNs : Lean.Name)
    (rawNm : Lean.Name) : Bool :=
  deadPrivNames.contains rawNm.toString ||
    deadPrivNames.contains (curNs ++ rawNm).toString ||
    (match rawNm with
     | .str _ _ =>
       deadPrivNames.toList.any fun full =>
         let fullStr := full
         let rawStr := rawNm.toString
         fullStr == rawStr || fullStr.endsWith ("." ++ rawStr)
     | _ => false)

/-- True iff `k` is a `simp` / `simp_all` / `dsimp` tactic node whose bracketed argument list can
    be pruned item-by-item. -/
def isSimpLikeTacticKind (k : Lean.SyntaxNodeKind) : Bool :=
  k == `Lean.Parser.Tactic.simp ||
  k == `Lean.Parser.Tactic.simpAll ||
  k == `Lean.Parser.Tactic.dsimp

/-- True iff `k` is an individual tactic step eligible for redundant-step deletion inside a
    multi-step `tacticSeq1Indented` block. -/
def isRemovableTacticStepKind (k : Lean.SyntaxNodeKind) : Bool :=
  k == `Lean.Parser.Tactic.rwSeq ||
  k == `Lean.Parser.Tactic.rewriteSeq ||
  k == `Lean.Parser.Tactic.dsimp ||
  k == `Lean.Parser.Tactic.tacticTry_ ||
  k == `Lean.Parser.Tactic.skip

/-- Build an exact (non-line-snapped) `SubtreeAnchor` for `[rawStart, rawEnd)` inside `src`. -/
private def mkExactSpanAnchor? (src : SourceBytes) (kindLabel : String) (rawStart rawEnd : Nat) :
    Option SubtreeAnchor :=
  if hBounds : rawStart ≤ rawEnd ∧ rawEnd ≤ src.raw.size then
    have hEndMax : rawEnd ≤ maxFileBytes := Nat.le_trans hBounds.2 src.valid
    have hStartMax : rawStart ≤ maxFileBytes := Nat.le_trans hBounds.1 hEndMax
    let span := ByteSpan.ofProof
      (ByteOffset.ofProof rawStart hStartMax)
      (ByteOffset.ofProof rawEnd hEndMax) hBounds.1
    match NonEmptyText.parse kindLabel with
    | .ok ne => some { nodeKind := ne, span := span }
    | .error _ => none
  else none

/-- True iff `arg` is a comma separator atom inside a `sepBy` syntax node. -/
private def isCommaAtom : Lean.Syntax → Bool
  | .atom _ "," => true
  | _           => false

/-- True iff `arg` is a bracketed `simp` / `simp_all` / `dsimp` argument item. -/
private def isSimpArgNode (arg : Lean.Syntax) : Bool :=
  let k := arg.getKind
  k == `Lean.Parser.Tactic.simpLemma ||
  k == `Lean.Parser.Tactic.simpErase ||
  k == `Lean.Parser.Tactic.simpStar

/-- Extract comma-aware inline deletion anchors for every argument item inside a `sepBy` node
    containing `simpLemma` / `simpErase` / `simpStar` children. -/
private def harvestSimpSepListAnchors (src : SourceBytes) (args : Array Lean.Syntax) :
    List SubtreeAnchor :=
  let listArgs := args.toList
  let indexed := listArgs.zipIdx
  let hasSimpArg := listArgs.any isSimpArgNode
  if !hasSimpArg then []
  else
    indexed.filterMap fun (item, idx) =>
      if !isSimpArgNode item then none
      else
        match item.getPos?, item.getTailPos? with
        | some p, some q =>
          let nextPair? :=
            match listArgs[idx + 1]? with
            | some sep =>
              if isCommaAtom sep then
                match listArgs[idx + 2]? with
                | some nxt =>
                  match nxt.getPos? with
                  | some np => some (p.byteIdx, np.byteIdx)
                  | none    => (sep.getTailPos?).map fun stp => (p.byteIdx, stp.byteIdx)
                | none => (sep.getTailPos?).map fun stp => (p.byteIdx, stp.byteIdx)
              else none
            | none => none
          let prevPair? :=
            if idx > 0 then
              match listArgs[idx - 1]? with
              | some sep =>
                if isCommaAtom sep then
                  (sep.getPos?).map fun sp => (sp.byteIdx, q.byteIdx)
                else none
              | none => none
            else none
          let (delStart, delEnd) :=
            match nextPair? with
            | some pr => pr
            | none =>
              match prevPair? with
              | some pr => pr
              | none    => (p.byteIdx, q.byteIdx)
          if delStart < delEnd then
            mkExactSpanAnchor? src "simpArg" delStart delEnd
          else none
        | _, _ => none

/-- Walk a `simp` / `simp_all` / `dsimp` tactic's bracketed argument group (handling Lean's
    `null` wrapper nodes around `"["`, `sepBy`, `"]"`) and emit comma-aware inline deletion
    anchors for each argument item. -/
private def collectSimpArgAnchors (src : SourceBytes) (stx : Lean.Syntax) : List SubtreeAnchor :=
  match stx with
  | .node _ _ args =>
    let direct := harvestSimpSepListAnchors src args
    if !direct.isEmpty then direct
    else
      (args.attach.toList.map fun ⟨a, _⟩ => collectSimpArgAnchors src a).flatten
  | _ => []
termination_by sizeOf stx
decreasing_by
  have := Array.sizeOf_lt_of_mem ‹_›
  simp_wf
  omega

/-- Extract removable `simp` argument items inside a `simp` / `simp_all` / `dsimp` node,
    strictly looking inside its optional `[ ... ]` bracketed section. -/
private def collectSimpTacticArgAnchors (src : SourceBytes) (args : Array Lean.Syntax) :
    List SubtreeAnchor :=
  args.toList.foldl (init := []) fun acc a =>
    match a with
    | .node _ _ subArgs =>
      let hasBracket := subArgs.any fun x => match x with | .atom _ "[" => true | _ => false
      if hasBracket then acc ++ collectSimpArgAnchors src a else acc
    | _ => acc

/-- Structurally collect targeted contraction anchors inside `cmd`:
    1. Explicit `have`/`let` bindings whose identifier is unused elsewhere in `cmd` (even when
       `cmd` uses implicit-hyp tactics — single-command elaboration verifies soundness!).
    2. Individual `simp` / `simp_all` / `dsimp` argument items inside `[...]`.
    3. Redundant tactic steps (`rw`, `rewrite`, `dsimp`, `try`, `skip`) inside multi-step
       `tacticSeq1Indented` sequences (`≥ 2` steps). -/
def collectTargetedNestedAnchors (src : SourceBytes) (cmd : Lean.Syntax)
    (stx : Lean.Syntax) : List SubtreeAnchor :=
  match stx with
  | .node _ kind args =>
    let here :=
      if isRemovableHaveOrLetKind kind then
        match mkAnchor? src kind stx, stx.getPos?, stx.getTailPos? with
        | some anc, some p, some q =>
          match extractHaveLetBinderName? stx with
          | some bn =>
            if !identOccursOutsideSpan cmd p.byteIdx q.byteIdx bn then [anc] else []
          | none => []
        | _, _, _ => []
      else if isSimpLikeTacticKind kind then
        collectSimpTacticArgAnchors src args
      else if kind == `Lean.Parser.Tactic.tacticSeq1Indented then
        match args[0]? with
        | some (Lean.Syntax.node _ _ items) =>
          let stepCount := (items.toList.filter fun it =>
            match it with | .missing => false | .atom _ _ => false | _ => true).length
          if stepCount ≥ 2 then
            items.toList.filterMap fun it =>
              if isRemovableTacticStepKind it.getKind then
                mkAnchor? src it.getKind it
              else none
          else []
        | _ => []
      else []
    let children := (args.attach.toList.map fun ⟨a, _⟩ =>
      collectTargetedNestedAnchors src cmd a).flatten
    here ++ children
  | _ => []
termination_by sizeOf stx
decreasing_by
  have := Array.sizeOf_lt_of_mem ‹_›
  simp_wf
  omega

/-- Fast zero-parse substring check indicating whether a Lean command or file may contain
    targeted nested contraction candidates (`have`, `let`, `simp`, `dsimp`, `rw`, `rewrite`,
    `try`, `skip`). -/
def hasPotentialNestedContractionSource (s : String) : Bool :=
  (s.splitOn "have ").length > 1 ||
  (s.splitOn "let ").length > 1 ||
  (s.splitOn "simp").length > 1 ||
  (s.splitOn "dsimp").length > 1 ||
  (s.splitOn "rw ").length > 1 ||
  (s.splitOn "rw[").length > 1 ||
  (s.splitOn "rewrite ").length > 1 ||
  (s.splitOn "try ").length > 1 ||
  (s.splitOn "skip").length > 1

/-- Collect targeted nested contraction anchors inside a single parsed command `cmd`
    (explicitly unused `have`/`let`, `simp`/`simp_all`/`dsimp` lemma arguments, and removable
    tactic steps inside multi-step `tacticSeq1Indented` blocks — verified strictly by
    single-command elaboration, with zero blanket skip on implicit-hyp tactics). -/
def harvestOrphanedHaveLetAnchorsInCmd (src : SourceBytes) (cmd : Lean.Syntax) :
    List SubtreeAnchor :=
  dedupAnchorsBySpan (collectTargetedNestedAnchors src cmd cmd)

/-- Harvest strictly shrinking deletion `SpanEdit`s for targeted nested contraction candidates
    inside a single parsed command (zero parsing, zero elaboration). -/
def harvestHaveLetEditsInCmd (cmdSrc : SourceBytes) (cmd : Lean.Syntax) : List SpanEdit :=
  match String.fromUTF8? cmdSrc.raw with
  | none => []
  | some s =>
    if !hasPotentialNestedContractionSource s then []
    else
      let anchors := harvestOrphanedHaveLetAnchorsInCmd cmdSrc cmd
      let edits := anchors.filterMap fun anchor =>
        if hPos : 0 < anchor.span.len then some (SpanEdit.delete anchor hPos) else none
      sortCandidatesDescending edits

/-- Apply a list of disjoint `SpanEdit` deletions in a single `DisjointPatches` pass without
    invoking any elaboration oracle. Returns `none` if patches overlap or do not shrink. -/
def applyBatchDeleteEditsUnchecked (curSrc : SourceBytes) (edits : List SpanEdit) :
    Option SourceBytes :=
  if edits.isEmpty then none
  else
    let patches : List RawSpanPatch := edits.map fun e =>
      { anchor := e.anchor, replacement := SourceBytes.empty }
    match DisjointPatches.fromList patches with
    | .error _ => none
    | .ok dp =>
      match applyDisjointPatchesSourceChecked curSrc dp with
      | .error _ => none
      | .ok batchSrc =>
        if batchSrc.size < curSrc.size then some batchSrc else none

/-- Build a command-replacement `RawSpanPatch` anchored to `[lineStart, rawEnd)` inside a file
    of size `totalBytes ≤ maxFileBytes`. -/
def mkCmdReplacePatch? (totalBytes lineStart rawEnd : Nat) (fileValid : totalBytes ≤ maxFileBytes)
    (replacement : SourceBytes) : Option RawSpanPatch :=
  if hB : lineStart ≤ rawEnd ∧ rawEnd ≤ totalBytes then
    let hEndMax : rawEnd ≤ maxFileBytes := Nat.le_trans hB.2 fileValid
    let hStartMax : lineStart ≤ maxFileBytes := Nat.le_trans hB.1 hEndMax
    let span := ByteSpan.ofProof
      (ByteOffset.ofProof lineStart hStartMax)
      (ByteOffset.ofProof rawEnd hEndMax) hB.1
    some { anchor := { nodeKind := NonEmptyText.ofLiteral "command", span := span }
           replacement := replacement }
  else none

/-- Targeted pure command-harvesting loop: emits ONLY
    (a) top-level `private` declarations whose name is in `deadPrivateNames`, and
    (b) (when `includeNested = true`) nested `have`/`let` statements whose explicit bound
        identifier is unused elsewhere in the enclosing command.
    Live public declarations and referenced private declarations are NEVER harvested. -/
def harvestTargetedAnchorsPure (env : Lean.Environment) (inputCtx : Lean.Parser.InputContext)
    (src : SourceBytes) (initSt : Lean.Parser.ModuleParserState)
    (deadPrivateNames : Std.HashSet String)
    (includeNested : Bool := true) :
    List SubtreeAnchor :=
  let pmctx : Lean.Parser.ParserModuleContext := { env := env, options := {} }
  let totalBytes := src.raw.size
  let rec go (st : Lean.Parser.ModuleParserState) (nsStack : List Lean.Name)
      (acc : List SubtreeAnchor) : List SubtreeAnchor :=
    if _hlt : st.pos.byteIdx < totalBytes then
      let (cmd, st', msgs) := Lean.Parser.parseCommand inputCtx pmctx st {}
      if cmd.getKind == ``Lean.Parser.Command.eoi then
        acc
      else
        let curNs := match nsStack with
          | h :: _ => h
          | []     => .anonymous
        let nextNsStack :=
          if cmd.getKind == ``Lean.Parser.Command.namespace then
            match cmd.getArgs[1]? with
            | some (Lean.Syntax.ident _ _ nm _) => (curNs ++ nm) :: nsStack
            | _                                  => nsStack
          else if cmd.getKind == ``Lean.Parser.Command.section then
            curNs :: nsStack
          else if cmd.getKind == ``Lean.Parser.Command.end then
            nsStack.drop 1
          else nsStack
        let harvested :=
          if msgs.hasErrors || cmd.hasMissing then []
          else
            let top :=
              if !deadPrivateNames.isEmpty &&
                  (cmd.getKind == ``Lean.Parser.Command.declaration) &&
                  isPrivateDeclSyntax cmd then
                match findCommandDeclIdent? cmd with
                | some rawNm =>
                  if matchesDeadPrivateName deadPrivateNames curNs rawNm then
                    (mkAnchor? src cmd.getKind cmd).toList
                  else []
                | none => []
              else []
            let nested :=
              if !includeNested then []
              else collectTargetedNestedAnchors src cmd cmd
            top ++ nested
        let acc' := harvested.reverse ++ acc
        if _hprog : st.pos.byteIdx < st'.pos.byteIdx then
          go st' nextNsStack acc'
        else
          acc'
    else
      acc
  termination_by totalBytes - st.pos.byteIdx
  decreasing_by omega
  dedupAnchorsBySpan (go initSt [] []).reverse

/-- Pure command-harvesting loop over `Lean.Parser.parseCommand` emitting Type-2-hashed
    `CstBlockEntry` records for `by ...` tactic blocks and test/fixture builder commands.
    Terminates strictly on remaining bytes `src.raw.size - st.pos.byteIdx` (zero fuel, zero `partial`). -/
def harvestCstBlocksPure (env : Lean.Environment) (inputCtx : Lean.Parser.InputContext)
    (filePath : NonEmptyText) (src : SourceBytes) (initSt : Lean.Parser.ModuleParserState)
    (minTacticNodes : Nat := AspergillusV2.Dedupe.CstClones.defaultMinTacticCstNodes)
    (minFixtureNodes : Nat := AspergillusV2.Dedupe.CstClones.defaultMinFixtureCstNodes) :
    List AspergillusV2.Dedupe.CstClones.CstBlockEntry :=
  let pmctx : Lean.Parser.ParserModuleContext := { env := env, options := {} }
  let totalBytes := src.raw.size
  let rec go (st : Lean.Parser.ModuleParserState)
      (acc : List AspergillusV2.Dedupe.CstClones.CstBlockEntry) :
      List AspergillusV2.Dedupe.CstClones.CstBlockEntry :=
    if _hlt : st.pos.byteIdx < totalBytes then
      let (cmd, st', msgs) := Lean.Parser.parseCommand inputCtx pmctx st {}
      if cmd.getKind == ``Lean.Parser.Command.eoi then
        acc
      else
        let harvested :=
          if msgs.hasErrors || cmd.hasMissing then []
          else
            AspergillusV2.Dedupe.CstClones.extractCstBlocksFromCommand
              filePath src cmd minTacticNodes minFixtureNodes
        let acc' := harvested.reverse ++ acc
        if _hprog : st.pos.byteIdx < st'.pos.byteIdx then
          go st' acc'
        else
          acc'
    else
      acc
  termination_by totalBytes - st.pos.byteIdx
  decreasing_by omega
  (go initSt []).reverse

/-! ### Section 5: Pure Temper Command Parsing, Patching & `InfoTree` Types (Zero Raw Primitives) -/

/-- Classification of a parsed top-level command boundary. -/
inductive CommandBoundary where
  | regular
  | endOfInput
  deriving Repr, BEq, DecidableEq

/-- A single parsed top-level command paired with its exact original UTF-8 byte span. -/
structure ParsedCommand where
  stx      : Lean.Syntax
  anchor   : SubtreeAnchor
  boundary : CommandBoundary

/-- Whether an elaborated tactic step closed a single goal (`1 → 0`). -/
inductive GoalClosureState where
  | closedSingleGoal
  | openOrMultiGoal
  deriving Repr, BEq, DecidableEq

/-- Whether an elaborated tactic step left any unassigned escaping metavariable. -/
inductive MVarEscapeState where
  | contained
  | escaping
  deriving Repr, BEq, DecidableEq

/-- Whether a closed goal's head (after peeling `mdata` and leading `forallE` binders) is
    `Eq`, `Iff`, or `HEq`. -/
inductive ReflexiveHeadClass where
  | reflexive
  | nonReflexive
  deriving Repr, BEq, DecidableEq

/-- Whether a closed goal type has zero free variables and zero expression metavariables. -/
inductive GoalGroundness where
  | groundClosed
  | hasFreeVars
  deriving Repr, BEq, DecidableEq

/-- Whether a closed goal type or any non-implementation-detail local hypothesis mentions
    linear arithmetic carriers or operations. -/
inductive ArithPresence where
  | hasLinearArith
  | noLinearArith
  deriving Repr, BEq, DecidableEq

/-- Structural role of a tactic syntax node inside a proof block. -/
inductive TacticSpanRole where
  | goalRoot
  | branchRoot
  | nestedStep
  deriving Repr, BEq, DecidableEq

/-- Whether a subproof term contains an unused `letE` or unused beta-redex binding. -/
inductive UnusedLetState where
  | hasUnusedLet
  | noUnusedLet
  deriving Repr, BEq, DecidableEq

/-- Whether the elaborated `Environment` imports `Aesop` (structural gate preventing
    `.aesopTac` emission when `Aesop` is unavailable). -/
inductive AesopAvailability where
  | aesopImported
  | noAesop
  deriving Repr, BEq, DecidableEq

/-- Closed proof-class metadata extracted directly from Lean `TacticInfo`, `MetavarContext`,
    `LocalContext`, and assigned subproof `Expr` (zero raw primitives). -/
structure GoalProofClass where
  reflexiveHead      : ReflexiveHeadClass
  groundness         : GoalGroundness
  arithPresence      : ArithPresence
  spanRole           : TacticSpanRole
  stepCount          : FiniteCount
  hasUnusedProofLet  : UnusedLetState
  aesop              : AesopAvailability
  subproofUsedLemmas : List NonEmptyText
  deriving Repr, BEq, DecidableEq

namespace GoalProofClass

/-- Default conservative classification when no single closed goal is available. -/
def empty (spanRole : TacticSpanRole := .nestedStep) (stepCount : FiniteCount := FiniteCount.zero)
    (aesop : AesopAvailability := .noAesop) :
    GoalProofClass :=
  { reflexiveHead      := .nonReflexive
    groundness         := .hasFreeVars
    arithPresence      := .noLinearArith
    spanRole           := spanRole
    stepCount          := stepCount
    hasUnusedProofLet  := .noUnusedLet
    aesop              := aesop
    subproofUsedLemmas := [] }

end GoalProofClass

/-- Lightweight elaborated goal context captured from `TacticInfo` for direct `MetaM`
    subgoal pre-filtering (zero raw primitives). -/
structure GoalProbeContext where
  mctxBefore : Lean.MetavarContext
  goalMVarId : Lean.MVarId
  opts       : Lean.Options

/-- Snapshot of a single elaborated tactic step extracted from `InfoTree` (zero raw primitives). -/
structure TacticSnapshot where
  span        : ByteSpan
  syntaxKind  : Lean.SyntaxNodeKind
  goalsBefore : FiniteCount
  goalsAfter  : FiniteCount
  closure     : GoalClosureState
  mvarEscape  : MVarEscapeState
  goalClass   : GoalProofClass
  deriving Repr, BEq

/-- Closed acceptance outcome for an in-process candidate elaboration & kernel replay. -/
inductive ElabStatus where
  | accepted
  | rejected
  deriving Repr, BEq, DecidableEq

/-- Closed kernel-replay outcome for an in-process candidate elaboration. -/
inductive ReplayStatus where
  | clean
  | failed (detail : NonEmptyText)
  deriving Repr, BEq, DecidableEq

/-- Recorded use or declaration of a non-standard axiom (`sorryAx`, `Lean.ofReduceBool`, custom). -/
structure BadAxiomUsage where
  declName  : Lean.Name
  axiomName : Lean.Name
  deriving Repr, BEq, DecidableEq

/-- Structured outcome of elaborating and kernel-replaying a candidate Lean buffer in-process
    (zero raw primitives). -/
structure ElabCandidateResult where
  status            : ElabStatus
  errors            : List NonEmptyText
  warnings          : List NonEmptyText
  heartbeats        : FiniteCount
  tactics           : List TacticSnapshot
  newConstants      : Std.HashMap Lean.Name Lean.ConstantInfo
  nonStandardAxioms : List BadAxiomUsage
  replay            : ReplayStatus
  postEnv           : Lean.Environment

namespace ElabCandidateResult

def isAccepted (r : ElabCandidateResult) : Bool :=
  match r.status with
  | .accepted => true
  | .rejected => false

end ElabCandidateResult

namespace TacticSnapshot

def isClosedContained (t : TacticSnapshot) : Bool :=
  match t.closure, t.mvarEscape with
  | .closedSingleGoal, .contained => true
  | _, _ => false

end TacticSnapshot

/-- Build an exact (non-line-snapped) `SubtreeAnchor` from `stx`'s `getPos?`/`getTailPos?`
    inside `src`, preserving all surrounding comments and trivia byte-for-byte. -/
def mkExactAnchor? (src : SourceBytes) (stx : Lean.Syntax) : Option SubtreeAnchor :=
  match stx.getPos?, stx.getTailPos? with
  | some p, some q =>
    let startIdx := p.byteIdx
    let endIdx := q.byteIdx
    if h : startIdx ≤ endIdx ∧ endIdx ≤ src.raw.size then
      have hEndMax : endIdx ≤ maxFileBytes := Nat.le_trans h.2 src.valid
      have hStartMax : startIdx ≤ maxFileBytes := Nat.le_trans h.1 hEndMax
      let span := ByteSpan.ofProof (ByteOffset.ofProof startIdx hStartMax)
        (ByteOffset.ofProof endIdx hEndMax) h.1
      match NonEmptyText.parse stx.getKind.toString with
      | .ok nk => some { nodeKind := nk, span := span }
      | .error _ => none
    else none
  | _, _ => none

/-- Pure command parsing loop over `Lean.Parser.parseCommand`, terminating strictly on remaining
    bytes `src.raw.size - st.pos.byteIdx` (zero fuel, zero `partial`). -/
def parseCommandsLoop (env : Lean.Environment) (inputCtx : Lean.Parser.InputContext)
    (src : SourceBytes) (st : Lean.Parser.ModuleParserState) (acc : List ParsedCommand) :
    Except String (List ParsedCommand) :=
  let pmctx : Lean.Parser.ParserModuleContext := { env := env, options := {} }
  let totalBytes := src.raw.size
  if _hlt : st.pos.byteIdx < totalBytes then
    let (cmd, st', msgs) := Lean.Parser.parseCommand inputCtx pmctx st {}
    if msgs.hasErrors then
      .error s!"parse error near byte {st.pos.byteIdx}"
    else if cmd.getKind == ``Lean.Parser.Command.eoi then
      .ok acc.reverse
    else
      let acc' :=
        match mkExactAnchor? src cmd with
        | some anchor => { stx := cmd, anchor := anchor, boundary := .regular } :: acc
        | none => acc
      if _hprog : st.pos.byteIdx < st'.pos.byteIdx then
        parseCommandsLoop env inputCtx src st' acc'
      else
        .ok acc'.reverse
  else
    .ok acc.reverse
termination_by src.raw.size - st.pos.byteIdx
decreasing_by omega

/-- Validate disjointness and splice command patches into `src`, preserving 100% of untouched
    spans (comments, whitespace, trivia) byte-for-byte. -/
def applyCommandPatches (src : SourceBytes) (patches : List RawSpanPatch) :
    Except String SourceBytes := do
  let disjoint ← DisjointPatches.fromList patches
  applyDisjointPatchesSourceChecked src disjoint

/-- True iff `nm` is a linear arithmetic carrier, relation, or operator recognized by `omega`. -/
private def isLinearArithName (nm : Lean.Name) : Bool :=
  nm == ``Nat || nm == ``Int || nm == ``Fin ||
  nm == ``UInt8 || nm == ``UInt16 || nm == ``UInt32 || nm == ``UInt64 ||
  nm == ``USize || nm == ``BitVec ||
  nm == ``LE.le || nm == ``LT.lt ||
  nm == ``HAdd.hAdd || nm == ``HSub.hSub || nm == ``HMul.hMul ||
  nm == ``HDiv.hDiv || nm == ``HMod.hMod || nm == ``OfNat.ofNat

/-- Classify whether `instGoalType` has a reflexive head (`Eq`, `Iff`, or `HEq`), reusing the
    authoritative `AspergillusV2.KernelEnv.returnTypeOf` helper. -/
private def classifyReflexiveHead (instGoalType : Lean.Expr) : ReflexiveHeadClass :=
  match (AspergillusV2.KernelEnv.returnTypeOf instGoalType).getAppFn with
  | .const nm _ =>
    if nm == ``Eq || nm == ``Iff || nm == ``HEq then .reflexive else .nonReflexive
  | _ => .nonReflexive

/-- Classify whether `instGoalType` is completely ground (zero free vars, zero expr mvars). -/
private def classifyGoalGroundness (instGoalType : Lean.Expr) : GoalGroundness :=
  if !instGoalType.hasFVar && !instGoalType.hasExprMVar then .groundClosed else .hasFreeVars

/-- True iff `e` references any linear arithmetic carrier, relation, or operator. -/
private def exprHasLinearArith (e : Lean.Expr) : Bool :=
  e.getUsedConstantsAsSet.any isLinearArithName

/-- Classify linear arithmetic presence from `instGoalType` and all non-implementation-detail
    local hypotheses in `lctx`. -/
private def classifyArithPresence (mctx : Lean.MetavarContext) (lctx : Lean.LocalContext)
    (instGoalType : Lean.Expr) : ArithPresence :=
  if exprHasLinearArith instGoalType then
    .hasLinearArith
  else
    let inLocal := lctx.decls.any fun decl? =>
      match decl? with
      | none => false
      | some decl =>
        if decl.isImplementationDetail then false
        else
          let (instTy, _) := Lean.instantiateMVarsCore mctx decl.type
          if exprHasLinearArith instTy then true
          else
            match decl.value? with
            | none => false
            | some v =>
              let (instVal, _) := Lean.instantiateMVarsCore mctx v
              exprHasLinearArith instVal
    if inLocal then .hasLinearArith else .noLinearArith

/-- Structurally classify a tactic syntax node's role from its `SyntaxNodeKind`. -/
def classifyTacticSpanRole (k : Lean.SyntaxNodeKind) : TacticSpanRole :=
  if k == ``Lean.Parser.Term.byTactic ||
     k == ``Lean.Parser.Tactic.tacticSeq ||
     k == ``Lean.Parser.Tactic.tacticSeq1Indented ||
     k == ``Lean.Parser.Tactic.tacticSeqBracketed then
    .goalRoot
  else if k == ``Lean.cdot ||
          k == ``Lean.cdotTk ||
          k == ``Lean.Parser.Tactic.inductionAlt ||
          k == ``Lean.Parser.Tactic.case ||
          k == ``Lean.Parser.Tactic.case' then
    .branchRoot
  else
    .nestedStep

private def isTacticSeqItem (s : Lean.Syntax) : Bool :=
  match s with
  | .missing => false
  | .atom _ _ => false
  | _ => true

private def countSepListSteps (args : Array Lean.Syntax) : Nat :=
  let items := args.toList.filter isTacticSeqItem
  items.length

/-- Structural count of tactic steps inside `stx` (returns `1` for an atomic tactic). -/
def countTacticSteps (stx : Lean.Syntax) : Nat :=
  match stx with
  | .node _ kind args =>
    if kind == ``Lean.Parser.Term.byTactic then
      match _h1 : args[1]? with
      | some child => countTacticSteps child
      | none => 1
    else if kind == ``Lean.Parser.Tactic.tacticSeq then
      match _h0 : args[0]? with
      | some child => countTacticSteps child
      | none => 1
    else if kind == ``Lean.Parser.Tactic.tacticSeq1Indented then
      match args[0]? with
      | some (Lean.Syntax.node _ _ items) => Nat.max 1 (countSepListSteps items)
      | _ => 1
    else if kind == ``Lean.Parser.Tactic.tacticSeqBracketed then
      match args[1]? with
      | some (Lean.Syntax.node _ _ items) =>
        let seqChild := items.find? fun a =>
          a.getKind == ``Lean.Parser.Tactic.tacticSeq ||
          a.getKind == ``Lean.Parser.Tactic.tacticSeq1Indented
        match seqChild with
        | some sc =>
          Nat.max 1 (countSepListSteps sc.getArgs)
        | none => Nat.max 1 (countSepListSteps items)
      | _ => 1
    else if kind == ``Lean.cdot ||
            kind == ``Lean.Parser.Tactic.inductionAlt ||
            kind == ``Lean.Parser.Tactic.case ||
            kind == ``Lean.Parser.Tactic.case' then
      let nested := args.attach.foldl (init := 0) fun acc ⟨a, _⟩ =>
        let ak := a.getKind
        if ak == ``Lean.Parser.Tactic.tacticSeq ||
           ak == ``Lean.Parser.Tactic.tacticSeq1Indented ||
           ak == ``Lean.Parser.Tactic.tacticSeqBracketed then
          acc + countTacticSteps a
        else acc
      Nat.max 1 nested
    else
      1
  | _ => 1
termination_by sizeOf stx
decreasing_by
  · have hmem : child ∈ args := Array.mem_of_getElem? _h1
    have := Array.sizeOf_lt_of_mem hmem
    simp_wf; omega
  · have hmem : child ∈ args := Array.mem_of_getElem? _h0
    have := Array.sizeOf_lt_of_mem hmem
    simp_wf; omega
  · have := Array.sizeOf_lt_of_mem ‹_›
    simp_wf; omega

/-- True iff `e` contains an unused `letE` binding or unused beta-redex `(fun _ => body) arg`. -/
private def exprHasUnusedProofLet : Lean.Expr → Bool
  | .letE _ t v body _ =>
    !body.hasLooseBVar 0 || exprHasUnusedProofLet t || exprHasUnusedProofLet v || exprHasUnusedProofLet body
  | .app (.lam _ d body _) a =>
    !body.hasLooseBVar 0 || exprHasUnusedProofLet d || exprHasUnusedProofLet body || exprHasUnusedProofLet a
  | .app f a =>
    exprHasUnusedProofLet f || exprHasUnusedProofLet a
  | .lam _ d body _ =>
    exprHasUnusedProofLet d || exprHasUnusedProofLet body
  | .forallE _ d body _ =>
    exprHasUnusedProofLet d || exprHasUnusedProofLet body
  | .mdata _ inner =>
    exprHasUnusedProofLet inner
  | .proj _ _ inner =>
    exprHasUnusedProofLet inner
  | _ => false

/-- Return the surface-usable lemma name if `nm` is an extractable non-auxiliary theorem,
    non-auxiliary definition/projection unfolding equation, or constructor suitable for
    `simp only [...]` (skipping internal kernel/recursor/compiler auxes and `private` names
    from other modules). -/
private def extractableSubproofLemmaName? (env : Lean.Environment) (nm : Lean.Name) :
    Option Lean.Name :=
  if nm.hasMacroScopes then none
  else if nm == ``Eq.refl || nm == ``Eq.symm || nm == ``Eq.trans ||
          nm == ``Eq.ndrec || nm == ``Eq.rec || nm == ``Eq.subst ||
          nm == ``Eq.mp || nm == ``Eq.mpr ||
          nm == ``congrArg || nm == ``congrFun || nm == ``congr ||
          nm == ``propext || nm == ``funext || nm == ``id ||
          nm == ``Iff.intro || nm == ``Iff.mp || nm == ``Iff.mpr ||
          nm == ``of_eq_true || nm == ``eq_true || nm == ``eq_false ||
          nm == ``of_decide_eq_true || nm == ``eq_self then none
  else
    let surface? : Option Lean.Name :=
      if Lean.isPrivateName nm then
        match env.getModuleIdxFor? nm with
        | some _ => none
        | none =>
          let u := AspergillusV2.KernelEnv.userName nm
          if u.isInternal || u.hasMacroScopes then none else some u
      else if nm.isInternal then none
      else some nm
    match surface? with
    | none => none
    | some surf =>
      match env.find? nm with
      | some (.thmInfo _) | some (.defnInfo _) =>
        if !Lean.isAuxRecursor env nm &&
           !Lean.isNoConfusion env nm &&
           !AspergillusV2.TypeDoctrine.isStructuralAuxDecl env nm then
          some surf
        else none
      | some (.ctorInfo _) =>
        if !Lean.isNoConfusion env nm &&
           !AspergillusV2.TypeDoctrine.isStructuralAuxDecl env nm then
          some surf
        else none
      | _ => none

/-- Extract deduplicated, deterministically sorted (capped at 16) theorem, definition unfolding,
    projection, and constructor constants referenced inside a single subgoal's assigned proof
    expression. -/
private def extractSubproofUsedLemmas (env : Lean.Environment) (subproofExpr : Lean.Expr) :
    List NonEmptyText :=
  let names := subproofExpr.getUsedConstantsAsSet.foldl (init := ([] : List String)) fun acc nm =>
    match extractableSubproofLemmaName? env nm with
    | some surf => surf.toString :: acc
    | none      => acc
  let deduped := dedupList names
  let sorted := (deduped.mergeSort (· ≤ ·)).take 16
  sorted.filterMap fun s =>
    match NonEmptyText.parse s with
    | .ok ne => some ne
    | .error _ => none

/-- Root component of a `Lean.Name`. -/
private def nameRootComponent : Lean.Name → Lean.Name
  | .str .anonymous s => .str .anonymous s
  | .num .anonymous n => .num .anonymous n
  | .str p _          => nameRootComponent p
  | .num p _          => nameRootComponent p
  | .anonymous        => .anonymous

/-- Structurally detect whether `Aesop` is imported or available in `env`. -/
def classifyAesopAvailability (env : Lean.Environment) : AesopAvailability :=
  let imported := env.header.moduleNames.any fun mn =>
    mn == `Aesop || nameRootComponent mn == `Aesop
  if imported || env.contains `Aesop.Frontend.Tactic.aesop then
    .aesopImported
  else
    .noAesop

/-- Derive the closed `GoalProofClass` directly from `TacticInfo` for a closed single-goal step.
    Short-circuits immediately on `nestedStep` nodes so `mctx`/`Expr` extraction only runs on
    selectable `goalRoot` and `branchRoot` spans. -/
private def classifyGoalProofClass (env : Lean.Environment) (aesop : AesopAvailability)
    (ti : Lean.Elab.TacticInfo) (g : Lean.MVarId) : GoalProofClass :=
  let role := classifyTacticSpanRole ti.stx.getKind
  let steps := FiniteCount.saturate (countTacticSteps ti.stx)
  if role == .nestedStep then
    GoalProofClass.empty .nestedStep steps aesop
  else
    let (reflHead, groundness, arith) : ReflexiveHeadClass × GoalGroundness × ArithPresence :=
      match ti.mctxBefore.findDecl? g with
      | none => (.nonReflexive, .hasFreeVars, .noLinearArith)
      | some mdecl =>
        let (instGoalType, _) := Lean.instantiateMVarsCore ti.mctxBefore mdecl.type
        (classifyReflexiveHead instGoalType,
         classifyGoalGroundness instGoalType,
         classifyArithPresence ti.mctxBefore mdecl.lctx instGoalType)
    let (unusedLet, usedLemmas) : UnusedLetState × List NonEmptyText :=
      match ti.mctxAfter.getExprAssignmentCore? g with
      | none => (.noUnusedLet, [])
      | some assigned =>
        let (instSubproof, _) := Lean.instantiateMVarsCore ti.mctxAfter assigned
        let ul := if exprHasUnusedProofLet instSubproof then .hasUnusedLet else .noUnusedLet
        let lemmas := extractSubproofUsedLemmas env instSubproof
        (ul, lemmas)
    { reflexiveHead      := reflHead
      groundness         := groundness
      arithPresence      := arith
      spanRole           := role
      stepCount          := steps
      hasUnusedProofLet  := unusedLet
      aesop              := aesop
      subproofUsedLemmas := usedLemmas }

/-- Check whether any goal metavariable from `ti.goalsBefore` has an unassigned metavariable
    remaining inside its instantiated assignment in `ti.mctxAfter`. -/
def tacticHasEscapingMVar (ti : Lean.Elab.TacticInfo) : MVarEscapeState :=
  if !ti.goalsAfter.isEmpty then
    .escaping
  else
    let mctx := ti.mctxAfter
    let escaped := ti.goalsBefore.any fun g =>
      match mctx.getExprAssignmentCore? g with
      | none => true
      | some e =>
        let (inst, _) := Lean.instantiateMVarsCore mctx e
        inst.hasExprMVar
    if escaped then .escaping else .contained

mutual
/-- Structurally walk an `InfoTree` (and its `PersistentArray` children) to extract
    `TacticSnapshot`s and optional `GoalProbeContext` entries for direct `MetaM` subgoal
    pre-filtering (zero fuel, zero `partial`). -/
def collectNodeTacticsWithProbes (env : Lean.Environment) (aesop : AesopAvailability)
    (opts : Lean.Options) (maxBytes : Nat) (fileValid : maxBytes ≤ maxFileBytes)
    (collectProbes : Bool)
    (node : Lean.PersistentArrayNode Lean.Elab.InfoTree)
    (cur : List TacticSnapshot × Std.HashMap (Nat × Nat) GoalProbeContext) :
    List TacticSnapshot × Std.HashMap (Nat × Nat) GoalProbeContext :=
  match node with
  | .node cs =>
    cs.attach.foldl (init := cur) fun c ⟨child, _⟩ =>
      collectNodeTacticsWithProbes env aesop opts maxBytes fileValid collectProbes child c
  | .leaf vs =>
    vs.attach.foldl (init := cur) fun c ⟨t, _⟩ =>
      collectTreeTacticsWithProbesGo env aesop opts maxBytes fileValid collectProbes t c
termination_by sizeOf node
decreasing_by
  all_goals
    have h := Array.sizeOf_lt_of_mem ‹_›
    simp_wf
    omega

def collectTreeTacticsWithProbesGo (env : Lean.Environment) (aesop : AesopAvailability)
    (opts : Lean.Options) (maxBytes : Nat) (fileValid : maxBytes ≤ maxFileBytes)
    (collectProbes : Bool) (tree : Lean.Elab.InfoTree)
    (acc : List TacticSnapshot × Std.HashMap (Nat × Nat) GoalProbeContext) :
    List TacticSnapshot × Std.HashMap (Nat × Nat) GoalProbeContext :=
  match tree with
  | .context _ inner =>
    collectTreeTacticsWithProbesGo env aesop opts maxBytes fileValid collectProbes inner acc
  | .hole _ => acc
  | .node info children =>
    let acc1 :=
      match info with
      | .ofTacticInfo ti =>
        match ti.stx.getPos?, ti.stx.getTailPos? with
        | some p, some q =>
          let s := p.byteIdx
          let e := q.byteIdx
          if h : s ≤ e ∧ e ≤ maxBytes then
            have hEndMax : e ≤ maxFileBytes := Nat.le_trans h.2 fileValid
            have hStartMax : s ≤ maxFileBytes := Nat.le_trans h.1 hEndMax
            let span := ByteSpan.ofProof (ByteOffset.ofProof s hStartMax)
              (ByteOffset.ofProof e hEndMax) h.1
            let gBefore := ti.goalsBefore.length
            let gAfter := ti.goalsAfter.length
            let closure : GoalClosureState :=
              if gBefore == 1 && gAfter == 0 then .closedSingleGoal else .openOrMultiGoal
            let goalClass : GoalProofClass :=
              match ti.goalsBefore, ti.goalsAfter with
              | [g], [] => classifyGoalProofClass env aesop ti g
              | _, _ =>
                GoalProofClass.empty (classifyTacticSpanRole ti.stx.getKind)
                  (FiniteCount.saturate (countTacticSteps ti.stx)) aesop
            let snap : TacticSnapshot := {
              span        := span
              syntaxKind  := ti.stx.getKind
              goalsBefore := FiniteCount.saturate gBefore
              goalsAfter  := FiniteCount.saturate gAfter
              closure     := closure
              mvarEscape  := tacticHasEscapingMVar ti
              goalClass   := goalClass
            }
            let probes' :=
              if collectProbes && goalClass.spanRole != .nestedStep then
                match ti.goalsBefore, ti.goalsAfter with
                | [g], [] =>
                  if (ti.mctxBefore.findDecl? g).isSome && !acc.2.contains (s, e) then
                    acc.2.insert (s, e) {
                      mctxBefore := ti.mctxBefore
                      goalMVarId := g
                      opts       := opts
                    }
                  else acc.2
                | _, _ => acc.2
              else acc.2
            (snap :: acc.1, probes')
          else acc
        | _, _ => acc
      | _ => acc
    let acc2 := collectNodeTacticsWithProbes env aesop opts maxBytes fileValid collectProbes children.root acc1
    children.tail.attach.foldl (init := acc2) fun c ⟨t, _⟩ =>
      collectTreeTacticsWithProbesGo env aesop opts maxBytes fileValid collectProbes t c
termination_by sizeOf tree
decreasing_by
  · simp_wf; omega
  · cases children; simp_wf; omega
  · cases children
    have h := Array.sizeOf_lt_of_mem ‹_›
    dsimp only at h
    simp_wf
    omega
end

/-- Walk an `InfoTree` once, returning both `TacticSnapshot`s and the `GoalProbeContext` map
    for closed single-goal `goalRoot`/`branchRoot` spans. -/
def collectTreeTacticsWithProbes (env : Lean.Environment) (opts : Lean.Options)
    (maxBytes : Nat) (fileValid : maxBytes ≤ maxFileBytes)
    (tree : Lean.Elab.InfoTree)
    (acc : List TacticSnapshot × Std.HashMap (Nat × Nat) GoalProbeContext) :
    List TacticSnapshot × Std.HashMap (Nat × Nat) GoalProbeContext :=
  let aesop := classifyAesopAvailability env
  collectTreeTacticsWithProbesGo env aesop opts maxBytes fileValid true tree acc

/-- Walk an `InfoTree`, returning `TacticSnapshot`s without retaining `MetavarContext` probes. -/
def collectTreeTactics (env : Lean.Environment) (maxBytes : Nat) (fileValid : maxBytes ≤ maxFileBytes)
    (tree : Lean.Elab.InfoTree) (acc : List TacticSnapshot) : List TacticSnapshot :=
  let aesop := classifyAesopAvailability env
  (collectTreeTacticsWithProbesGo env aesop {} maxBytes fileValid false tree (acc, {})).1

def sortTacticSnapshots (ts : List TacticSnapshot) : List TacticSnapshot :=
  ts.mergeSort fun a b =>
    a.span.startByte.val < b.span.startByte.val ||
      (a.span.startByte.val == b.span.startByte.val &&
        a.span.endByte.val ≤ b.span.endByte.val)

/-- Collect constants present in `afterMap` that were absent from `beforeMap`. -/
def collectMap2Delta (beforeMap afterMap : Lean.PersistentHashMap Lean.Name Lean.ConstantInfo) :
    Std.HashMap Lean.Name Lean.ConstantInfo :=
  afterMap.foldl (init := {}) fun acc nm ci =>
    if beforeMap.contains nm then acc else acc.insert nm ci

/-- Materialize all constants in a `PersistentHashMap` (e.g. a single file's `constants.map₂`). -/
def collectMap2All (m : Lean.PersistentHashMap Lean.Name Lean.ConstantInfo) :
    Std.HashMap Lean.Name Lean.ConstantInfo :=
  m.foldl (init := {}) fun acc nm ci => acc.insert nm ci

/-- Deterministic normalized import-closure key for single-slot `Environment` reuse in `temper`. -/
def importsKeyOf (imports : Array Lean.Import) : List (Lean.Name × Bool) :=
  (imports.toList.map fun i => (i.module, i.importAll)).mergeSort fun a b =>
    a.1.toString < b.1.toString || (a.1.toString == b.1.toString && (a.2 && !b.2))

/-- Parse a single command from `cmdSrc` under the live scope of `cmdState` (returns `none` on
    parse errors or missing syntax nodes). -/
def parseSingleCmdFromSource (cmdState : Lean.Elab.Command.State) (fileName : String)
    (cmdSrc : SourceBytes) : Option Lean.Syntax := do
  let srcStr ← String.fromUTF8? cmdSrc.raw
  let inputCtx := Lean.Parser.mkInputContext srcStr fileName
  let scope := match cmdState.scopes with
    | s :: _ => s
    | []     => { header := "" }
  let pmctx : Lean.Parser.ParserModuleContext := {
    env           := cmdState.env
    options       := scope.opts
    currNamespace := scope.currNamespace
    openDecls     := scope.openDecls
  }
  let (stx, _, msgs) := Lean.Parser.parseCommand inputCtx pmctx {} {}
  if msgs.hasErrors || stx.hasMissing then none else some stx

/-! ### Section 6: Pure Temper Module Selection & Topological Sort -/

/-- Select pure target modules from a validated `BuildGraphSnapshot` (excluding `testLib` and
    `shellLib`), falling back to `checkedModules` when no separate pure library exists. -/
def selectTemperTargetModules (snap : BuildGraphSnapshot) (checkedModules : List NonEmptyText) :
    List NonEmptyText :=
  let testLibName? : Option String :=
    match snap.exophial.testLib with
    | .named n => some n.raw
    | .unnamed => none
  let shellLibName? : Option String :=
    match snap.exophial.shellLib with
    | .named n => some n.raw
    | .unnamed => none
  let pureMods : List NonEmptyText :=
    (snap.libs.filter fun l =>
      testLibName? != some l.name.raw && shellLibName? != some l.name.raw).flatMap (·.modules)
  if pureMods.isEmpty then checkedModules else pureMods

/-- Deterministic bounded worker pool size for parallel isolated `temper` batch workers
    (`4` batch workers × `4` intra-file probe threads = `16` bounded active threads). -/
def maxParallelTemperWorkers : Nat := 4

/-- Deterministic bounded thread pool size for intra-file parallel command probing. -/
def maxIntraFileProbeThreads : Nat := 4

/-- Canonical string key for a normalized import tuple. -/
private def importTupleKey (k : List (Lean.Name × Bool)) : String :=
  String.intercalate "\x00" (k.map fun (n, all) => if all then s!"+{n}" else s!"-{n}")

/-- Remove the first occurrence of `target` from a normalized import list. -/
private def dropFirstImport (target : String) (xs : List (Lean.Name × Bool)) :
    Option (List (Lean.Name × Bool)) :=
  match xs with
  | [] => none
  | (nm, all) :: rest =>
    if nm.toString == target then some rest
    else (dropFirstImport target rest).map ((nm, all) :: ·)

/-- True iff `candMod`'s normalized import tuple equals `parentMod`'s tuple union `{parentMod}`
    and `parentMod` is a direct local dependency of `candMod`. -/
def isLinearImportChild
    (importKeys : Std.HashMap String (List (Lean.Name × Bool)))
    (localDeps : Std.HashMap String (List String))
    (parentMod : String) (candMod : String) : Bool :=
  let cDeps := match localDeps[candMod]? with | some ds => ds | none => []
  if !cDeps.contains parentMod then false
  else
    let pKey := match importKeys[parentMod]? with | some k => k | none => []
    let cKey := match importKeys[candMod]? with | some k => k | none => []
    match dropFirstImport parentMod cKey with
    | some stripped => stripped == pKey
    | none          => false

private def chainCandidateReady
    (importKeys : Std.HashMap String (List (Lean.Name × Bool)))
    (localDeps : Std.HashMap String (List String))
    (emitted : Std.HashSet String)
    (tailMod : String) (candMod : String) : Bool :=
  isLinearImportChild importKeys localDeps tailMod candMod &&
    let cDeps := match localDeps[candMod]? with | some ds => ds | none => []
    cDeps.all fun d => d == tailMod || emitted.contains d

/-- Greedily extend a linear topological chain `A → B → ...` by up to `remCap` modules. -/
private def extendLinearChain
    (importKeys : Std.HashMap String (List (Lean.Name × Bool)))
    (localDeps : Std.HashMap String (List String))
    (tailMod : String) (emitted : Std.HashSet String)
    (remCap : Nat) (pool : List String) : List String × List String :=
  match remCap with
  | 0 => ([], pool)
  | cap + 1 =>
    match pool.find? (chainCandidateReady importKeys localDeps emitted tailMod) with
    | none => ([], pool)
    | some nxt =>
      let pool' := pool.filter (· != nxt)
      let (more, rest) := extendLinearChain importKeys localDeps nxt (emitted.insert nxt) cap pool'
      (nxt :: more, rest)

private theorem extendLinearChain_rest_length_le
    (importKeys : Std.HashMap String (List (Lean.Name × Bool)))
    (localDeps : Std.HashMap String (List String))
    (tailMod : String) (emitted : Std.HashSet String)
    (remCap : Nat) (pool : List String) :
    (extendLinearChain importKeys localDeps tailMod emitted remCap pool).2.length ≤ pool.length := by
  induction remCap generalizing tailMod emitted pool with
  | zero => exact Nat.le_refl _
  | succ cap ih =>
    unfold extendLinearChain
    cases hf : pool.find? (chainCandidateReady importKeys localDeps emitted tailMod) with
    | none => exact Nat.le_refl _
    | some nxt =>
      dsimp only
      exact Nat.le_trans (ih nxt (emitted.insert nxt) (pool.filter (· != nxt)))
        (List.length_filter_le _ _)

/-- Chunk `xs` into consecutive sublists of size at most `maxChunk` (clamped to `≥ 1`). -/
private def chunkBounded (maxChunk : Nat) (xs : List String) : List (List String) :=
  let rec go (cap : Nat) (rem : List String) (acc : List (List String)) : List (List String) :=
    match cap, rem with
    | _, [] => acc.reverse
    | 0, h :: t => go 0 t ([h] :: acc)
    | k + 1, h :: t => go (k + 1) (t.drop k) ((h :: t.take k) :: acc)
  termination_by rem.length
  decreasing_by
    · simp
    · simp only [List.length_drop, List.length_cons]
      omega
  go maxChunk xs []

/-- Plan deterministic shared-`.olean`-base module batches for `temper`:
    1. **Exact-import-tuple grouping:** Modules in `orderedMods` sharing the exact same
       normalized import tuple (`importKeys`) are grouped into batches of up to `maxBatchSize`
       so one worker calls `importModules (loadExts := true)` once and reuses the immutable
       `baseEnv`.
    2. **Linear topological chaining:** Remaining singleton modules are chained `A → B → ...`
       (up to `maxBatchSize`) whenever `imports(B) = imports(A) ∪ {A}` so the worker passes
       `postEnv_A.setMainModule B` directly into `B` without calling `importModules` again. -/
def planSharedBaseBatches (orderedMods : List String)
    (importKeys : Std.HashMap String (List (Lean.Name × Bool)))
    (localDeps : Std.HashMap String (List String))
    (maxBatchSize : Nat := 6) : List (List String) :=
  let cap := Nat.max 1 maxBatchSize
  let deduped := dedupList orderedMods
  let keyOf (m : String) : String :=
    importTupleKey (match importKeys[m]? with | some k => k | none => [])
  let (groupKeysRev, groupMap) :=
    deduped.foldl (init := (([] : List String), ({} : Std.HashMap String (List String))))
      fun (keys, mp) m =>
        let k := keyOf m
        match mp[k]? with
        | some ms => (keys, mp.insert k (m :: ms))
        | none    => (k :: keys, mp.insert k [m])
  let (siblingBatchesRev, singletonsRev) :=
    groupKeysRev.reverse.foldl (init := (([] : List (List String)), ([] : List String)))
      fun (batches, singles) k =>
        let ms := match groupMap[k]? with | some xs => xs.reverse | none => []
        match ms with
        | []  => (batches, singles)
        | [s] => (batches, s :: singles)
        | _   =>
          let chunks := chunkBounded cap ms
          (chunks.reverse ++ batches, singles)
  let singletonSet : Std.HashSet String :=
    singletonsRev.foldl (init := {}) fun s m => s.insert m
  let singletonsOrdered := deduped.filter singletonSet.contains
  let preEmitted : Std.HashSet String :=
    deduped.foldl (init := {}) fun s m => if singletonSet.contains m then s else s.insert m
  let rec chainGo (rem : List String) (emitted : Std.HashSet String)
      (acc : List (List String)) : List (List String) :=
    match rem with
    | [] => acc.reverse
    | head :: tail =>
      let res := extendLinearChain importKeys localDeps head (emitted.insert head) (cap - 1) tail
      let emitted' := res.1.foldl (init := emitted.insert head) fun s m => s.insert m
      chainGo res.2 emitted' ((head :: res.1) :: acc)
  termination_by rem.length
  decreasing_by
    have hle := extendLinearChain_rest_length_le importKeys localDeps head (emitted.insert head) (cap - 1) tail
    simp only [List.length_cons]
    omega
  siblingBatchesRev.reverse ++ chainGo singletonsOrdered preEmitted []

/-- Deterministic topological sort of `(moduleName, localImports)` entries (dependencies first,
    ties broken lexicographically). Terminates strictly on `rem.length` (zero fuel, zero `partial`). -/
def topoSortModuleNames (entries : List (String × List String)) : List String :=
  let sorted := entries.mergeSort fun a b => a.1 ≤ b.1
  let rec go (rem : List (String × List String)) (emitted : Std.HashSet String)
      (acc : List String) : List String :=
    match rem with
    | [] => acc.reverse
    | head :: tail =>
      let ready := (head :: tail).filter fun (_, deps) =>
        deps.all fun d => emitted.contains d
      match ready with
      | (nm, _) :: _ =>
        let rem' := (head :: tail).filter fun e => e.1 != nm
        if _h : rem'.length < (head :: tail).length then
          go rem' (emitted.insert nm) (nm :: acc)
        else acc.reverse
      | [] =>
        go tail (emitted.insert head.1) (head.1 :: acc)
  termination_by rem.length
  decreasing_by
    · exact _h
    · simp
  go sorted {} []

end AspergillusV2.ShellSupport
