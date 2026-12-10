import Lean
import AspergillusV2.Types.Values
import AspergillusV2.Contraction
import AspergillusV2.ExprCompression

/-!
  `ExternalTool`-free Lean 4 CST harvesting and verified file contraction shell
  (`AspergillusV2Shell.ContractionOps`).
  - Deliberately imports ZERO `AspergillusV2Shell.ExternalTool` / `AspergillusV2Shell.Store`
    modules and invokes ZERO subprocess / dynamic-library primitives so downstream shells
    (e.g. `exophial5`) can import it directly without tripping `INV-ARCH-10`.
  - Uses Lean 4's built-in `Lean.Parser.parseHeader` + `Lean.Parser.parseCommand` over a safely
    hydrated `Init` parser environment (zero `unsafe`, zero `enableInitializersExecution`, zero
    compiler plugins) to harvest removable/shrinkable CST subtrees into verified `SubtreeAnchor`s
    (`startByte ≤ endByte ≤ bytes.size`, `INV-LIFT-04`).
  - Terminates strictly on the well-founded lexicographic measure `(cur.size, rem.length)`
    justified by `AspergillusV2.Contraction.applySpanEditSource_strictly_shrinks` (zero fuel,
    zero `partial`).
-/

namespace AspergillusV2Shell.ContractionOps

open AspergillusV2.Types.Values
open AspergillusV2.Contraction
open AspergillusV2.ExprCompression

/-- Exact summary of a verified file contraction run. -/
structure ContractionReport where
  beforeBytes   : Nat
  afterBytes    : Nat
  acceptedEdits : List SpanEdit
  rejectedEdits : List SpanEdit
  deriving Repr, BEq

private def isRemovableTopLevelKind (k : Lean.SyntaxNodeKind) : Bool :=
  k == ``Lean.Parser.Command.declaration ||
  k == ``Lean.Parser.Command.in ||
  k == ``Lean.Parser.Command.mutual ||
  k == ``Lean.Parser.Command.open

private def isRemovableNestedKind (k : Lean.SyntaxNodeKind) : Bool :=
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
    in `.olean` without `env.evalConst` or `enableInitializersExecution` (zero fuel, zero `unsafe`).
    References to previously decoded `ParserDescr` constants (such as `optConfig` inside `omega`)
    resolve in `O(1)` from `known` built in topological module/declaration order. -/
private def decodeParserDescr? (known : Std.HashMap Lean.Name Lean.ParserDescr) :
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
    module/declaration order (e.g. `posConfigItem → configItem → optConfig → omega`).
    Terminates strictly on `pending.length` (zero fuel, zero `partial`). -/
private def resolveDescrs (known : Std.HashMap Lean.Name Lean.ParserDescr)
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

/-- Hydrate `Lean.Parser.parserExtension` directly from `.olean` module entries of `env` by
    decoding static `ParserDescr` / `TrailingParserDescr` expressions and compiling them via
    `Lean.Parser.compileParserDescr` (zero `env.evalConst`, zero `unsafe`, works in standalone
    compiled executables without `enableInitializersExecution`). -/
private def hydrateParsers (env : Lean.Environment) : IO Lean.Environment := do
  let mut st := Lean.Parser.parserExtension.getState env
  let mut pending : List (Lean.Name × Lean.Expr) := []
  let ctx : Lean.ImportM.Context := { env, opts := {} }
  for hMod : modIdx in [0:env.header.moduleData.size] do
    let md := env.header.moduleData[modIdx]
    for (nm, ci) in md.constNames.zip md.constants do
      match ci with
      | .defnInfo dv =>
        let isDescr :=
          match dv.type with
          | .const tyNm _ => tyNm == ``Lean.ParserDescr || tyNm == ``Lean.TrailingParserDescr
          | _ => false
        if isDescr then
          pending := (nm, dv.value) :: pending
      | _ => pure ()
  let known := resolveDescrs {} pending.reverse
  for modIdx in [0:env.header.moduleNames.size] do
    let entries := Lean.Parser.parserExtension.ext.getModuleEntries env modIdx
    for e in entries do
      match e with
      | .global oe | .scoped _ oe =>
        match oe with
        | .token tk =>
          st := { st with tokens := st.tokens.insert tk tk }
        | .kind k =>
          st := { st with kinds := st.kinds.insert k }
        | .category catName declName behavior =>
          if !st.categories.contains catName then
            st := { st with categories := st.categories.insert catName { tables := {}, behavior, declName } }
        | .parser catName declName prio =>
          let decoded? : Option (Bool × Lean.ParserDescr) :=
            match env.find? declName, known[declName]? with
            | some (.defnInfo dv), some descr =>
              match dv.type with
              | .const nm _ =>
                if nm == ``Lean.ParserDescr then some (true, descr)
                else if nm == ``Lean.TrailingParserDescr then some (false, descr)
                else none
              | _ => none
            | _, _ => none
          if let some (leading, descr) := decoded? then
            match ← ((Lean.Parser.compileParserDescr st.categories descr).run ctx).toBaseIO with
            | .ok p =>
              match Lean.Parser.addParser st.categories catName declName leading p prio with
              | .ok cats =>
                let tokens := match Lean.Parser.addParserTokens st.tokens p.info with
                  | .ok tks => tks
                  | .error _ => st.tokens
                st := { st with categories := cats, tokens := tokens }
              | .error _ => pure ()
            | .error _ => pure ()
  return Lean.Parser.parserExtension.modifyState env (fun _ => st)

/-- Load an `Init`-hydrated parser environment using `Lean.searchPathRef` (or `LEAN_PATH` /
    `LEAN_SYSROOT` when unset), with an empty plugin array (`#[]`). -/
private def loadParserEnv : IO Lean.Environment := do
  let sp ← Lean.searchPathRef.get
  if sp.isEmpty then
    let mut discovered : Lean.SearchPath := []
    if let some lp ← IO.getEnv "LEAN_PATH" then
      discovered := discovered ++ System.SearchPath.parse lp
    if let some sr ← IO.getEnv "LEAN_SYSROOT" then
      discovered := discovered ++ [System.FilePath.mk sr / "lib" / "lean"]
    if !discovered.isEmpty then
      Lean.searchPathRef.set discovered
  match ← (Lean.importModules #[{ module := `Init }] {}).toBaseIO with
  | .ok env0 => hydrateParsers env0
  | .error _ => Lean.mkEmptyEnvironment

/-- Walk backwards across ASCII horizontal indentation spaces/tabs on the current line. -/
private def walkBackIndent (bs : ByteArray) : Nat → Nat
  | 0 => 0
  | i + 1 =>
    match bs[i]? with
    | some b =>
      if b == ' '.toUInt8 || b == '\t'.toUInt8 then walkBackIndent bs i else i + 1
    | none => i + 1

private theorem walkBackIndent_le (bs : ByteArray) : ∀ i : Nat, walkBackIndent bs i ≤ i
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
private def mkAnchor? (src : SourceBytes) (kind : Lean.SyntaxNodeKind) (stx : Lean.Syntax) :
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
private def collectNestedAnchors (src : SourceBytes) (stx : Lean.Syntax) : List SubtreeAnchor :=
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
private def dedupAnchorsBySpan (anchors : List SubtreeAnchor) : List SubtreeAnchor :=
  (anchors.foldl (init := (({} : Std.HashSet (Nat × Nat)), ([] : List SubtreeAnchor))) fun (seen, acc) a =>
    let key := (a.span.startByte.val, a.span.endByte.val)
    if seen.contains key then (seen, acc)
    else (seen.insert key, a :: acc)).2.reverse

/-- Parse a `.lean` source buffer using `env` + `Lean.Parser.parseHeader` +
    `Lean.Parser.parseCommand` and harvest verified `SubtreeAnchor`s (`INV-LIFT-04`). -/
def harvestSubtreeAnchorsWithEnv (env : Lean.Environment) (filePath : System.FilePath)
    (src : SourceBytes) : IO (Except String (List SubtreeAnchor)) := do
  let some srcStr := String.fromUTF8? src.raw
    | return .error s!"file '{filePath}' is not valid UTF-8"
  let inputCtx := Lean.Parser.mkInputContext srcStr filePath.toString
  let (_, initSt, _) ←
    match ← (Lean.Parser.parseHeader inputCtx).toBaseIO with
    | .ok r => pure r
    | .error e => return .error s!"Lean.Parser.parseHeader failed on '{filePath}': {e}"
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
  return .ok (dedupAnchorsBySpan (go initSt []).reverse)

/-- Harvest verified `SubtreeAnchor`s from `src` using an `Init`-hydrated Lean parser environment. -/
def harvestSubtreeAnchors (filePath : System.FilePath) (src : SourceBytes) :
    IO (Except String (List SubtreeAnchor)) := do
  let env ← loadParserEnv
  harvestSubtreeAnchorsWithEnv env filePath src

/-- Harvest strictly shrinking deletion `SpanEdit`s sorted in deterministic descending span-length
    order (HDD/Perses largest-subtree-first). -/
def harvestCandidateEditsWithEnv (env : Lean.Environment) (filePath : System.FilePath)
    (src : SourceBytes) : IO (Except String (List SpanEdit)) := do
  match ← harvestSubtreeAnchorsWithEnv env filePath src with
  | .error e => return .error e
  | .ok anchors =>
    let edits := anchors.filterMap fun anchor =>
      if hPos : 0 < anchor.span.len then some (SpanEdit.delete anchor hPos) else none
    return .ok (sortCandidatesDescending edits)

def harvestCandidateEdits (filePath : System.FilePath) (src : SourceBytes) :
    IO (Except String (List SpanEdit)) := do
  let env ← loadParserEnv
  harvestCandidateEditsWithEnv env filePath src

private def writeFileBytes (filePath : System.FilePath) (bs : ByteArray) : IO (Except String Unit) := do
  match ← (IO.FS.writeBinFile filePath bs).toBaseIO with
  | .ok () => return .ok ()
  | .error e => return .error s!"failed writing '{filePath}': {e}"

/-- Well-founded HDD/Perses contraction loop over real files on disk:
    - On an accepted shrink (`verify = true`), commits the strictly smaller buffer and re-harvests
      fresh CST byte spans (`cur.size` strictly decreases by `applySpanEditSource_strictly_shrinks`).
    - On a rejected shrink (`verify = false`), restores the previous bytes immediately and advances
      to the next candidate (`rem.length` strictly decreases). -/
private def contractLoop (env : Lean.Environment) (verify : System.FilePath → IO Bool)
    (filePath : System.FilePath) (initialBytes : Nat) (cur : SourceBytes) (rem : List SpanEdit)
    (accepted rejected : List SpanEdit) : IO (Except String ContractionReport) := do
  match rem with
  | [] =>
    return .ok {
      beforeBytes   := initialBytes
      afterBytes    := cur.size
      acceptedEdits := accepted.reverse
      rejectedEdits := rejected.reverse
    }
  | edit :: rest =>
    if hInBounds : edit.anchor.span.endByte.val ≤ cur.size then
      let shrunk := applySpanEditSource cur edit hInBounds
      match ← writeFileBytes filePath shrunk.raw with
      | .error e => return .error e
      | .ok () =>
        match ← (verify filePath).toBaseIO with
        | .error err =>
          let _ ← writeFileBytes filePath cur.raw
          return .error s!"verification oracle raised IO error on '{filePath}': {err}"
        | .ok true =>
          match ← harvestCandidateEditsWithEnv env filePath shrunk with
          | .error e =>
            let _ ← writeFileBytes filePath cur.raw
            return .error e
          | .ok fresh =>
            contractLoop env verify filePath initialBytes shrunk fresh (edit :: accepted) rejected
        | .ok false =>
          match ← writeFileBytes filePath cur.raw with
          | .error e => return .error e
          | .ok () =>
            contractLoop env verify filePath initialBytes cur rest accepted (edit :: rejected)
    else
      contractLoop env verify filePath initialBytes cur rest accepted (edit :: rejected)
termination_by (cur.size, rem.length)
decreasing_by
  all_goals simp_wf
  · exact Prod.Lex.left _ _ (applySpanEditSource_strictly_shrinks cur edit hInBounds)
  · exact Prod.Lex.right _ (Nat.lt_succ_self rest.length)
  · exact Prod.Lex.right _ (Nat.lt_succ_self rest.length)

/-- Deterministically contract a real `.lean` file in place using `verify` as the soundness oracle.
    Tries harvested CST `SpanEdit`s in descending byte-span order, commits a shrink only when
    `verify` returns `true`, and immediately restores the previous bytes on `false` (or IO error). -/
def contractLeanFileWith (verify : System.FilePath → IO Bool) (filePath : System.FilePath) :
    IO (Except String ContractionReport) := do
  let rawBytes ←
    match ← (IO.FS.readBinFile filePath).toBaseIO with
    | .ok bs => pure bs
    | .error e => return .error s!"failed reading '{filePath}': {e}"
  let initSrc ←
    match SourceBytes.parse rawBytes with
    | .ok sb => pure sb
    | .error e => return .error s!"cannot contract '{filePath}': {e}"
  let env ← loadParserEnv
  let initCandidates ←
    match ← harvestCandidateEditsWithEnv env filePath initSrc with
    | .ok cs => pure cs
    | .error e => return .error e
  contractLoop env verify filePath initSrc.size initSrc initCandidates [] []

/-- Load the compiled `.olean` modules listed in `targetModules` from `searchPath` (with an empty
    plugin array `#[]`, zero `ExternalTool` / `IO.Process` calls) and compute their deterministic
    elaborated-`Lean.Expr` complexity and ranked `AbstractionOpportunity` report. -/
def analyzeOleanComplexity (searchPath : Lean.SearchPath) (targetModules : List Lean.Name)
    (minSubtreeNodes : Nat := 12) (maxOpportunities : Nat := 25) :
    IO (Except String ElaborationComplexityReport) := do
  if targetModules.isEmpty then
    return .error "analyzeOleanComplexity: targetModules must be non-empty"
  let prevSearchPath ← Lean.searchPathRef.get
  try
    if !searchPath.isEmpty then
      Lean.searchPathRef.set searchPath
    let imports : Array Lean.Import :=
      (targetModules.map fun m => { module := m : Lean.Import }).toArray
    match ← (Lean.importModules imports {}).toBaseIO with
    | .error err =>
      return .error s!"analyzeOleanComplexity: Lean.importModules failed: {err}"
    | .ok env =>
      return .ok (analyzeEnvironmentComplexity env targetModules minSubtreeNodes maxOpportunities)
  finally
    Lean.searchPathRef.set prevSearchPath

end AspergillusV2Shell.ContractionOps
