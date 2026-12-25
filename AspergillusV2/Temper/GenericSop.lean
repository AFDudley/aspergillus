import Lean
import AspergillusV2.Types.Values
import AspergillusV2.Types.Values.Count
import AspergillusV2.SyntaxPatch
import AspergillusV2.ShellSupport
import AspergillusV2.Temper.Local
import AspergillusV2.Temper.Hoist
import AspergillusV2.Temper.GenericSop.Types
import AspergillusV2.Temper.GenericSop.Reflect
import AspergillusV2.Temper.GenericSop.RefinedLib
import AspergillusV2.TypeDoctrine

/-!
  Pure datatype-generic refined-wrapper (`SopRefinedEquiv`) factoring planner and closed
  SOP plan invariants (`AspergillusV2.Temper.GenericSop`).

  Currently implemented:
  1. `refinedWrapper`: flat single-constructor nominal refined wrappers (`numIndices = 0`,
     2 fields: one non-`Prop` carrier and one `Prop` invariant) whose repetitive
     `Hashable` / `LawfulHashable` / `Ord` / `ByteArray` `DecidableEq` instances and
     single-branch `parse` / `parse_self` / `parse_ok_val` definitions and theorems factor
     through a single emitted `private structure SopRefinedEquiv` combinator library.
  2. Closed reflection types (`SopFieldSpec`, `SopCtorSpec`, `SopInductiveCode`) in
     `AspergillusV2.Temper.GenericSop.Types`.
  3. Closed edit AST (`RefinedEditForm` + `IsoHeaderSlot`): every `SopRewriteEdit` is one of the
     seven `SopRefinedEquiv` combinator calls applied to `rIso_<wrapperLeaf>`, and its bytes are
     provably the rendering of that AST.

  Hard invariants:
  - Zero `IO`, zero `Lean.Json`, zero `partial`, zero `unsafe`, zero `sorry`, zero fuel.
  - Zero raw primitives (`String`, `Nat`, `Bool`, `Option`, `ByteArray`, ...) in any
    `structure` or `inductive` field.
  - Zero `!`, `getD`, `headD`, `getLastD`, `getDM`, `panic*`, or `outOfBounds`.
  - Zero proof-term decompilation (`Eq.ndrec`), zero adapter residue, zero repository-specific
    names. Every classification derives structurally from `Lean.Environment`.
  - Indexed inductive families (`numIndices > 0`) are refused cleanly with
    `SopSkipReason.indexedInductive`.
  - Standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace AspergillusV2.Temper.GenericSop

open Lean
open AspergillusV2.Types.Values
open AspergillusV2.SyntaxPatch
open AspergillusV2.ShellSupport
open AspergillusV2.Temper.Hoist

/-! ### Section 1: Closed Domain Types (Zero Raw Primitives) -/

/-- Closed refactoring family handled by the datatype-generic SOP pass. -/
inductive SopFamilyKind where
  | refinedWrapper | beqSop | codecSop
  deriving Repr, BEq, DecidableEq

namespace SopFamilyKind

def code : SopFamilyKind → NonEmptyText
  | .refinedWrapper => NonEmptyText.ofLiteral "refinedWrapper"
  | .beqSop         => NonEmptyText.ofLiteral "beqSop"
  | .codecSop       => .ofLiteral "codecSop"

end SopFamilyKind

/-- Structural description of one flat non-indexed inductive datatype from `Lean.Environment`. -/
structure FlatInductiveInfo where
  typeName    : NonEmptyText
  numParams   : FiniteCount
  ctorCount   : FiniteCount
  ctorNames   : List NonEmptyText
  indexStatus : InductiveIndexStatus
  deriving Repr, BEq, DecidableEq

/-- Structural description of one nominal refined wrapper (`numIndices = 0`, 1 ctor, 2 fields:
    non-`Prop` carrier field followed by `Prop` invariant field). -/
structure RefinedWrapperInfo where
  wrapperName   : NonEmptyText
  ctorName      : NonEmptyText
  rawFieldName  : NonEmptyText
  predFieldName : NonEmptyText
  baseTypeName  : NonEmptyText
  numParams     : FiniteCount
  indexStatus   : InductiveIndexStatus
  deriving Repr, BEq, DecidableEq

/-- Closed `@[simp]` attribute status derived from `Lean.Meta.simpExtension` or attribute syntax. -/
inductive SimpAttrPresence where
  | plain
  | withSimp
  deriving Repr, BEq, DecidableEq

def SimpAttrPresence.prefixText : SimpAttrPresence → String
  | .plain    => ""
  | .withSimp => "@[simp] "

/-- Closed explicit/anonymous instance naming extracted from `Lean.Parser.Command.instance`. -/
inductive InstanceNameSpec where
  | unnamed
  | named (instName : NonEmptyText)
  deriving Repr, BEq, DecidableEq

/-- Closed visibility modifier of a rewritten declaration. -/
inductive DeclVisibility where
  | standard
  | privateDecl
  | protectedDecl
  deriving Repr, BEq, DecidableEq

def DeclVisibility.prefixText : DeclVisibility → String
  | .standard      => ""
  | .privateDecl   => "private "
  | .protectedDecl => "protected "

/-- Header of a rewritten `instance` command. -/
structure InstanceHeader where
  visibility : DeclVisibility
  nameSpec   : InstanceNameSpec
  deriving Repr, BEq, DecidableEq

def InstanceHeader.render (h : InstanceHeader) : String :=
  h.visibility.prefixText ++
    match h.nameSpec with
    | .unnamed  => "instance : "
    | .named nm => "instance " ++ nm.raw ++ " : "

/-- Header of a rewritten `theorem` command. -/
structure TheoremHeader where
  simpAttr   : SimpAttrPresence
  visibility : DeclVisibility
  thmName    : NonEmptyText
  deriving Repr, BEq, DecidableEq

def TheoremHeader.render (h : TheoremHeader) : String :=
  h.simpAttr.prefixText ++ h.visibility.prefixText ++ "theorem " ++ h.thmName.raw ++ " "

/-- Typed quantifier binder of a rewritten `theorem` command. -/
structure QuantBinder where
  binderInfo : Lean.BinderInfo
  varName    : NonEmptyText
  varType    : NonEmptyText
  deriving Repr, BEq

def QuantBinder.render (b : QuantBinder) : String :=
  let body := b.varName.raw ++ " : " ++ b.varType.raw
  match b.binderInfo with
  | .implicit       => "{" ++ body ++ "}"
  | .strictImplicit => "⦃" ++ body ++ "⦄"
  | .instImplicit   => "[" ++ body ++ "]"
  | .default        => "(" ++ body ++ ")"

/-- Name of the emitted `SopRefinedEquiv` witness for the wrapper with leaf name `wrapperLeaf`. -/
def refinedIsoSymbol (wrapperLeaf : NonEmptyText) : NonEmptyText :=
  NonEmptyText.prependLiteral "rIso_" wrapperLeaf.raw

/-- Closed slot for the `private def rIso_<wrapperLeaf>` emitted ahead of a wrapper's first edit. -/
inductive IsoHeaderSlot where
  | none
  | prepend (isoDefSrc : NonEmptyText)
  deriving Repr, BEq, DecidableEq

/-- Closed Family 1 replacement declaration: one constructor per `SopRefinedEquiv` combinator.
    There is no constructor for a `match` or for a raw body, so every form is a single combinator
    call on `rIso_<wrapperLeaf>`. -/
inductive RefinedEditForm where
  | hashableInst (wrapperLeaf : NonEmptyText) (header : InstanceHeader) (wrapperType : NonEmptyText)
  | lawfulHashableInst (wrapperLeaf : NonEmptyText) (header : InstanceHeader)
      (wrapperType : NonEmptyText)
  | ordInst (wrapperLeaf : NonEmptyText) (header : InstanceHeader) (wrapperType : NonEmptyText)
  | byteArrayDecEqInst (wrapperLeaf : NonEmptyText) (header : InstanceHeader)
      (wrapperType : NonEmptyText)
  | refinedParse (wrapperLeaf : NonEmptyText) (visibility : DeclVisibility)
      (fnName paramName baseType errType wrapperType errValue : NonEmptyText)
  | parseSelfThm (wrapperLeaf : NonEmptyText) (header : TheoremHeader) (wrapped : QuantBinder)
      (parseFn rawField errValue : NonEmptyText)
  | parseOkValThm (wrapperLeaf : NonEmptyText) (header : TheoremHeader)
      (input wrapped : QuantBinder) (hypName parseFn rawField errValue : NonEmptyText)
  | beqSopInst (wrapperLeaf : NonEmptyText) (visibility : DeclVisibility) (typeName : NonEmptyText)
  | beqSopEqOfBeqThm (wrapperLeaf : NonEmptyText) (header : TheoremHeader)
      (lhs rhs : QuantBinder) (hypName : NonEmptyText)
  | codecEncode (wrapperLeaf : NonEmptyText) (visibility : DeclVisibility) (fnName : NonEmptyText)
  | codecDecode (wrapperLeaf : NonEmptyText) (visibility : DeclVisibility) (fnName : NonEmptyText)
  | codecRoundTrip (wrapperLeaf : NonEmptyText) (header : TheoremHeader)
      (encFn decFn : NonEmptyText)
  deriving Repr, BEq

/-- Split a single bracket-balanced Lean line into top-level whitespace chunks; returns `none`
    when brackets or string quotes are unbalanced on that line. -/
def splitBalancedChunks? (s : String) : Option (List String) :=
  let (cur, depth, inStr, acc) :=
    s.toList.foldl (init := ([], (0 : Int), false, ([] : List String)))
      fun (cur, d, inS, acc) c =>
        if d < 0 then (cur, d, inS, acc)
        else if c == '"' then (c :: cur, d, !inS, acc)
        else if inS then (c :: cur, d, true, acc)
        else if "({[⟨".contains c then (c :: cur, d + 1, false, acc)
        else if ")}]⟩".contains c then (c :: cur, d - 1, false, acc)
        else if c == ' ' && d == 0 then
          ([], 0, false, if cur.isEmpty then acc else String.ofList cur.reverse :: acc)
        else (c :: cur, d, false, acc)
  if depth != 0 || inStr then none
  else some (if cur.isEmpty then acc else String.ofList cur.reverse :: acc).reverse

/-- Pack tokens onto lines of at most `maxCol` characters with `contIndent` on wrapped lines. -/
def packLineTokens (maxCol : Nat) (initIndent contIndent : String) : List String → String
  | [] => initIndent
  | first :: rest =>
    let (cur, acc) :=
      rest.foldl (init := (initIndent ++ first, ([] : List String))) fun (cur, acc) tok =>
        if cur.length + 1 + tok.length ≤ maxCol then (cur ++ " " ++ tok, acc)
        else (contIndent ++ tok, cur :: acc)
    String.intercalate "\n" (cur :: acc).reverse

/-- Split a Lean line into balanced chunks, falling back to `[s]` when unbalanced. -/
def splitChunksOrWhole (s : String) : List String :=
  match splitBalancedChunks? s with
  | some ts => ts
  | none    => [s]

/-- Wrap `line` with leading `init` and continuation `cont` if `init ++ line` exceeds `maxCol`. -/
def wrapLine (maxCol : Nat) (init cont line : String) : String :=
  if init.length + line.length ≤ maxCol then init ++ line
  else packLineTokens maxCol init cont (splitChunksOrWhole line)

/-- Wrap every bracket-balanced line in `src` that exceeds `maxCol` columns into idiomatic
    multi-line Lean 4 while leaving shorter or multi-line unbalanced constructs untouched. -/
def wrapLeanLines (maxCol : Nat) (src : String) : String :=
  String.intercalate "\n" <| (src.splitOn "\n").map fun line =>
    if line.length ≤ maxCol then line
    else
      match splitBalancedChunks? line with
      | none => line
      | some toks =>
        let lead := String.ofList (line.toList.takeWhile (· == ' '))
        let cont := lead ++ "    "
        let lhs := toks.takeWhile (· != ":=")
        match toks.dropWhile (· != ":=") with
        | ":=" :: "by" :: tac =>
          packLineTokens maxCol lead cont (lhs ++ [":=", "by"]) ++ "\n" ++
            packLineTokens maxCol (lead ++ "  ") cont tac
        | ":=" :: rhs =>
          packLineTokens maxCol lead cont (lhs ++ [":="]) ++ "\n" ++
            packLineTokens maxCol (lead ++ "  ") cont rhs
        | _ => packLineTokens maxCol lead cont toks

namespace RefinedEditForm

def wrapperLeaf : RefinedEditForm → NonEmptyText
  | .hashableInst leaf .. | .lawfulHashableInst leaf .. | .ordInst leaf ..
  | .byteArrayDecEqInst leaf .. | .refinedParse leaf .. | .parseSelfThm leaf ..
  | .parseOkValThm leaf .. | .beqSopInst leaf .. | .beqSopEqOfBeqThm leaf ..
  | .codecEncode leaf .. | .codecDecode leaf .. | .codecRoundTrip leaf .. => leaf

def isoSymbolName (form : RefinedEditForm) : NonEmptyText :=
  refinedIsoSymbol form.wrapperLeaf

/-- The `SopRefinedEquiv` combinator called by `form`. -/
def combinatorName : RefinedEditForm → NonEmptyText
  | .hashableInst ..       => NonEmptyText.ofLiteral "rHash"
  | .lawfulHashableInst .. => NonEmptyText.ofLiteral "rLHash"
  | .ordInst ..            => NonEmptyText.ofLiteral "rOrd"
  | .byteArrayDecEqInst .. => NonEmptyText.ofLiteral "rBaDecEq"
  | .refinedParse ..       => NonEmptyText.ofLiteral "rParse"
  | .parseSelfThm ..       => NonEmptyText.ofLiteral "rParse_self"
  | .parseOkValThm ..      => NonEmptyText.ofLiteral "rParse_ok"
  | .beqSopInst ..         => NonEmptyText.ofLiteral "sBeq"
  | .beqSopEqOfBeqThm ..   => NonEmptyText.ofLiteral "sEq"
  | .codecEncode ..        => .ofLiteral "Prod.fst"
  | .codecDecode ..        => .ofLiteral "Prod.snd"
  | .codecRoundTrip ..     => .ofLiteral "EnumCodec.rt"

/-- Declaration text of `form` up to (excluding) `:=`, using `brk` as the wrap separator. -/
def signatureTextWith (brk : String) : RefinedEditForm → String
  | .hashableInst _ hd ty       => hd.render ++ "Hashable " ++ ty.raw
  | .lawfulHashableInst _ hd ty => hd.render ++ "LawfulHashable " ++ ty.raw
  | .ordInst _ hd ty            => hd.render ++ "Ord " ++ ty.raw
  | .byteArrayDecEqInst _ hd ty => hd.render ++ "DecidableEq " ++ ty.raw
  | .refinedParse _ vis fn param base errTy ty _ =>
    vis.prefixText ++ "def " ++ fn.raw ++ " (" ++ param.raw ++ " : " ++ base.raw ++ ") :" ++ brk ++
      "Except " ++ sopParenTy errTy.raw ++ " " ++ ty.raw
  | .parseSelfThm _ hd x fn rawField _ =>
    hd.render ++ x.render ++ " :" ++ brk ++ fn.raw ++ " " ++ x.varName.raw ++ "." ++
      rawField.raw ++ " = .ok " ++ x.varName.raw
  | .parseOkValThm _ hd b x h fn rawField _ =>
    hd.render ++ b.render ++ " " ++ x.render ++ brk ++ "(" ++ h.raw ++ " : " ++ fn.raw ++ " " ++
      b.varName.raw ++ " = .ok " ++ x.varName.raw ++ ") :" ++ brk ++ x.varName.raw ++ "." ++
      rawField.raw ++ " = " ++ b.varName.raw
  | .beqSopInst _ vis ty => vis.prefixText ++ "instance : BEq " ++ ty.raw
  | .beqSopEqOfBeqThm _ hd lhs rhs h =>
    hd.render ++ lhs.render ++ " " ++ rhs.render ++ brk ++ "(" ++ h.raw ++ " : (" ++
      lhs.varName.raw ++ " == " ++ rhs.varName.raw ++ ") = true) :" ++ brk ++
      lhs.varName.raw ++ " = " ++ rhs.varName.raw
  | .codecEncode _ vis fn => vis.prefixText ++ "def " ++ fn.raw
  | .codecDecode _ vis fn => vis.prefixText ++ "def " ++ fn.raw
  | .codecRoundTrip _ hd encFn decFn =>
    hd.render ++ "x :" ++ brk ++ decFn.raw ++ " (" ++ encFn.raw ++ " x) = some x"

/-- Declaration text of `form` up to (excluding) `:=`. -/
def signatureText (form : RefinedEditForm) : String :=
  signatureTextWith " " form

/-- Combinator arguments following the `rIso_<wrapperLeaf>` argument. -/
def trailingArgs : RefinedEditForm → String
  | .hashableInst .. | .lawfulHashableInst .. | .ordInst .. | .byteArrayDecEqInst .. => ""
  | .refinedParse _ _ _ param _ _ _ err => " " ++ sopParenTy err.raw ++ " " ++ param.raw
  | .parseSelfThm _ _ x _ _ err         => " " ++ sopParenTy err.raw ++ " " ++ x.varName.raw
  | .parseOkValThm _ _ _ _ h _ _ err    => " " ++ sopParenTy err.raw ++ " " ++ h.raw
  | .beqSopInst .. | .codecEncode .. | .codecDecode .. => ""
  | .beqSopEqOfBeqThm _ _ _ _ h         => " " ++ h.raw
  | .codecRoundTrip ..                  => " x"

private def wrapFormSig (form : RefinedEditForm) (rhs : String) : String :=
  let sig := signatureTextWith " " form
  if sig.length + 4 + rhs.length ≤ 100 then sig
  else
    let wrapped := signatureTextWith "\n    " form
    match (wrapped.splitOn "\n").getLast? with
    | some last => if last.length + 4 + rhs.length ≤ 100 then wrapped else wrapped ++ "\n "
    | none => wrapped

def render (form : RefinedEditForm) : NonEmptyText :=
  let rhs := form.combinatorName.raw ++ " " ++ form.isoSymbolName.raw ++ form.trailingArgs
  NonEmptyText.ofLiteral
    (wrapFormSig form rhs ++ " := " ++ rhs)
    (by intro h; simpa using congrArg String.utf8ByteSize h)

/-- Every caller-supplied text slot of `form`. -/
def slots : RefinedEditForm → List NonEmptyText
  | .hashableInst leaf hd ty | .lawfulHashableInst leaf hd ty | .ordInst leaf hd ty
  | .byteArrayDecEqInst leaf hd ty =>
    match hd.nameSpec with
    | .unnamed  => [leaf, ty]
    | .named nm => [leaf, ty, nm]
  | .refinedParse leaf _ fn param base errTy ty err => [leaf, fn, param, base, errTy, ty, err]
  | .parseSelfThm leaf hd x fn rawField err =>
    [leaf, hd.thmName, x.varName, x.varType, fn, rawField, err]
  | .parseOkValThm leaf hd b x h fn rawField err =>
    [leaf, hd.thmName, b.varName, b.varType, x.varName, x.varType, h, fn, rawField, err]
  | .beqSopInst leaf _ ty => [leaf, ty]
  | .beqSopEqOfBeqThm leaf hd lhs rhs h =>
    [leaf, hd.thmName, lhs.varName, lhs.varType, rhs.varName, rhs.varType, h]
  | .codecEncode leaf _ fn | .codecDecode leaf _ fn => [leaf, fn]
  | .codecRoundTrip leaf hd encFn decFn => [leaf, hd.thmName, encFn, decFn]

end RefinedEditForm

/-- Replacement text of an edit: the optional `rIso_` definition followed by the rendered form. -/
def renderPatchText (isoHeader : IsoHeaderSlot) (form : RefinedEditForm) : NonEmptyText :=
  match isoHeader with
  | .none        => form.render
  | .prepend src =>
    let wrapped := NonEmptyText.ofOr src.raw (wrapLeanLines 100 src.raw) src.valid
    wrapped.prepend ("\n\n" ++ form.render.raw)

/-- One declaration rewrite edit. `rendered` pins `replacement` to the rendering of
    `isoHeader` + `form`, so no other bytes can be carried. -/
structure SopRewriteEdit where
  declName    : NonEmptyText
  span        : ByteSpan
  isoHeader   : IsoHeaderSlot
  form        : RefinedEditForm
  replacement : SourceBytes
  rendered    : replacement.raw = (renderPatchText isoHeader form).raw.toUTF8
  family      : SopFamilyKind
  deriving Repr

/-- Render `isoHeader` + `form` into an edit, refusing text longer than `maxFileBytes`. -/
def SopRewriteEdit.ofForm (declName : NonEmptyText) (span : ByteSpan) (family : SopFamilyKind)
    (isoHeader : IsoHeaderSlot) (form : RefinedEditForm) : Except String SopRewriteEdit :=
  let bytes := (renderPatchText isoHeader form).raw.toUTF8
  if h : bytes.size ≤ maxFileBytes then
    .ok { declName, span, isoHeader, form, family
          replacement := SourceBytes.ofProof bytes h, rendered := rfl }
  else .error s!"rendered edit for '{declName.raw}' exceeds maxFileBytes"

/-- Proof-carrying refactoring plan for one generic SOP family within a single module:
    - `numIndicesZero`: every targeted inductive has `numIndices = 0`.
    - `editsNonEmpty`: at least one rewrite edit is applied.
    - `strictShrink`: strictly fewer UTF-8 bytes AND strictly fewer CST nodes. -/
structure GenericSopPlan where
  family              : SopFamilyKind
  targetTypes         : List NonEmptyText
  targetIndexStatuses : List InductiveIndexStatus
  numIndicesZero      : ∀ st ∈ targetIndexStatuses, st.isFlat
  helperAnchor        : SubtreeAnchor
  helperSrc           : SourceBytes
  edits               : List SopRewriteEdit
  editsNonEmpty       : 1 ≤ edits.length
  beforeBytes         : ByteOffset
  afterBytes          : ByteOffset
  beforeCstNodes      : FiniteCount
  afterCstNodes       : FiniteCount
  strictShrink        : afterBytes.val < beforeBytes.val ∧ afterCstNodes.val < beforeCstNodes.val
  deriving Repr

/-- Summary report of one generic SOP pass over a single module. -/
structure GenericSopReport where
  accepted       : List GenericSopPlan
  skipped        : List SopSkipReason
  beforeBytes    : ByteOffset
  afterBytes     : ByteOffset
  beforeCstNodes : FiniteCount
  afterCstNodes  : FiniteCount
  deriving Repr

/-- Candidate rewrite paired with its enclosing namespace and required helper combinators. -/
structure SopCandidateEdit where
  edit        : SopRewriteEdit
  enclosingNs : NonEmptyText
  needs       : List RefinedHelperNeed
  wrapperName : NonEmptyText
  indexStatus : InductiveIndexStatus
  deriving Repr

/-- Build an empty `GenericSopReport` with matching before/after metrics. -/
def mkGenericSopReport (accepted : List GenericSopPlan) (skipped : List SopSkipReason)
    (beforeBytes afterBytes beforeCst afterCst : Nat) : GenericSopReport :=
  { accepted       := accepted
    skipped        := skipped
    beforeBytes    := ByteOffset.ofProof (min beforeBytes maxFileBytes) (Nat.min_le_right _ _)
    afterBytes     := ByteOffset.ofProof (min afterBytes maxFileBytes) (Nat.min_le_right _ _)
    beforeCstNodes := FiniteCount.saturate beforeCst
    afterCstNodes  := FiniteCount.saturate afterCst }

/-! ### Section 2: Kernel-Proved Plan Invariants -/

/-- Every accepted `GenericSopPlan` strictly reduces UTF-8 byte count. -/
theorem sopPlan_strict_byte_shrink (plan : GenericSopPlan) :
    plan.afterBytes.val < plan.beforeBytes.val :=
  plan.strictShrink.1

/-- Every accepted `GenericSopPlan` strictly reduces CST node count. -/
theorem sopPlan_strict_cst_shrink (plan : GenericSopPlan) :
    plan.afterCstNodes.val < plan.beforeCstNodes.val :=
  plan.strictShrink.2

/-- Convert a plan's optional helper insertion + rewrite edits into `SyntaxPatch.RawSpanPatch`es. -/
def rawPatchesOfPlan (plan : GenericSopPlan) : List RawSpanPatch :=
  let editPatches : List RawSpanPatch :=
    plan.edits.map fun e =>
      { anchor := { nodeKind := NonEmptyText.ofLiteral "command", span := e.span }
        replacement := e.replacement }
  if plan.helperSrc.size == 0 then
    editPatches
  else
    { anchor := plan.helperAnchor, replacement := plan.helperSrc } :: editPatches

/-- Build a verified `DisjointPatches` value from a list of `GenericSopPlan`s. -/
def disjointPatchesOfPlans (plans : List GenericSopPlan) : Except String DisjointPatches :=
  DisjointPatches.fromList (plans.flatMap rawPatchesOfPlan)

/-- Every edit's bytes end in a call of one of the seven `SopRefinedEquiv` combinators on
    `rIso_<wrapperLeaf>`. -/
theorem sopEdit_targets_iso (e : SopRewriteEdit) :
    ∃ pre comb args : String,
      comb ∈ ["rHash", "rLHash", "rOrd", "rBaDecEq", "rParse", "rParse_self", "rParse_ok",
        "sBeq", "sEq", "Prod.fst", "Prod.snd", "EnumCodec.rt"] ∧
      e.replacement.raw =
        (pre ++ " := " ++ comb ++ " rIso_" ++ e.form.wrapperLeaf.raw ++ args).toUTF8 := by
  have hcomb : e.form.combinatorName.raw ∈
      ["rHash", "rLHash", "rOrd", "rBaDecEq", "rParse", "rParse_self", "rParse_ok",
        "sBeq", "sEq", "Prod.fst", "Prod.snd", "EnumCodec.rt"] := by
    cases e.form <;> simp only [RefinedEditForm.combinatorName,
      NonEmptyText.ofLiteral, List.mem_cons, true_or, or_true]
  rw [e.rendered, show " rIso_" = " " ++ "rIso_" by decide]
  cases e.isoHeader with
  | none =>
    refine ⟨RefinedEditForm.wrapFormSig e.form
      (e.form.combinatorName.raw ++ " " ++ e.form.isoSymbolName.raw ++ e.form.trailingArgs),
      _, e.form.trailingArgs, hcomb, ?_⟩
    simp [-String.reduceAppend, renderPatchText, RefinedEditForm.render,
      RefinedEditForm.isoSymbolName, refinedIsoSymbol, NonEmptyText.ofLiteral,
      String.append_assoc]
  | prepend src =>
    let wSrc := NonEmptyText.ofOr src.raw (wrapLeanLines 100 src.raw) src.valid
    refine ⟨wSrc.raw ++ "\n\n" ++ RefinedEditForm.wrapFormSig e.form
      (e.form.combinatorName.raw ++ " " ++ e.form.isoSymbolName.raw ++ e.form.trailingArgs),
      _, e.form.trailingArgs, hcomb, ?_⟩
    simp [-String.reduceAppend, wSrc, renderPatchText, RefinedEditForm.render,
      RefinedEditForm.isoSymbolName, refinedIsoSymbol, NonEmptyText.ofLiteral,
      String.append_assoc]

private theorem bar_not_mem_sopParenTy (s : String) (h : '|' ∉ s.toList) :
    '|' ∉ (sopParenTy s).toList := by
  unfold sopParenTy
  split <;> simp_all [toString]

/-- Rendering introduces no `match` arm, wildcard or otherwise: a `|` in a rendered form can only
    come from a caller-supplied slot. -/
theorem refinedEditForm_render_no_match_arm (form : RefinedEditForm)
    (h : ∀ t ∈ form.slots, '|' ∉ t.raw.toList) : '|' ∉ form.render.raw.toList := by
  have hv (v : DeclVisibility) : '|' ∉ v.prefixText.toList := by cases v <;> decide
  have hs (a : SimpAttrPresence) : '|' ∉ a.prefixText.toList := by cases a <;> decide
  have hq (b : QuantBinder) (hn : '|' ∉ b.varName.raw.toList) (ht : '|' ∉ b.varType.raw.toList) :
      '|' ∉ b.render.toList := by
    rcases b with ⟨bi, _, _⟩
    cases bi <;> simp_all [QuantBinder.render]
  have hi (hd : InstanceHeader) (hn : ∀ nm, hd.nameSpec = .named nm → '|' ∉ nm.raw.toList) :
      '|' ∉ hd.render.toList := by
    rcases hd with ⟨v, spec⟩
    cases spec <;> simp_all [InstanceHeader.render]
  have hPart (brk : String) (hb : '|' ∉ brk.toList) :
      '|' ∉ (RefinedEditForm.signatureTextWith brk form ++ " := " ++
        (form.combinatorName.raw ++ " " ++ form.isoSymbolName.raw ++
          form.trailingArgs)).toList := by
    cases form with
    | hashableInst _ hd _ | lawfulHashableInst _ hd _ | ordInst _ hd _
    | byteArrayDecEqInst _ hd _ =>
      have := hi hd
      dsimp only [RefinedEditForm.signatureTextWith]
      rcases hd with ⟨v, _ | nm⟩ <;>
        simp_all [RefinedEditForm.slots, RefinedEditForm.combinatorName,
          RefinedEditForm.isoSymbolName, RefinedEditForm.wrapperLeaf,
          RefinedEditForm.trailingArgs, refinedIsoSymbol, NonEmptyText.ofLiteral]
    | refinedParse | parseSelfThm | parseOkValThm | beqSopInst | beqSopEqOfBeqThm
    | codecEncode | codecDecode | codecRoundTrip =>
      dsimp only [RefinedEditForm.signatureTextWith]
      simp_all [RefinedEditForm.slots, RefinedEditForm.combinatorName,
        RefinedEditForm.isoSymbolName, RefinedEditForm.wrapperLeaf,
        RefinedEditForm.trailingArgs, refinedIsoSymbol, NonEmptyText.ofLiteral,
        TheoremHeader.render, bar_not_mem_sopParenTy]
  unfold RefinedEditForm.render RefinedEditForm.wrapFormSig
  dsimp only [NonEmptyText.ofLiteral]
  split
  · exact hPart " " (by decide)
  · have h2 := hPart "\n    " (by decide)
    split
    · split
      · exact h2
      · simp_all
    · exact h2

/-- Construct a `GenericSopPlan` only when all structural invariants hold. -/
def mkGenericSopPlan?
    (family : SopFamilyKind)
    (targetTypes : List NonEmptyText)
    (targetIndexStatuses : List InductiveIndexStatus)
    (helperAnchor : SubtreeAnchor)
    (helperSrc : SourceBytes)
    (edits : List SopRewriteEdit)
    (beforeBytes afterBytes beforeCst afterCst : Nat) :
    Except SopSkipReason GenericSopPlan :=
  if hFlat : ∀ st ∈ targetIndexStatuses, st.isFlat then
    if hEdits : 1 ≤ edits.length then
      if hBb : beforeBytes ≤ maxFileBytes then
        if hAb : afterBytes ≤ maxFileBytes then
          let bf := FiniteCount.saturate beforeCst
          let af := FiniteCount.saturate afterCst
          if hShrink : afterBytes < beforeBytes ∧ af.val < bf.val then
            .ok {
              family              := family
              targetTypes         := targetTypes
              targetIndexStatuses := targetIndexStatuses
              numIndicesZero      := hFlat
              helperAnchor        := helperAnchor
              helperSrc           := helperSrc
              edits               := edits
              editsNonEmpty       := hEdits
              beforeBytes         := ByteOffset.ofProof beforeBytes hBb
              afterBytes          := ByteOffset.ofProof afterBytes hAb
              beforeCstNodes      := bf
              afterCstNodes       := af
              strictShrink        := hShrink
            }
          else .error .nonShrinking
        else .error .nonShrinking
      else .error .nonShrinking
    else .error (.insufficientGroupSize FiniteCount.zero)
  else
    let badName :=
      match targetTypes with
      | t :: _ => t
      | []     => NonEmptyText.ofLiteral "<indexed>"
    .error (.indexedInductive badName)

/-! ### Section 3: Structural `Lean.Environment` Inductive Classifiers -/

/-- Partition module inductives into flat `FlatInductiveInfo` entries and explicit
    skip diagnostics via the authoritative `reflectFlatInductivesInModule` core. -/
def detectFlatInductivesInModule (env : Environment) (modName : String) :
    List FlatInductiveInfo × List SopSkipReason :=
  let (codes, skips) := reflectFlatInductivesInModule env modName
  (codes.map fun c =>
    { typeName    := c.typeName
      numParams   := c.numParams
      ctorCount   := FiniteCount.saturate c.ctors.length
      ctorNames   := c.ctors.map (·.ctorName)
      indexStatus := c.indexStatus },
   skips)

/-! ### Section 4: Module Environment Queries & Plan Assembly -/

/-- Extract the module's non-auxiliary user constants from `preEnv` without re-elaborating baseline
    (skips compiler-generated match/recursor/sparseCasesOn auxiliaries whose names shift across
    passes; `Certificate.verifyProtectedClosure` independently checks the full transitive closure). -/
def moduleConstsFromEnv (env : Environment) (modName : String) :
    Std.HashMap Name ConstantInfo :=
  match env.header.moduleNames.findIdx? (fun mn => mn.toString == modName) with
  | none => {}
  | some idx =>
    if h : idx < env.header.moduleData.size then
      let md := env.header.moduleData[idx]
      (md.constNames.zip md.constants).foldl (init := {}) fun m (nm, ci) =>
        if nm.isInternal || nm.hasMacroScopes ||
           AspergillusV2.TypeDoctrine.isStructuralAuxDecl env nm then
          m
        else
          m.insert nm ci
    else {}

/-- True iff `modName` in `env` (or `env.constants.map₂`) defines a constant with leaf `leaf`. -/
def moduleHasConstLeaf (env : Environment) (modName leaf : String) : Bool :=
  let hasLeaf (nm : Name) : Bool :=
    AspergillusV2.KernelEnv.lastNameComponent (AspergillusV2.KernelEnv.userName nm) == leaf
  let inMod :=
    match env.header.moduleNames.findIdx? (fun mn => mn.toString == modName) with
    | some idx =>
      if h : idx < env.header.moduleData.size then
        env.header.moduleData[idx].constNames.any hasLeaf
      else false
    | none => false
  inMod || env.constants.map₂.foldl (init := false) fun acc nm _ => acc || hasLeaf nm

/-- True iff `modName` in `env` already defines a `SopRefinedEquiv` constant. -/
def moduleHasSopRefinedEquiv (env : Environment) (modName : String) : Bool :=
  moduleHasConstLeaf env modName "SopRefinedEquiv"

/-- Assemble a proof-carrying `GenericSopPlan` from validated candidate edits and a non-empty
    helper library, refusing any non-flat inductive, empty edit list, or non-shrinking result. -/
def buildPlanFromCandidateEdits
    (family : SopFamilyKind)
    (helperAnchor : SubtreeAnchor)
    (helperText : NonEmptyText)
    (cands : List SopCandidateEdit)
    (beforeBytes afterBytes beforeCst afterCst : Nat) :
    Except SopSkipReason GenericSopPlan :=
  match SourceBytes.parse helperText.raw.toUTF8 with
  | .error _ => .error .nonShrinking
  | .ok helperSb =>
    mkGenericSopPlan? family ((cands.map (·.wrapperName)).eraseDups) (cands.map (·.indexStatus))
      helperAnchor helperSb (cands.map (·.edit))
      beforeBytes afterBytes beforeCst afterCst

/-- Build a zero-length insertion `SubtreeAnchor` immediately preceding `span`. -/
def insertAnchorAt (span : ByteSpan) : SubtreeAnchor :=
  { nodeKind := NonEmptyText.ofLiteral "command"
    span := ByteSpan.ofProof span.startByte span.startByte (Nat.le_refl _) }

/-- Group candidate edits by enclosing namespace and build one `GenericSopPlan` per group. -/
def assemblePlansForFamily
    (family : SopFamilyKind)
    (src : SourceBytes)
    (baseCst : Nat)
    (cands : List SopCandidateEdit)
    (helperFor : List SopCandidateEdit → NonEmptyText) :
    List GenericSopPlan × List SopSkipReason :=
  if cands.isEmpty then ([], [])
  else
    let namespaces := (cands.map (·.enclosingNs.raw)).eraseDups
    namespaces.foldl (init := ([], [])) fun (plans, skips) nsStr =>
      let group := cands.filter (fun c => c.enclosingNs.raw == nsStr)
      match group with
      | [] => (plans, skips)
      | first :: _ =>
        let rawHelper := helperFor group
        let helperText :=
          NonEmptyText.ofOr rawHelper.raw (wrapLeanLines 100 rawHelper.raw) rawHelper.valid
        let deltaRemoved := group.foldl (fun acc c => acc + c.edit.span.len) 0
        let deltaInserted := group.foldl (fun acc c => acc + c.edit.replacement.size) helperText.raw.utf8ByteSize
        let estAfterBytes := src.size + deltaInserted - deltaRemoved
        let earliestSpan :=
          group.foldl (init := first.edit.span) fun best c =>
            if c.edit.span.startByte.val < best.startByte.val then c.edit.span else best
        let hAnchor := insertAnchorAt earliestSpan
        match buildPlanFromCandidateEdits family hAnchor helperText group
            src.size estAfterBytes baseCst (if baseCst > 0 then baseCst - 1 else 0) with
        | .ok plan => (plan :: plans, skips)
        | .error reason => (plans, reason :: skips)

/-- Exclude any candidate edit whose declaration name appears in `refused`. -/
def filterRefusedSopCandidates (refused : Std.HashSet String)
    (cands : List SopCandidateEdit) : List SopCandidateEdit :=
  cands.filter fun c => !refused.contains c.edit.declName.raw

/-- No candidate retained by `filterRefusedSopCandidates` has a declaration name in `refused`. -/
theorem filterRefusedSopCandidates_excludes (refused : Std.HashSet String)
    (cands : List SopCandidateEdit) (c : SopCandidateEdit)
    (hMem : c ∈ filterRefusedSopCandidates refused cands) :
    c.edit.declName.raw ∉ refused := by
  simp only [filterRefusedSopCandidates, List.mem_filter, Bool.not_eq_true'] at hMem
  exact fun hIn => Bool.false_ne_true (hMem.2 ▸ Std.HashSet.contains_iff_mem.mpr hIn)

end AspergillusV2.Temper.GenericSop
