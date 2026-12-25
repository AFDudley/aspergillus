import AspergillusV2.Types.Values
import AspergillusV2.Types.Values.Count
import AspergillusV2.SyntaxPatch
import AspergillusV2.KernelEnv
import AspergillusV2.Fca
import AspergillusV2.ShellSupport
import AspergillusV2.Temper.Naming

/-!
  Pure FCA structure bundling planner (`AspergillusV2.Temper.Bundle`).

  Given `Fca` concept covers paired with deterministic `Temper.Naming` resolutions:
  - Emits a bundled `structure` declaration together with `@[simp]` field projection lemmas
    and an `@[ext]` extensionality lemma (or reuses an existing Di-Cosmo-isomorphic structure).
  - Plans topological rewrites of concept-member signatures and internal call sites as verified
    `SyntaxPatch.RawSpanPatch` batches.
  - Records rewritten member declarations so `Temper.ShrinkProof` immediately runs afterward
    to collapse temporary destructuring preambles wherever `@[simp]` projections close the proof.

  Invariants:
  - Zero `IO`, zero `Lean.Json`, zero `partial`, zero `unsafe`, zero `sorry`, zero fuel.
  - Zero raw primitives in any domain `structure` or `inductive` field.
  - Standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace AspergillusV2.Temper.Bundle

open AspergillusV2.Types.Values
open AspergillusV2.SyntaxPatch
open AspergillusV2.Temper.Naming

/-! ### Section 1: Closed Domain Types (Zero Raw Primitives) -/

/-- One field belonging to a bundled `Fca` concept structure. -/
structure BundledFieldSpec where
  fieldName        : NonEmptyText
  fieldTypeSrc     : NonEmptyText
  canonicalTypeKey : NonEmptyText
  deriving Repr, BEq, DecidableEq

/-- One parameter binder `(x : T)` on a `Prop`-level premise bundle structure. -/
structure BundledParamSpec where
  paramName : NonEmptyText
  paramType : NonEmptyText
  deriving Repr, BEq, DecidableEq

/-- Whether a concept bundle emits a `Type`-level `structure` (for `extends` rewriting) or a
    `Prop`-level `structure` (for theorem hypothesis bundling). -/
inductive BundleKind where
  | typeStruct
  | propPremise (params : List BundledParamSpec) (bundleBinderName : NonEmptyText)
  deriving Repr, BEq, DecidableEq

/-- One slot inside a rewritten theorem's binder telescope (zero raw primitives). -/
inductive BinderSlot where
  | kept (src : NonEmptyText)
  | bundledHere
  deriving Repr, BEq, DecidableEq

/-- One `have <localName> := <bundleBinder>.<fieldName>` projection binding prepended to a
    rewritten theorem's `by ...` proof body (zero raw primitives). -/
structure PremiseUnpackBinding where
  localName : NonEmptyText
  fieldName : NonEmptyText
  deriving Repr, BEq, DecidableEq

/-- How a concept member declaration's replacement source is rendered once `Temper.Naming`
    resolves the bundled structure name (zero magic placeholder tokens). -/
inductive MemberRewrite where
  | verbatim (src : NonEmptyText)
  | extendsStruct
      (headerPrefix : NonEmptyText)
      (extraFields  : List NonEmptyText)
      (derivingTail : List NonEmptyText)
  | bundlePremises
      (headerPrefix     : NonEmptyText)
      (binderSlots      : List BinderSlot)
      (bundleBinderName : NonEmptyText)
      (paramArgs        : List NonEmptyText)
      (retAndBy         : NonEmptyText)
      (unpackBindings   : List PremiseUnpackBinding)
      (indentSpaces     : FiniteCount)
      (bodyTail         : NonEmptyText)
  deriving Repr, BEq, DecidableEq

/-- One concept member declaration (theorem, definition, or structure) whose signature/call sites
    or declaration header are rewritten to use the bundled structure. -/
structure ConceptMemberSpec where
  declName  : Lean.Name
  sourceSpan : ByteSpan
  nodeKind  : NonEmptyText
  rewrite   : MemberRewrite
  topoDepth : FiniteCount
  deriving Repr, BEq, DecidableEq

/-- Complete specification of one concept bundle to emit and wire. -/
structure ConceptBundleSpec where
  conceptIndex    : FiniteCount
  nameSpec        : ConceptNameSpec
  insertAnchor    : SubtreeAnchor
  fields          : List BundledFieldSpec
  members         : List ConceptMemberSpec
  derivingClasses : List NonEmptyText := []
  bundleKind      : BundleKind := .typeStruct
  deriving Repr, BEq, DecidableEq

/-- Whether bundling emits a brand-new `structure` + lemmas or reuses an existing structure. -/
inductive BundleAction where
  | defineNew     (structDeclSrc : NonEmptyText) (simpLemmasSrc : List NonEmptyText)
  | reuseExisting (structName : Lean.Name)
  deriving Repr, BEq, DecidableEq

/-- One topologically ordered member rewrite patch. -/
structure BundledMemberRecord where
  declName  : Lean.Name
  topoDepth : FiniteCount
  patch     : RawSpanPatch
  deriving Repr, BEq

/-- Planned bundle emission for one resolved `Fca` concept. -/
structure BundlePlan where
  conceptIndex      : FiniteCount
  structName        : Lean.Name
  origin            : NameOrigin
  action            : BundleAction
  intentCardinality : FiniteCount
  insertPatch       : List RawSpanPatch
  memberPatches     : List BundledMemberRecord
  rewrittenDecls    : List Lean.Name
  deriving Repr, BEq

/-- Closed outcome of planning one concept bundle. -/
inductive BundleResult where
  | planned (plan : BundlePlan)
  | skipped (conceptIndex : FiniteCount) (attemptedName : Lean.Name) (detail : NonEmptyText)
  deriving Repr, BEq

/-- Summary report returned by `AspergillusV2Shell.TemperBundleShrinkOps.runBundlePass`
    (zero raw primitives). -/
structure BundlePassReport where
  results        : List BundleResult
  appliedPatches : List RawSpanPatch
  rewrittenDecls : List Lean.Name
  beforeBytes    : ByteOffset
  afterBytes     : ByteOffset
  afterCstNodes  : FiniteCount
  afterDagNodes  : FiniteCount
  afterSource    : SourceBytes
  deriving Repr, BEq

/-! ### Section 2: Declaration & `@[simp]` Projection Lemma Rendering -/

private def shortStructName (nm : Lean.Name) : String :=
  match nm with
  | .str _ s => s
  | other => other.toString

/-- Render the bundled `structure` declaration for `structName`, `fields`, optional
    `derivingClasses`, and `bundleKind` (`Type`-level struct or `Prop`-level premise bundle). -/
def renderStructureDecl (structName : Lean.Name) (fields : List BundledFieldSpec)
    (derivingClasses : List NonEmptyText := [])
    (bundleKind : BundleKind := .typeStruct) : NonEmptyText :=
  let sn := shortStructName structName
  let fieldLines := fields.map fun f => s!"  {f.fieldName.raw} : {f.fieldTypeSrc.raw}"
  match bundleKind with
  | .typeStruct =>
    let derivingLine :=
      if derivingClasses.isEmpty then []
      else [s!"  deriving {String.intercalate ", " (derivingClasses.map (·.raw))}"]
    let body := String.intercalate "\n" (fieldLines ++ derivingLine)
    NonEmptyText.ofOr "structure Bundle where" s!"structure {sn} where\n{body}\n"
  | .propPremise params _ =>
    let paramPart :=
      if params.isEmpty then ""
      else " " ++ String.intercalate " " (params.map fun p => s!"({p.paramName.raw} : {p.paramType.raw})")
    let body := String.intercalate "\n" fieldLines
    NonEmptyText.ofOr "structure Bundle : Prop where" s!"structure {sn}{paramPart} : Prop where\n{body}\n"

/-- Materialize a member's replacement source once `Temper.Naming` resolves `structName`. -/
private def renderMemberRewrite (structName : Lean.Name) (origin : NameOrigin) :
    MemberRewrite → NonEmptyText
  | .verbatim src => src
  | .extendsStruct headerPrefix extraFields derivingTail =>
    let targetName :=
      match origin with
      | .reusedExisting => structName.toString
      | .fromGlossary | .synthesizedPascal => shortStructName structName
    let header := s!"{headerPrefix.raw} extends {targetName} where"
    let bodyLines := extraFields.map (·.raw) ++ derivingTail.map (·.raw)
    let txt :=
      if bodyLines.isEmpty then header
      else s!"{header}\n{String.intercalate "\n" bodyLines}"
    NonEmptyText.ofOr "structure Bundle extends" txt
  | .bundlePremises headerPrefix binderSlots bundleBinderName paramArgs
      retAndBy unpackBindings indentSpaces bodyTail =>
    let targetName :=
      match origin with
      | .reusedExisting => structName.toString
      | .fromGlossary | .synthesizedPascal => shortStructName structName
    let appliedTy :=
      if paramArgs.isEmpty then targetName
      else s!"{targetName} {String.intercalate " " (paramArgs.map (·.raw))}"
    let bundledBinder := s!"({bundleBinderName.raw} : {appliedTy})"
    let bindersStr := String.intercalate " " <| binderSlots.map fun
      | .kept s => s.raw
      | .bundledHere => bundledBinder
    let pad := String.ofList (List.replicate indentSpaces.val ' ')
    let haveLines := unpackBindings.map fun u =>
      s!"{pad}have {u.localName.raw} := {bundleBinderName.raw}.{u.fieldName.raw}\n"
    let rendered :=
      s!"{headerPrefix.raw} {bindersStr} {retAndBy.raw}\n" ++
      String.intercalate "" haveLines ++
      s!"{pad}{bodyTail.raw}\n"
    NonEmptyText.ofOr "theorem" rendered

/-- Render `@[simp]` constructor-projection lemmas (and an `@[ext]` extensionality lemma for
    `Type`-level structures) for the bundled `structure`. -/
def renderSimpLemmas (structName : Lean.Name) (fields : List BundledFieldSpec)
    (bundleKind : BundleKind := .typeStruct) : List NonEmptyText :=
  let sn := shortStructName structName
  let binders := String.intercalate " " (fields.map fun f => s!"({f.fieldName.raw} : {f.fieldTypeSrc.raw})")
  let args := String.intercalate " " (fields.map fun f => f.fieldName.raw)
  match bundleKind with
  | .typeStruct =>
    let projLemmas := fields.map fun f =>
      NonEmptyText.ofOr "@[simp]"
        s!"@[simp] theorem {sn}.{f.fieldName.raw}_mk {binders} : ({sn}.mk {args}).{f.fieldName.raw} = {f.fieldName.raw} := rfl\n"
    let extHyps := String.intercalate " " <| fields.zipIdx.map fun (f, i) =>
      s!"(h{i} : a.{f.fieldName.raw} = b.{f.fieldName.raw})"
    let extLemma :=
      if fields.isEmpty then []
      else
        [NonEmptyText.ofOr "@[ext]"
          s!"@[ext] theorem {sn}.ext \{a b : {sn}} {extHyps} : a = b := by cases a; cases b; simp_all\n"]
    projLemmas ++ extLemma
  | .propPremise params _ =>
    let implicitParams := String.intercalate " " (params.map fun p => s!"\{{p.paramName.raw} : {p.paramType.raw}}")
    let namedParams := String.intercalate " " (params.map fun p => s!"({p.paramName.raw} := {p.paramName.raw})")
    let pfx := if params.isEmpty then "" else implicitParams ++ " "
    let ctorApp := if params.isEmpty then s!"{sn}.mk {args}" else s!"{sn}.mk {namedParams} {args}"
    fields.map fun f =>
      NonEmptyText.ofOr "@[simp]"
        s!"@[simp] theorem {sn}.{f.fieldName.raw}_mk {pfx}{binders} : ({ctorApp}).{f.fieldName.raw} = {f.fieldName.raw} := rfl\n"

private def renderFullBundleBlock (action : BundleAction) : SourceBytes :=
  match action with
  | .reuseExisting _ => SourceBytes.empty
  | .defineNew declSrc lemmaSrcs =>
    let txt := declSrc.raw ++ "\n" ++ String.intercalate "\n" (lemmaSrcs.map (·.raw)) ++ "\n"
    match SourceBytes.parse txt.toUTF8 with
    | .ok sb => sb
    | .error _ => SourceBytes.empty

/-! ### Section 3: Topological Member Ordering & Planning -/

/-- Total deterministic ordering on concept members: `topoDepth` ascending, then source offset
    ascending, then declaration name lexicographically. -/
def memberLe (a b : ConceptMemberSpec) : Bool :=
  a.topoDepth.val < b.topoDepth.val ||
    (a.topoDepth.val == b.topoDepth.val &&
      (a.sourceSpan.startByte.val < b.sourceSpan.startByte.val ||
        (a.sourceSpan.startByte.val == b.sourceSpan.startByte.val &&
          a.declName.toString ≤ b.declName.toString)))

/-- Topologically sort concept members (leaves before callers). -/
def sortMembersTopological (members : List ConceptMemberSpec) : List ConceptMemberSpec :=
  members.mergeSort memberLe

private theorem memberLe_trans :
    ∀ a b c : ConceptMemberSpec, memberLe a b = true → memberLe b c = true → memberLe a c = true := by
  intro a b c hab hbc
  unfold memberLe at hab hbc ⊢
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hab hbc ⊢
  rcases hab with h1 | ⟨he1, h2 | ⟨he2, h3⟩⟩ <;>
    rcases hbc with g1 | ⟨ge1, g2 | ⟨ge2, g3⟩⟩
  · exact Or.inl (by omega)
  · exact Or.inl (by omega)
  · exact Or.inl (by omega)
  · exact Or.inl (by omega)
  · exact Or.inr ⟨by omega, Or.inl (by omega)⟩
  · exact Or.inr ⟨by omega, Or.inl (by omega)⟩
  · exact Or.inl (by omega)
  · exact Or.inr ⟨by omega, Or.inl (by omega)⟩
  · exact Or.inr ⟨by omega, Or.inr ⟨by omega, String.le_trans h3 g3⟩⟩

private theorem memberLe_total :
    ∀ a b : ConceptMemberSpec, (memberLe a b || memberLe b a) = true := by
  intro a b
  unfold memberLe
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  by_cases h1 : a.topoDepth.val < b.topoDepth.val
  · exact Or.inl (Or.inl h1)
  · by_cases h2 : b.topoDepth.val < a.topoDepth.val
    · exact Or.inr (Or.inl h2)
    · have he1 : a.topoDepth.val = b.topoDepth.val := by omega
      by_cases h3 : a.sourceSpan.startByte.val < b.sourceSpan.startByte.val
      · exact Or.inl (Or.inr ⟨he1, Or.inl h3⟩)
      · by_cases h4 : b.sourceSpan.startByte.val < a.sourceSpan.startByte.val
        · exact Or.inr (Or.inr ⟨he1.symm, Or.inl h4⟩)
        · have he2 : a.sourceSpan.startByte.val = b.sourceSpan.startByte.val := by omega
          by_cases h5 : a.declName.toString ≤ b.declName.toString
          · exact Or.inl (Or.inr ⟨he1, Or.inr ⟨he2, h5⟩⟩)
          · have h6 : b.declName.toString ≤ a.declName.toString :=
              Std.Total.total (r := fun x y : String => x ≤ y) a.declName.toString b.declName.toString
                |>.resolve_left h5
            exact Or.inr (Or.inr ⟨he1.symm, Or.inr ⟨he2.symm, h6⟩⟩)

/-- Topologically sorted members are pairwise ordered by `topoDepth` ascending. -/
theorem sortMembersTopological_depth_sorted (members : List ConceptMemberSpec) :
    (sortMembersTopological members).Pairwise (fun a b => a.topoDepth.val ≤ b.topoDepth.val) := by
  have hp : (sortMembersTopological members).Pairwise (fun a b => memberLe a b = true) :=
    List.pairwise_mergeSort memberLe_trans memberLe_total members
  refine List.Pairwise.imp ?_ hp
  intro a b h
  unfold memberLe at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  rcases h with hlt | ⟨heq, _⟩ <;> omega

private def mkMemberPatch (structName : Lean.Name) (origin : NameOrigin)
    (m : ConceptMemberSpec) : BundledMemberRecord :=
  let rendered := renderMemberRewrite structName origin m.rewrite
  let bytes :=
    match SourceBytes.parse rendered.raw.toUTF8 with
    | .ok sb => sb
    | .error _ => SourceBytes.empty
  { declName  := m.declName
    topoDepth := m.topoDepth
    patch     := { anchor := { nodeKind := m.nodeKind, span := m.sourceSpan }, replacement := bytes } }

/-- Plan emission and topological rewrites for one `Fca` concept given its deterministic
    `Temper.Naming` resolution. -/
def planConceptBundle (resolution : ResolvedConceptName) (spec : ConceptBundleSpec) :
    BundleResult :=
  match resolution.outcome with
  | .skippedCollision attempted detail =>
    .skipped spec.conceptIndex attempted detail
  | .resolved nm origin _ =>
    let action : BundleAction :=
      match origin with
      | .reusedExisting => .reuseExisting nm
      | .fromGlossary | .synthesizedPascal =>
        .defineNew (renderStructureDecl nm spec.fields spec.derivingClasses spec.bundleKind)
          (renderSimpLemmas nm spec.fields spec.bundleKind)
    let insertPatch : List RawSpanPatch :=
      match action with
      | .reuseExisting _ => []
      | .defineNew _ _ =>
        [{ anchor := spec.insertAnchor, replacement := renderFullBundleBlock action }]
    let sortedMembers := sortMembersTopological spec.members
    let memberPatches := sortedMembers.map (mkMemberPatch nm origin)
    .planned {
      conceptIndex      := spec.conceptIndex
      structName        := nm
      origin            := origin
      action            := action
      intentCardinality := FiniteCount.saturate spec.fields.length
      insertPatch       := insertPatch
      memberPatches     := memberPatches
      rewrittenDecls    := sortedMembers.map (·.declName)
    }

/-- Extract every `RawSpanPatch` emitted by a `BundleResult`. -/
def BundleResult.allPatches : BundleResult → List RawSpanPatch
  | .skipped _ _ _ => []
  | .planned plan => plan.insertPatch ++ plan.memberPatches.map (·.patch)

@[simp] theorem BundleResult.allPatches_skipped (idx : FiniteCount) (nm : Lean.Name)
    (detail : NonEmptyText) :
    (BundleResult.skipped idx nm detail).allPatches = [] := rfl

@[simp] theorem BundleResult.allPatches_planned (plan : BundlePlan) :
    (BundleResult.planned plan).allPatches =
      plan.insertPatch ++ plan.memberPatches.map (·.patch) := rfl

/-- Skipped name collisions emit zero patches (never corrupt the file or invent `_1` names). -/
theorem planConceptBundle_skipped_zero_patches (resolution : ResolvedConceptName)
    (spec : ConceptBundleSpec) (attempted : Lean.Name) (detail : NonEmptyText)
    (hSkip : resolution.outcome = .skippedCollision attempted detail) :
    (planConceptBundle resolution spec).allPatches = [] := by
  unfold planConceptBundle
  rw [hSkip]
  rfl

/-- Every planned bundle preserves the exact concept intent cardinality (`fields.length`). -/
theorem planConceptBundle_intent_cardinality (resolution : ResolvedConceptName)
    (spec : ConceptBundleSpec) (plan : BundlePlan)
    (hPlan : planConceptBundle resolution spec = .planned plan)
    (hBound : spec.fields.length < UInt64.size) :
    plan.intentCardinality.val = spec.fields.length := by
  unfold planConceptBundle at hPlan
  cases hOut : resolution.outcome with
  | skippedCollision _ _ =>
    rw [hOut] at hPlan
    cases hPlan
  | resolved nm origin detail =>
    rw [hOut] at hPlan
    cases hPlan
    simp only [FiniteCount.saturate_val_eq_min]
    omega

/-- Rewriting a concept bundle preserves exact topological depth order in `memberPatches`. -/
theorem planConceptBundle_memberPatches_topo_sorted (resolution : ResolvedConceptName)
    (spec : ConceptBundleSpec) (plan : BundlePlan)
    (hPlan : planConceptBundle resolution spec = .planned plan) :
    plan.memberPatches.Pairwise (fun a b => a.topoDepth.val ≤ b.topoDepth.val) := by
  unfold planConceptBundle at hPlan
  cases hOut : resolution.outcome with
  | skippedCollision _ _ =>
    rw [hOut] at hPlan
    cases hPlan
  | resolved nm origin detail =>
    rw [hOut] at hPlan
    cases hPlan
    have hsorted := sortMembersTopological_depth_sorted spec.members
    exact List.pairwise_map.mpr (List.Pairwise.imp (fun {a b} h => h) hsorted)

/-- Build a monotonic `SyntaxPatch.ChangeSet` from a list of `BundleResult`s when `before`/`after`
    metrics satisfy `ChangeSetMonotonicity`. -/
def bundleResultsToChangeSet (filePath : NonEmptyText) (results : List BundleResult)
    (before after : ChangeSetMetrics) : Except String ChangeSet := do
  let patches := results.flatMap BundleResult.allPatches
  let disjoint ← DisjointPatches.fromList patches
  ChangeSet.parse [{ filePath := filePath, patches := disjoint }] before after

/-! ### Section 4: Automatic `Fca → ConceptBundleSpec` Synthesis -/

/-- Whether a parsed structure field carries a default (`:= ...`) or auto-param tactic. -/
private inductive FieldDefaultKind where
  | none
  | present
  deriving Repr, BEq, DecidableEq

/-- One simple non-dependent field extracted from a flat `structure Name where` declaration. -/
private structure ParsedStructField where
  fieldName        : NonEmptyText
  fieldTypeSrc     : NonEmptyText
  rawLine          : NonEmptyText
  canonicalTypeKey : NonEmptyText
  defaultKind      : FieldDefaultKind
  deriving Repr, BEq, DecidableEq

/-- Parsed flat non-dependent `structure` metadata paired with its exact source span. -/
private structure ParsedStructInfo where
  declName        : Lean.Name
  nsPrefix        : Lean.Name
  anchor          : SubtreeAnchor
  headerPrefix    : NonEmptyText
  fields          : List ParsedStructField
  derivingClasses : List NonEmptyText
  derivingTail    : List NonEmptyText
  deriving Repr, BEq

private def appendName (pfx suf : Lean.Name) : Lean.Name :=
  match suf with
  | .anonymous => pfx
  | .str p s   => (appendName pfx p).str s
  | .num p n   => (appendName pfx p).num n

private def foldNsStack (stack : List Lean.Name) : Lean.Name :=
  stack.reverse.foldl appendName .anonymous

private def sliceByteRange? (src : SourceBytes) (startByte endByte : Nat) : Option String :=
  if startByte ≤ endByte && endByte ≤ src.raw.size then
    match String.fromUTF8? (src.raw.extract startByte endByte) with
    | some s =>
      let trimmed := s.trimAscii.toString
      if trimmed.isEmpty then none else some trimmed
    | none => none
  else none

private def sliceSyntax? (src : SourceBytes) (stx : Lean.Syntax) : Option String :=
  match stx.getPos?, stx.getTailPos? with
  | some p, some q => sliceByteRange? src p.byteIdx q.byteIdx
  | _, _ => none

private def unwrapOptAutoParam : Lean.Expr → Lean.Expr
  | .mdata _ inner => unwrapOptAutoParam inner
  | e@(.app (.app (.const nm _) ty) _) =>
    if nm == ``optParam || nm == ``autoParam then unwrapOptAutoParam ty else e
  | .app (.mdata _ f) a => unwrapOptAutoParam (.app f a)
  | e => e
termination_by e => KernelEnv.exprSize e
decreasing_by
  all_goals simp only [KernelEnv.exprSize]; omega

/-- Extract `(fieldName, canonicalTypeKey)` for every field of a non-parametrized, non-dependent
    structure constructor. Returns `none` if any field domain references an earlier field
    (`hasLooseBVars`), ensuring lifted and remaining fields are always mutually independent. -/
private def extractNonDepCtorFields (numParams numFields depth : Nat)
    (cur : Lean.Expr) (acc : List (Lean.Name × String)) :
    Option (List (Lean.Name × String)) :=
  if depth ≥ numParams + numFields then some acc.reverse
  else
    match cur with
    | .mdata _ inner =>
      extractNonDepCtorFields numParams numFields depth inner acc
    | .forallE binderName dom body _ =>
      if depth < numParams || dom.hasLooseBVars then none
      else
        let tyKey := canonicalExprKey (unwrapOptAutoParam dom)
        extractNonDepCtorFields numParams numFields (depth + 1) body ((binderName, tyKey) :: acc)
    | _ => none
termination_by KernelEnv.exprSize cur
decreasing_by
  all_goals simp only [KernelEnv.exprSize]; omega

private def isEmptySyntaxNode (stx : Lean.Syntax) : Bool :=
  match stx with
  | .missing => true
  | .node _ `null args => args.isEmpty
  | _ => stx.getNumArgs == 0

private def parseDerivingInfo (src : SourceBytes) (optDeriving : Lean.Syntax) :
    List NonEmptyText × List NonEmptyText :=
  if isEmptySyntaxNode optDeriving then ([], [])
  else
    let tail :=
      match sliceSyntax? src optDeriving with
      | some s => [NonEmptyText.ofOr "  deriving" s!"  {s}"]
      | none => []
    let classes :=
      match optDeriving.getArgs[0]? with
      | some (Lean.Syntax.node _ _ outerArgs) =>
        match outerArgs[1]? with
        | some sepNode =>
          sepNode.getArgs.toList.filterMap fun item =>
            if item.getKind == ``Lean.Parser.Command.derivingClass then
              match sliceSyntax? src item with
              | some s =>
                match NonEmptyText.parse s with
                | .ok ne => some ne
                | .error _ => none
              | none => none
            else none
        | none => []
      | _ => []
    (classes, tail)

private def parseSimpleFieldSyntax (src : SourceBytes)
    (fieldStx : Lean.Syntax) (ctorField : Lean.Name × String) :
    Option ParsedStructField :=
  if fieldStx.getKind != ``Lean.Parser.Command.structSimpleBinder then none
  else
    let args := fieldStx.getArgs
    match args[0]?, args[1]?, args[2]?, args[3]? with
    | some mods, some identStx, some optDeclSig, some optDefault =>
      if !(mods.getArgs.all isEmptySyntaxNode) then none
      else if !identStx.isIdent then none
      else
        let fn := identStx.getId
        if fn.isAnonymous || fn.hasMacroScopes || fn != ctorField.1 then none
        else
          let sigArgs := optDeclSig.getArgs
          match sigArgs[0]?, sigArgs[1]? with
          | some binders, some typeWrap =>
            if !isEmptySyntaxNode binders then none
            else
              match typeWrap.getArgs[0]? with
              | some typeSpec =>
                if typeSpec.getKind != ``Lean.Parser.Term.typeSpec then none
                else
                  match typeSpec.getArgs[1]? with
                  | some typeStx =>
                    match sliceSyntax? src typeStx, sliceSyntax? src fieldStx with
                    | some tySrc, some fullSlice =>
                      match NonEmptyText.parse fn.toString,
                            NonEmptyText.parse tySrc,
                            NonEmptyText.parse s!"  {fullSlice}",
                            NonEmptyText.parse ctorField.2 with
                      | .ok fnNe, .ok tyNe, .ok lineNe, .ok keyNe =>
                        let dk :=
                          if isEmptySyntaxNode optDefault then FieldDefaultKind.none
                          else FieldDefaultKind.present
                        some {
                          fieldName        := fnNe
                          fieldTypeSrc     := tyNe
                          rawLine          := lineNe
                          canonicalTypeKey := keyNe
                          defaultKind      := dk
                        }
                      | _, _, _, _ => none
                    | _, _ => none
                  | none => none
              | none => none
          | _, _ => none
    | _, _, _, _ => none

private def parseSimpleFieldsZip (src : SourceBytes) :
    List Lean.Syntax → List (Lean.Name × String) → Option (List ParsedStructField)
  | [], [] => some []
  | stx :: sRest, cf :: cRest =>
    match parseSimpleFieldSyntax src stx cf, parseSimpleFieldsZip src sRest cRest with
    | some f, some rest => some (f :: rest)
    | _, _ => none
  | _, _ => none

private def parseSimpleStructure? (constMap : Std.HashMap Lean.Name Lean.ConstantInfo)
    (src : SourceBytes) (nsPrefix : Lean.Name) (cmd : ShellSupport.ParsedCommand) :
    Option ParsedStructInfo :=
  if cmd.stx.getKind != ``Lean.Parser.Command.declaration then none
  else
    match cmd.stx.getArgs[1]? with
    | some structStx =>
      if structStx.getKind != ``Lean.Parser.Command.structure then none
      else
        let sArgs := structStx.getArgs
        match sArgs[1]?, sArgs[2]?, sArgs[3]?, sArgs[4]?, sArgs[5]? with
        | some declId, some optDeclSig, some extNode, some whereNode, some optDeriving =>
          if !isEmptySyntaxNode extNode then none
          else
            match declId.getArgs[0]?, declId.getArgs[1]?, optDeclSig.getArgs[0]? with
            | some idStx, some univs, some binders =>
              if !idStx.isIdent || !isEmptySyntaxNode univs || !isEmptySyntaxNode binders then none
              else
                let shortNm := idStx.getId
                if shortNm.isAnonymous || shortNm.hasMacroScopes then none
                else
                  let fullNm := appendName nsPrefix shortNm
                  match constMap[fullNm]? with
                  | some (.inductInfo iv) =>
                    if iv.numParams != 0 || iv.numIndices != 0 || !iv.levelParams.isEmpty ||
                       iv.ctors.length != 1 then none
                    else if KernelEnv.isPropOrTypeFormer constMap iv.type &&
                            KernelEnv.returnTypeOf iv.type == .sort .zero then none
                    else
                      match iv.ctors with
                      | [ctorName] =>
                        match constMap[ctorName]? with
                        | some (.ctorInfo cv) =>
                          match extractNonDepCtorFields cv.numParams cv.numFields 0 cv.type [] with
                          | none => none
                          | some ctorFields =>
                            match whereNode.getArgs[0]?, whereNode.getArgs[1]?, whereNode.getArgs[2]? with
                            | some whereTok, some optCtor, some structFields =>
                              if !isEmptySyntaxNode optCtor ||
                                 structFields.getKind != ``Lean.Parser.Command.structFields then none
                              else
                                match whereTok.getPos?, structFields.getArgs[0]? with
                                | some wp, some fieldsNull =>
                                  match parseSimpleFieldsZip src fieldsNull.getArgs.toList ctorFields with
                                  | none => none
                                  | some parsedFields =>
                                    if parsedFields.length < 2 then none
                                    else
                                      match sliceByteRange? src cmd.anchor.span.startByte.val wp.byteIdx with
                                      | none => none
                                      | some hdrStr =>
                                        match NonEmptyText.parse hdrStr with
                                        | .error _ => none
                                        | .ok hdrNe =>
                                          let (dClasses, dTail) := parseDerivingInfo src optDeriving
                                          some {
                                            declName        := fullNm
                                            nsPrefix        := nsPrefix
                                            anchor          := cmd.anchor
                                            headerPrefix    := hdrNe
                                            fields          := parsedFields
                                            derivingClasses := dClasses
                                            derivingTail    := dTail
                                          }
                                | _, _ => none
                            | _, _, _ => none
                        | _ => none
                      | _ => none
                  | _ => none
            | _, _, _ => none
        | _, _, _, _, _ => none
    | none => none

private def collectSimpleStructures (env : Lean.Environment)
    (cmds : List ShellSupport.ParsedCommand) (src : SourceBytes) :
    Std.HashMap Lean.Name ParsedStructInfo :=
  let constMap := KernelEnv.envConstMap env
  let rec go (nsStack : List Lean.Name) (acc : Std.HashMap Lean.Name ParsedStructInfo) :
      List ShellSupport.ParsedCommand → Std.HashMap Lean.Name ParsedStructInfo
    | [] => acc
    | cmd :: rest =>
      let kind := cmd.stx.getKind
      if kind == ``Lean.Parser.Command.namespace then
        match cmd.stx.getArgs[1]? with
        | some idStx =>
          if idStx.isIdent then go (idStx.getId :: nsStack) acc rest
          else go nsStack acc rest
        | none => go nsStack acc rest
      else if kind == ``Lean.Parser.Command.section then
        go (.anonymous :: nsStack) acc rest
      else if kind == ``Lean.Parser.Command.end then
        go (nsStack.drop 1) acc rest
      else
        let nsPrefix := foldNsStack nsStack
        let acc' :=
          match parseSimpleStructure? constMap src nsPrefix cmd with
          | some info => acc.insert info.declName info
          | none => acc
        go nsStack acc' rest
  go [] {} cmds

private def sharedBundledFields : List ParsedStructInfo → List BundledFieldSpec
  | [] => []
  | first :: rest =>
    first.fields.filterMap fun f =>
      if f.defaultKind != .none then none
      else
        let allMatch := rest.all fun m =>
          m.fields.any fun g =>
            g.fieldName == f.fieldName &&
            g.fieldTypeSrc == f.fieldTypeSrc &&
            g.canonicalTypeKey == f.canonicalTypeKey &&
            g.defaultKind == .none
        if allMatch then
          some {
            fieldName        := f.fieldName
            fieldTypeSrc     := f.fieldTypeSrc
            canonicalTypeKey := f.canonicalTypeKey
          }
        else none

private def sortParsedByStart (infos : List ParsedStructInfo) : List ParsedStructInfo :=
  infos.mergeSort fun a b =>
    a.anchor.span.startByte.val < b.anchor.span.startByte.val ||
      (a.anchor.span.startByte.val == b.anchor.span.startByte.val &&
        a.declName.toString ≤ b.declName.toString)

private theorem mem_sortParsedByStart_iff (infos : List ParsedStructInfo) (x : ParsedStructInfo) :
    x ∈ sortParsedByStart infos ↔ x ∈ infos :=
  (List.mergeSort_perm infos _).mem_iff

private def buildConceptBundleSpec?
    (protectedRoots : List Lean.Name)
    (claimed : Std.HashSet Lean.Name)
    (conceptIdx : Nat)
    (candidates : List ParsedStructInfo) : Option ConceptBundleSpec :=
  let eligible := candidates.filter fun info =>
    !protectedRoots.contains info.declName && !claimed.contains info.declName
  let sorted := sortParsedByStart eligible
  match sorted with
  | first :: rest =>
    if hM : 2 ≤ (first :: rest).length then
      if (first :: rest).all (fun info => info.nsPrefix == first.nsPrefix) then
        let shared := sharedBundledFields (first :: rest)
        if hF : 2 ≤ shared.length then
          let sharedNameSet := shared.foldl (init := ({} : Std.HashSet String))
            fun s f => s.insert f.fieldName.raw
          let startOff := first.anchor.span.startByte
          let zeroSpan := ByteSpan.ofProof startOff startOff (Nat.le_refl _)
          let insertAnchor : SubtreeAnchor := {
            nodeKind := NonEmptyText.ofLiteral "insert"
            span     := zeroSpan
          }
          let derivUnion := TypeDoctrine.dedupNonEmpty ((first :: rest).flatMap (·.derivingClasses))
          let nameSpec : ConceptNameSpec := {
            conceptIndex   := FiniteCount.saturate conceptIdx
            predicateStems := shared.map (·.fieldName)
            carrierStems   := []
            fields         := shared.map fun f =>
              { fieldName := f.fieldName, canonicalTypeKey := f.canonicalTypeKey }
          }
          let members : List ConceptMemberSpec :=
            (first :: rest).zipIdx.map fun (info, idx) =>
              let extraFields := (info.fields.filter fun f =>
                !sharedNameSet.contains f.fieldName.raw).map (·.rawLine)
              { declName   := info.declName
                sourceSpan := info.anchor.span
                nodeKind   := info.anchor.nodeKind
                rewrite    := .extendsStruct info.headerPrefix extraFields info.derivingTail
                topoDepth  := FiniteCount.saturate idx }
          some {
            conceptIndex    := FiniteCount.saturate conceptIdx
            nameSpec        := nameSpec
            insertAnchor    := insertAnchor
            fields          := shared
            members         := members
            derivingClasses := derivUnion
          }
        else none
      else none
    else none
  | [] => none

private theorem buildConceptBundleSpec?_no_protected
    (protectedRoots : List Lean.Name)
    (claimed : Std.HashSet Lean.Name)
    (conceptIdx : Nat)
    (candidates : List ParsedStructInfo)
    (spec : ConceptBundleSpec)
    (hSome : buildConceptBundleSpec? protectedRoots claimed conceptIdx candidates = some spec)
    (m : ConceptMemberSpec) (hm : m ∈ spec.members) :
    m.declName ∉ protectedRoots := by
  unfold buildConceptBundleSpec? at hSome
  dsimp only at hSome
  cases hSort : sortParsedByStart
      (candidates.filter fun info =>
        !protectedRoots.contains info.declName && !claimed.contains info.declName) with
  | nil =>
    rw [hSort] at hSome
    cases hSome
  | cons first rest =>
    rw [hSort] at hSome
    dsimp only at hSome
    split at hSome
    · split at hSome
      · split at hSome
        · cases hSome
          dsimp only at hm
          rcases List.mem_map.mp hm with ⟨⟨info, idx⟩, hZip, rfl⟩
          have hInfoSorted : info ∈ first :: rest := by
            rcases List.mem_iff_getElem.mp hZip with ⟨k, hk, hEq⟩
            have hk' : k < (first :: rest).length := by simpa [List.length_zipIdx] using hk
            rw [List.getElem_zipIdx] at hEq
            have hGet : (first :: rest)[k]'hk' = info := by
              simpa using congrArg Prod.fst hEq
            exact hGet ▸ List.getElem_mem hk'
          have hInfoSort : info ∈ sortParsedByStart
              (candidates.filter fun info =>
                !protectedRoots.contains info.declName && !claimed.contains info.declName) := by
            rw [hSort]; exact hInfoSorted
          have hInfoFilt := (mem_sortParsedByStart_iff _ info).mp hInfoSort
          have hPred := (List.mem_filter.mp hInfoFilt).2
          simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
            decide_eq_false_iff_not] at hPred
          exact hPred.1
        · cases hSome
      · cases hSome
    · cases hSome

private theorem buildConceptBundleSpec?_cardinalities
    (protectedRoots : List Lean.Name)
    (claimed : Std.HashSet Lean.Name)
    (conceptIdx : Nat)
    (candidates : List ParsedStructInfo)
    (spec : ConceptBundleSpec)
    (hSome : buildConceptBundleSpec? protectedRoots claimed conceptIdx candidates = some spec) :
    2 ≤ spec.fields.length ∧ 2 ≤ spec.members.length := by
  unfold buildConceptBundleSpec? at hSome
  dsimp only at hSome
  cases hSort : sortParsedByStart
      (candidates.filter fun info =>
        !protectedRoots.contains info.declName && !claimed.contains info.declName) with
  | nil =>
    rw [hSort] at hSome
    cases hSome
  | cons first rest =>
    rw [hSort] at hSome
    dsimp only at hSome
    split at hSome
    · rename_i hM
      split at hSome
      · split at hSome
        · rename_i hF
          cases hSome
          refine ⟨hF, ?_⟩
          simpa [List.length_map, List.length_zipIdx] using hM
        · cases hSome
      · cases hSome
    · cases hSome

private def conceptCandidates (sctx : Fca.StructFieldContext)
    (parsedMap : Std.HashMap Lean.Name ParsedStructInfo) (c : Fca.FormalConcept) :
    List ParsedStructInfo :=
  (List.range sctx.objects.size).filterMap fun g =>
    if c.extent.get g then
      match sctx.objects[g]? with
      | some nmText => parsedMap[nmText.raw.toName]?
      | none => none
    else none

private def synthesizeFromConcepts
    (sctx : Fca.StructFieldContext)
    (parsedMap : Std.HashMap Lean.Name ParsedStructInfo)
    (protectedRoots : List Lean.Name)
    (claimed : Std.HashSet Lean.Name)
    (conceptIdx : Nat) :
    List Fca.FormalConcept → List ConceptBundleSpec
  | [] => []
  | c :: rest =>
    if c.extent.popCount ≥ 2 && c.intent.popCount ≥ 2 then
      let candidates := conceptCandidates sctx parsedMap c
      match buildConceptBundleSpec? protectedRoots claimed conceptIdx candidates with
      | some spec =>
        let claimed' := spec.members.foldl (fun s m => s.insert m.declName) claimed
        spec :: synthesizeFromConcepts sctx parsedMap protectedRoots claimed' (conceptIdx + 1) rest
      | none =>
        synthesizeFromConcepts sctx parsedMap protectedRoots claimed conceptIdx rest
    else
      synthesizeFromConcepts sctx parsedMap protectedRoots claimed conceptIdx rest

private theorem synthesizeFromConcepts_no_protected
    (sctx : Fca.StructFieldContext)
    (parsedMap : Std.HashMap Lean.Name ParsedStructInfo)
    (protectedRoots : List Lean.Name)
    (claimed : Std.HashSet Lean.Name)
    (conceptIdx : Nat)
    (concepts : List Fca.FormalConcept)
    (spec : ConceptBundleSpec)
    (hSpec : spec ∈ synthesizeFromConcepts sctx parsedMap protectedRoots claimed conceptIdx concepts)
    (m : ConceptMemberSpec) (hm : m ∈ spec.members) :
    m.declName ∉ protectedRoots := by
  induction concepts generalizing claimed conceptIdx with
  | nil => simp [synthesizeFromConcepts] at hSpec
  | cons c rest ih =>
    unfold synthesizeFromConcepts at hSpec
    split at hSpec
    · dsimp only at hSpec
      cases hB : buildConceptBundleSpec? protectedRoots claimed conceptIdx
          (conceptCandidates sctx parsedMap c) with
      | none =>
        rw [hB] at hSpec
        exact ih claimed conceptIdx hSpec
      | some headSpec =>
        rw [hB] at hSpec
        rcases List.mem_cons.mp hSpec with rfl | hTail
        · exact buildConceptBundleSpec?_no_protected protectedRoots claimed conceptIdx _ spec hB m hm
        · exact ih _ (conceptIdx + 1) hTail
    · exact ih claimed conceptIdx hSpec

private theorem synthesizeFromConcepts_cardinalities
    (sctx : Fca.StructFieldContext)
    (parsedMap : Std.HashMap Lean.Name ParsedStructInfo)
    (protectedRoots : List Lean.Name)
    (claimed : Std.HashSet Lean.Name)
    (conceptIdx : Nat)
    (concepts : List Fca.FormalConcept)
    (spec : ConceptBundleSpec)
    (hSpec : spec ∈ synthesizeFromConcepts sctx parsedMap protectedRoots claimed conceptIdx concepts) :
    2 ≤ spec.fields.length ∧ 2 ≤ spec.members.length := by
  induction concepts generalizing claimed conceptIdx with
  | nil => simp [synthesizeFromConcepts] at hSpec
  | cons c rest ih =>
    unfold synthesizeFromConcepts at hSpec
    split at hSpec
    · dsimp only at hSpec
      cases hB : buildConceptBundleSpec? protectedRoots claimed conceptIdx
          (conceptCandidates sctx parsedMap c) with
      | none =>
        rw [hB] at hSpec
        exact ih claimed conceptIdx hSpec
      | some headSpec =>
        rw [hB] at hSpec
        rcases List.mem_cons.mp hSpec with rfl | hTail
        · exact buildConceptBundleSpec?_cardinalities protectedRoots claimed conceptIdx _ spec hB
        · exact ih _ (conceptIdx + 1) hTail
    · exact ih claimed conceptIdx hSpec

private def countSimpleStructsInModule (env : Lean.Environment) (modName : String)
    (protSet : Std.HashSet String) : Nat :=
  match env.header.moduleNames.findIdx? (fun mn => mn.toString == modName) with
  | none => 0
  | some idx =>
    if h : idx < env.header.moduleData.size then
      let md := env.header.moduleData[idx]
      (md.constNames.zip md.constants).foldl (init := (0 : Nat)) fun c (nm, ci) =>
        match ci with
        | .inductInfo iv =>
          let un := KernelEnv.userName nm
          if iv.numParams == 0 && iv.numIndices == 0 && iv.levelParams.isEmpty &&
             iv.ctors.length == 1 && !protSet.contains un.toString &&
             !KernelEnv.hasAuxComponent un &&
             KernelEnv.returnTypeOf iv.type != .sort .zero then
            c + 1
          else c
        | _ => c
    else 0

/-- Compute the closed set of modules in `env` that are in `targetModSet` or transitively import
    a module in `targetModSet` (single linear topological pass over `env.header.moduleNames`). -/
private def collectImportingModules (env : Lean.Environment) (targetModSet : Std.HashSet String) :
    Std.HashSet String :=
  let reach :=
    env.header.moduleNames.toList.zipIdx.foldl (init := targetModSet) fun acc (mn, idx) =>
      if acc.contains mn.toString then acc
      else if h : idx < env.header.moduleData.size then
        let md := env.header.moduleData[idx]
        if md.imports.any (fun imp => acc.contains imp.module.toString) then
          acc.insert mn.toString
        else acc
      else acc
  let mainMod := env.header.mainModule
  if reach.contains mainMod.toString then reach
  else if env.header.imports.any (fun imp => reach.contains imp.module.toString) then
    reach.insert mainMod.toString
  else reach

/-- Fast pre-loaded detector returning modules that have at least one unprotected `Fca`
    `structure` concept bundle candidate (`≥ 2` shared fields across `≥ 2` unprotected simple
    unparametrized single-constructor non-`Prop` structures). Used by `moduleNeedsTemperPass` so
    modules with repeated sibling `structure`s are never fast-path skipped. -/
def detectBundleCandidateModules (env : Lean.Environment)
    (targetModules : List NonEmptyText) (protectedRoots : List Lean.Name := []) :
    Std.HashSet String :=
  let protSet : Std.HashSet String :=
    protectedRoots.foldl (fun s n => s.insert n.toString) {}
  let candidateMods := targetModules.filter fun modNe =>
    countSimpleStructsInModule env modNe.raw protSet ≥ 2
  if candidateMods.isEmpty then {}
  else
    let constMap := KernelEnv.envConstMap env
    candidateMods.foldl (init := ({} : Std.HashSet String)) fun acc modNe =>
      let sctx := Fca.buildStructFieldContextWithMap env constMap [modNe]
      let concepts := Fca.cover (Fca.concepts2Plus sctx.ctx)
      let hasBundle := concepts.any fun c =>
        if c.intent.popCount < 2 || c.extent.popCount < 2 then false
        else
          let unprot : Nat := (List.range sctx.objects.size).foldl (init := (0 : Nat)) fun n g =>
            if c.extent.get g then
              match sctx.objects[g]? with
              | some objNm => if protSet.contains objNm.raw then n else n + 1
              | none => n
            else n
          unprot ≥ 2
      if hasBundle then acc.insert modNe.raw else acc

/-- Collect user names of `structure`s whose constructor or eliminator (`mk`, `rec`, `recOn`,
    `casesOn`) is referenced from a *different* local module. Rewriting such a structure to
    `extends` changes its constructor arity and would break cross-module positional matches or
    `mk` calls; callers pass this set into `protectedRoots` so single-module auto-bundling never
    breaks downstream modules. -/
def collectExternallyDestructuredStructs (env : Lean.Environment)
    (targetModules : List NonEmptyText) (allLocalModules : List NonEmptyText) :
    List Lean.Name :=
  let targetModSet : Std.HashSet String := targetModules.foldl (fun s m => s.insert m.raw) {}
  let localModSet : Std.HashSet String := allLocalModules.foldl (fun s m => s.insert m.raw) {}
  let ctorOrElimParent? (dep : Lean.Name) : Option Lean.Name :=
    match dep with
    | .str parent s =>
      if s == "mk" || s == "rec" || s == "recOn" || s == "casesOn" || s == "ndrec" || s == "ndrecOn" then
        match env.find? parent with
        | some (.inductInfo iv) =>
          if iv.ctors.length == 1 then some parent else none
        | _ => none
      else none
    | _ => none
  let found : Std.HashSet Lean.Name :=
    Fca.foldTargetModuleConstants env localModSet {} fun acc callerMod _ ci =>
      ci.getUsedConstantsAsSet.foldl (init := acc) fun s dep =>
        match ctorOrElimParent? dep with
        | none => s
        | some structNm =>
          match KernelEnv.moduleNameOf env structNm with
          | none => s
          | some structMod =>
            if structMod != callerMod && targetModSet.contains structMod.toString then
              s.insert (KernelEnv.userName structNm)
            else s
  found.toList

/-- Shared namespace prefix of a concept bundle's member declarations (`.anonymous` if empty). -/
def ConceptBundleSpec.targetNamespace (spec : ConceptBundleSpec) : Lean.Name :=
  match spec.members.head? with
  | some m => m.declName.getPrefix
  | none   => .anonymous

/-- Automatically synthesize deterministic `ConceptBundleSpec`s from a module's `structure`
    declarations via `Fca.buildStructFieldContext → Fca.concepts2Plus → Fca.cover`.
    - Filters to concepts with `≥ 2` exact shared fields and `≥ 2` simple, non-dependent,
      unparametrized, non-`extends`, unprotected member structures residing in `cmds`.
    - Claims members greedily in `Fca.cover` priority order so emitted member patches are
      guaranteed pairwise disjoint.
    - Sets each concept's `insertAnchor` to a zero-width anchor immediately before its earliest
      member `structure`, and sets each member's rewrite to `MemberRewrite.extendsStruct` so
      `planConceptBundle` emits `extends <ResolvedStructName>` after `Temper.Naming` runs. -/
def synthesizeStructBundleSpecs
    (env : Lean.Environment)
    (targetModules : List Lean.Name)
    (cmds : List ShellSupport.ParsedCommand)
    (src : SourceBytes)
    (protectedRoots : List Lean.Name := []) : List ConceptBundleSpec :=
  let modTexts := targetModules.filterMap fun mn =>
    match NonEmptyText.parse mn.toString with
    | .ok ne => some ne
    | .error _ => none
  let sctx := Fca.buildStructFieldContext env modTexts
  let concepts := Fca.cover (Fca.concepts2Plus sctx.ctx)
  let parsedMap := collectSimpleStructures env cmds src
  synthesizeFromConcepts sctx parsedMap protectedRoots {} 0 concepts

/-- No synthesized bundle specification ever includes a member in `protectedRoots`. -/
theorem synthesizeStructBundleSpecs_no_protected
    (env : Lean.Environment)
    (targetModules : List Lean.Name)
    (cmds : List ShellSupport.ParsedCommand)
    (src : SourceBytes)
    (protectedRoots : List Lean.Name)
    (spec : ConceptBundleSpec)
    (hSpec : spec ∈ synthesizeStructBundleSpecs env targetModules cmds src protectedRoots)
    (m : ConceptMemberSpec) (hm : m ∈ spec.members) :
    m.declName ∉ protectedRoots :=
  synthesizeFromConcepts_no_protected _ _ protectedRoots {} 0 _ spec hSpec m hm

/-- Every synthesized bundle specification bundles at least 2 shared fields across at least 2
    member structures. -/
theorem synthesizeStructBundleSpecs_cardinalities
    (env : Lean.Environment)
    (targetModules : List Lean.Name)
    (cmds : List ShellSupport.ParsedCommand)
    (src : SourceBytes)
    (protectedRoots : List Lean.Name)
    (spec : ConceptBundleSpec)
    (hSpec : spec ∈ synthesizeStructBundleSpecs env targetModules cmds src protectedRoots) :
    2 ≤ spec.fields.length ∧ 2 ≤ spec.members.length :=
  synthesizeFromConcepts_cardinalities _ _ protectedRoots {} 0 _ spec hSpec

/-! ### Section 5: Automatic `Fca.buildTheoremPremiseContext → ConceptBundleSpec` Synthesis -/

/-- Whether a syntactic binder group is explicit `(...)` or implicit-like (`{...}`, `⦃...⦄`, `[...]`). -/
private inductive BinderExplicitness where
  | explicit
  | implicitLike
  deriving Repr, BEq, DecidableEq

/-- Whether a syntactic binder group omits a default value (`:= ...`). -/
private inductive BinderDefaultState where
  | noDefault
  | hasDefault
  deriving Repr, BEq, DecidableEq

/-- Optional source text of a binder's declared type annotation. -/
private inductive BinderTypeSrc where
  | absent
  | present (src : NonEmptyText)
  deriving Repr, BEq, DecidableEq

/-- Whether a telescope entry's domain inhabits `Prop` (`Sort 0`). -/
private inductive DomainSortClass where
  | propSort
  | nonPropSort
  deriving Repr, BEq, DecidableEq

/-- Whether a telescope entry is eligible to be bundled as an explicit non-private `Prop` premise. -/
private inductive PremiseBundleability where
  | bundleable
  | notBundleable
  deriving Repr, BEq, DecidableEq

/-- One parsed syntactic binder group extracted from a theorem's `declSig` (zero raw primitives). -/
private structure ParsedBinderGroup where
  idents       : List Lean.Name
  typeSrc      : BinderTypeSrc
  rawSrc       : NonEmptyText
  explicitness : BinderExplicitness
  defaultState : BinderDefaultState
  deriving Repr, BEq

/-- One flattened `forallE` telescope entry paired with its syntactic binder group metadata
    (zero raw primitives). -/
private structure TheoremTelescopeEntry where
  index         : FiniteCount
  groupIdx      : FiniteCount
  fv            : Lean.FVarId
  binderName    : Lean.Name
  bi            : Lean.BinderInfo
  dom           : Lean.Expr
  sortClass     : DomainSortClass
  typeSrc       : BinderTypeSrc
  bundleability : PremiseBundleability
  typeKey       : NonEmptyText
  absPremKey    : NonEmptyText
  orderedFVars  : Array Lean.FVarId
  deriving Repr

/-- Parsed `by ...` theorem metadata paired with its exact source span and telescope. -/
private structure ParsedTheoremInfo where
  declName     : Lean.Name
  constName    : Lean.Name
  nsPrefix     : Lean.Name
  anchor       : SubtreeAnchor
  cmdStx       : Lean.Syntax
  headerPrefix : NonEmptyText
  binderGroups : List NonEmptyText
  entries      : List TheoremTelescopeEntry
  retType      : Lean.Expr
  retAndBy     : NonEmptyText
  indentSpaces : FiniteCount
  bodyTail     : NonEmptyText
  deriving Repr

private def applyArgsFold (constMap : Std.HashMap Lean.Name Lean.ConstantInfo)
    (headTy : Lean.Expr) (args : Array Lean.Expr) : Option Lean.Expr :=
  args.foldl (init := some headTy) fun acc arg =>
    match acc with
    | none => none
    | some ty =>
      match KernelEnv.peelMData (KernelEnv.unfoldTypeHead constMap ty) with
      | .forallE _ _ body _ => some (body.instantiate1 arg)
      | _ => none

private def inferAppSortType (constMap : Std.HashMap Lean.Name Lean.ConstantInfo)
    (localTypes : Std.HashMap Lean.FVarId Lean.Expr)
    (bvarTypes : List Lean.Expr)
    (fn : Lean.Expr) (args : Array Lean.Expr) : Option Lean.Expr :=
  let headTy? : Option Lean.Expr :=
    match KernelEnv.peelMData fn with
    | .const nm _ => (constMap[nm]?).map (·.type)
    | .fvar fv => localTypes[fv]?
    | .bvar i => bvarTypes[i]?
    | _ => none
  headTy?.bind fun hTy => applyArgsFold constMap hTy args

private def isPropDomainGo (constMap : Std.HashMap Lean.Name Lean.ConstantInfo)
    (localTypes : Std.HashMap Lean.FVarId Lean.Expr)
    (bvarTypes : List Lean.Expr) (cur : Lean.Expr) : Bool :=
  match cur with
  | .mdata _ inner => isPropDomainGo constMap localTypes bvarTypes inner
  | .sort _ => false
  | .forallE _ d b _ => isPropDomainGo constMap localTypes (d :: bvarTypes) b
  | .letE _ t _ b _ => isPropDomainGo constMap localTypes (t :: bvarTypes) b
  | appE =>
    match inferAppSortType constMap localTypes bvarTypes appE.getAppFn appE.getAppArgs with
    | some ty =>
      match KernelEnv.peelMData (KernelEnv.unfoldTypeHead constMap ty) with
      | .sort .zero => true
      | _ => false
    | none => false
termination_by KernelEnv.exprSize cur
decreasing_by
  all_goals simp only [KernelEnv.exprSize]; omega

private def isPropDomain (constMap : Std.HashMap Lean.Name Lean.ConstantInfo)
    (localTypes : Std.HashMap Lean.FVarId Lean.Expr) (e : Lean.Expr) : Bool :=
  isPropDomainGo constMap localTypes [] e

private def exprHasPrivateConst : Lean.Expr → Bool
  | .const nm _      => Lean.isPrivateName nm
  | .app f a         => exprHasPrivateConst f || exprHasPrivateConst a
  | .lam _ t b _     => exprHasPrivateConst t || exprHasPrivateConst b
  | .forallE _ t b _ => exprHasPrivateConst t || exprHasPrivateConst b
  | .letE _ t v b _  => exprHasPrivateConst t || exprHasPrivateConst v || exprHasPrivateConst b
  | .mdata _ inner   => exprHasPrivateConst inner
  | .proj _ _ inner  => exprHasPrivateConst inner
  | _                => false

private def identOccursInSyntax (stx : Lean.Syntax) (target : Lean.Name) : Bool :=
  match stx with
  | .ident _ _ nm _ => nm == target
  | .node _ _ args => args.attach.any fun ⟨a, _⟩ => identOccursInSyntax a target
  | _ => false
termination_by sizeOf stx
decreasing_by
  have := Array.sizeOf_lt_of_mem ‹_›
  simp_wf
  omega

private def lineIndentOf (bs : ByteArray) (pos : Nat) : Nat :=
  let lineStart := ShellSupport.walkBackIndent bs pos
  pos - lineStart

private def sameLineBefore (bs : ByteArray) (fromPos toPos : Nat) : Bool :=
  let rec go (i : Nat) : Bool :=
    if i < toPos then
      if bs[i]? == some '\n'.toUInt8 then false else go (i + 1)
    else true
  termination_by toPos - i
  go fromPos

private def parseBinderGroup? (src : SourceBytes) (stx : Lean.Syntax) : Option ParsedBinderGroup :=
  let kind := stx.getKind
  match sliceSyntax? src stx with
  | none => none
  | some rawStr =>
    match NonEmptyText.parse rawStr with
    | .error _ => none
    | .ok rawNe =>
      if kind == ``Lean.Parser.Term.explicitBinder then
        let args := stx.getArgs
        match args[1]?, args[2]?, args[3]? with
        | some identsNode, some optType, some optDefault =>
          let idents := identsNode.getArgs.toList.filterMap fun idS =>
            if idS.isIdent then some idS.getId else none
          if idents.isEmpty || idents.length != identsNode.getNumArgs then none
          else
            let typeSrc : BinderTypeSrc :=
              match optType.getArgs[1]? with
              | some tyStx =>
                match sliceSyntax? src tyStx with
                | some ts =>
                  match NonEmptyText.parse ts with
                  | .ok ne => .present ne
                  | .error _ => .absent
                | none => .absent
              | none => .absent
            some {
              idents       := idents
              typeSrc      := typeSrc
              rawSrc       := rawNe
              explicitness := .explicit
              defaultState := if isEmptySyntaxNode optDefault then .noDefault else .hasDefault
            }
        | _, _, _ => none
      else if kind == ``Lean.Parser.Term.implicitBinder ||
              kind == ``Lean.Parser.Term.strictImplicitBinder then
        let args := stx.getArgs
        match args[1]?, args[2]? with
        | some identsNode, some optType =>
          let idents := identsNode.getArgs.toList.filterMap fun idS =>
            if idS.isIdent then some idS.getId else none
          if idents.isEmpty || idents.length != identsNode.getNumArgs then none
          else
            let typeSrc : BinderTypeSrc :=
              match optType.getArgs[1]? with
              | some tyStx =>
                match sliceSyntax? src tyStx with
                | some ts =>
                  match NonEmptyText.parse ts with
                  | .ok ne => .present ne
                  | .error _ => .absent
                | none => .absent
              | none => .absent
            some {
              idents       := idents
              typeSrc      := typeSrc
              rawSrc       := rawNe
              explicitness := .implicitLike
              defaultState := .noDefault
            }
        | _, _ => none
      else if kind == ``Lean.Parser.Term.instBinder then
        let args := stx.getArgs
        match args[1]? with
        | some optIdent =>
          let nm :=
            match optIdent.getArgs[0]? with
            | some idS => if idS.isIdent then idS.getId else .anonymous
            | none => .anonymous
          some {
            idents       := [nm]
            typeSrc      := .absent
            rawSrc       := rawNe
            explicitness := .implicitLike
            defaultState := .noDefault
          }
        | none => none
      else none

private def flattenBinderGroups (groups : List ParsedBinderGroup) :
    List (Nat × Lean.Name × ParsedBinderGroup) :=
  groups.zipIdx.flatMap fun (g, gi) =>
    g.idents.map fun nm => (gi, nm, g)

private def peelTheoremTelescopeGo (constMap : Std.HashMap Lean.Name Lean.ConstantInfo)
    (flat : List (Nat × Lean.Name × ParsedBinderGroup))
    (idx : Nat) (localTys : Std.HashMap Lean.FVarId Lean.Expr)
    (cur : Lean.Expr) (acc : List TheoremTelescopeEntry) :
    Option (List TheoremTelescopeEntry × Lean.Expr) :=
  match flat with
  | [] => some (acc.reverse, cur)
  | (gi, synNm, grp) :: rest =>
    match KernelEnv.peelMData cur with
    | .forallE binderName dom body bi =>
      let fv := Lean.FVarId.mk (Lean.Name.num `_bnd_fv idx)
      let isProp := isPropDomain constMap localTys dom
      let ordered := (Lean.collectFVars {} dom).fvarIds
      let absDom := dom.abstract (ordered.map Lean.Expr.fvar)
      let absKey := NonEmptyText.ofOr "Prop" (canonicalExprKey absDom)
      let tyKey := NonEmptyText.ofOr "Prop" (canonicalExprKey dom)
      let hasTypeSrc := match grp.typeSrc with | .present _ => true | .absent => false
      let singleExplicit :=
        grp.explicitness == .explicit && grp.idents.length == 1 &&
        grp.defaultState == .noDefault &&
        bi == .default && !synNm.isAnonymous && !synNm.hasMacroScopes &&
        synNm == binderName && hasTypeSrc
      let entry : TheoremTelescopeEntry := {
        index         := FiniteCount.saturate idx
        groupIdx      := FiniteCount.saturate gi
        fv            := fv
        binderName    := synNm
        bi            := bi
        dom           := dom
        sortClass     := if isProp then .propSort else .nonPropSort
        typeSrc       := grp.typeSrc
        bundleability :=
          if isProp && singleExplicit && !exprHasPrivateConst dom then .bundleable
          else .notBundleable
        typeKey       := tyKey
        absPremKey    := absKey
        orderedFVars  := ordered
      }
      peelTheoremTelescopeGo constMap rest (idx + 1) (localTys.insert fv dom)
        (body.instantiate1 (.fvar fv)) (entry :: acc)
    | _ => none

private def parseSimpleTheorem?
    (constMap : Std.HashMap Lean.Name Lean.ConstantInfo)
    (userThmMap : Std.HashMap Lean.Name (Lean.Name × Lean.ConstantInfo))
    (src : SourceBytes) (nsPrefix : Lean.Name) (cmd : ShellSupport.ParsedCommand) :
    Option ParsedTheoremInfo :=
  if cmd.stx.getKind != ``Lean.Parser.Command.declaration then none
  else
    match cmd.stx.getArgs[1]? with
    | some thmStx =>
      if thmStx.getKind != ``Lean.Parser.Command.theorem then none
      else
        let tArgs := thmStx.getArgs
        match tArgs[1]?, tArgs[2]?, tArgs[3]? with
        | some declId, some declSig, some declVal =>
          if declVal.getKind != ``Lean.Parser.Command.declValSimple then none
          else
            match declId.getArgs[0]?, declId.getArgs[1]?,
                  declSig.getArgs[0]?, declSig.getArgs[1]?,
                  declVal.getArgs[1]?, declVal.getArgs[3]? with
            | some idStx, some univs, some bindersNull, some typeSpec, some byStx, some whereNode =>
              if !idStx.isIdent || !isEmptySyntaxNode univs ||
                 byStx.getKind != ``Lean.Parser.Term.byTactic ||
                 !isEmptySyntaxNode whereNode then none
              else
                let shortNm := idStx.getId
                if shortNm.isAnonymous || shortNm.hasMacroScopes then none
                else
                  let fullNm := appendName nsPrefix shortNm
                  match userThmMap[fullNm]? with
                  | none => none
                  | some (constNm, ci) =>
                    let rawBinders := bindersNull.getArgs.toList
                    if rawBinders.length < 2 then none
                    else
                      match rawBinders.mapM (parseBinderGroup? src) with
                      | none => none
                      | some groups =>
                        let flat := flattenBinderGroups groups
                        match peelTheoremTelescopeGo constMap flat 0 {} ci.type [] with
                        | none => none
                        | some (entries, retTy) =>
                          let hasTwoProps :=
                            (entries.filter (fun e => e.bundleability == .bundleable)).length ≥ 2
                          if !hasTwoProps then none
                          else
                            match byStx.getArgs[0]?, byStx.getArgs[1]? with
                            | some byTok, some tacSeq =>
                              let isBracketed :=
                                match tacSeq.getArgs[0]? with
                                | some c => c.getKind == ``Lean.Parser.Tactic.tacticSeqBracketed
                                | none => false
                              if isBracketed then none
                              else
                                match bindersNull.getPos?, typeSpec.getPos?,
                                      byTok.getTailPos?, tacSeq.getPos? with
                                | some bp, some tp, some byEnd, some tacPos =>
                                  let indentNat :=
                                    if sameLineBefore src.raw byEnd.byteIdx tacPos.byteIdx then 2
                                    else lineIndentOf src.raw tacPos.byteIdx
                                  match sliceByteRange? src cmd.anchor.span.startByte.val bp.byteIdx,
                                        sliceByteRange? src tp.byteIdx byEnd.byteIdx,
                                        sliceByteRange? src tacPos.byteIdx cmd.anchor.span.endByte.val with
                                  | some hdrStr, some retStr, some bodyStr =>
                                    match NonEmptyText.parse hdrStr,
                                          NonEmptyText.parse retStr,
                                          NonEmptyText.parse bodyStr with
                                    | .ok hdrNe, .ok retNe, .ok bodyNe =>
                                      some {
                                        declName     := fullNm
                                        constName    := constNm
                                        nsPrefix     := nsPrefix
                                        anchor       := cmd.anchor
                                        cmdStx       := cmd.stx
                                        headerPrefix := hdrNe
                                        binderGroups := groups.map (·.rawSrc)
                                        entries      := entries
                                        retType      := retTy
                                        retAndBy     := retNe
                                        indentSpaces := FiniteCount.saturate indentNat
                                        bodyTail     := bodyNe
                                      }
                                    | _, _, _ => none
                                  | _, _, _ => none
                                | _, _, _, _ => none
                            | _, _ => none
            | _, _, _, _, _, _ => none
        | _, _, _ => none
    | none => none

private def collectTargetTheorems (env : Lean.Environment) (targetModules : List Lean.Name) :
    Std.HashMap Lean.Name (Lean.Name × Lean.ConstantInfo) × Std.HashSet Lean.Name :=
  let modSet : Std.HashSet String :=
    targetModules.foldl (fun s m => s.insert m.toString) {}
  Fca.foldTargetModuleConstants env modSet ({}, {}) fun (thmMap, targetSet) _ nm ci =>
    match ci with
    | .thmInfo _ =>
      let un := KernelEnv.userName nm
      if !KernelEnv.hasAuxComponent un then
        (thmMap.insert un (nm, ci), targetSet.insert nm)
      else (thmMap, targetSet)
    | _ => (thmMap, targetSet)

private def collectReferencedTargets (env : Lean.Environment)
    (targetModSet : Std.HashSet String)
    (targetConsts : Std.HashSet Lean.Name) : Std.HashSet Lean.Name :=
  if targetConsts.isEmpty then {}
  else
    let scanMods := collectImportingModules env targetModSet
    Fca.foldTargetModuleConstants env scanMods {} fun acc _ caller ci =>
      let callerUser := KernelEnv.userName caller
      ci.getUsedConstantsAsSet.foldl (init := acc) fun s dep =>
        if targetConsts.contains dep && KernelEnv.userName dep != callerUser then
          s.insert dep
        else s

private def collectSimpleTheorems (env : Lean.Environment) (targetModules : List Lean.Name)
    (cmds : List ShellSupport.ParsedCommand) (src : SourceBytes) :
    Std.HashMap Lean.Name ParsedTheoremInfo × Std.HashSet Lean.Name :=
  let constMap := KernelEnv.envConstMap env
  let targetModSet : Std.HashSet String :=
    targetModules.foldl (fun s m => s.insert m.toString) {}
  let (userThmMap, targetSet) := collectTargetTheorems env targetModules
  let referenced := collectReferencedTargets env targetModSet targetSet
  let rec go (nsStack : List Lean.Name) (acc : Std.HashMap Lean.Name ParsedTheoremInfo) :
      List ShellSupport.ParsedCommand → Std.HashMap Lean.Name ParsedTheoremInfo
    | [] => acc
    | cmd :: rest =>
      let kind := cmd.stx.getKind
      if kind == ``Lean.Parser.Command.namespace then
        match cmd.stx.getArgs[1]? with
        | some idStx =>
          if idStx.isIdent then go (idStx.getId :: nsStack) acc rest
          else go nsStack acc rest
        | none => go nsStack acc rest
      else if kind == ``Lean.Parser.Command.section then
        go (.anonymous :: nsStack) acc rest
      else if kind == ``Lean.Parser.Command.end then
        go (nsStack.drop 1) acc rest
      else
        let nsPrefix := foldNsStack nsStack
        let acc' :=
          match parseSimpleTheorem? constMap userThmMap src nsPrefix cmd with
          | some info => acc.insert info.declName info
          | none => acc
        go nsStack acc' rest
  (go [] {} cmds, referenced)

private def entryByFV? (entries : List TheoremTelescopeEntry) (fv : Lean.FVarId) :
    Option TheoremTelescopeEntry :=
  entries.find? fun e => e.fv == fv

private def isValidParamEntry (e : TheoremTelescopeEntry) : Bool :=
  let hasTypeSrc := match e.typeSrc with | .present _ => true | .absent => false
  e.sortClass == .nonPropSort && !e.bi.isInstImplicit && e.orderedFVars.isEmpty &&
  !KernelEnv.isSortExpr e.dom && !exprHasPrivateConst e.dom &&
  !e.binderName.isAnonymous && !e.binderName.hasMacroScopes && hasTypeSrc

private def premIsBundleableWithParams (entries : List TheoremTelescopeEntry)
    (e : TheoremTelescopeEntry) : Bool :=
  e.bundleability == .bundleable &&
  e.orderedFVars.all fun fv =>
    match entryByFV? entries fv with
    | some pe => pe.index.val < e.index.val && isValidParamEntry pe
    | none => false

private def dedupOrderedFVars (lists : List (Array Lean.FVarId)) : List Lean.FVarId :=
  (lists.foldl (init := ([] : List Lean.FVarId)) fun acc arr =>
    arr.foldl (init := acc) fun a fv =>
      if a.contains fv then a else fv :: a).reverse

private def matchPremisesForMember
    (firstEntries : List TheoremTelescopeEntry)
    (chosenFirst : List TheoremTelescopeEntry)
    (member : ParsedTheoremInfo) :
    Option (List TheoremTelescopeEntry) :=
  let rec go (used : List Nat) :
      List TheoremTelescopeEntry → Option (List TheoremTelescopeEntry)
    | [] => some []
    | fp :: rest =>
      let cand? := member.entries.find? fun mp =>
        !used.contains mp.index.val &&
        premIsBundleableWithParams member.entries mp &&
        mp.absPremKey == fp.absPremKey
      match cand? with
      | none => none
      | some mp =>
        match go (mp.index.val :: used) rest with
        | none => none
        | some tail => some (mp :: tail)
  let _ := firstEntries
  go [] chosenFirst

private def premNotDependedOn (info : ParsedTheoremInfo) (bundled : List TheoremTelescopeEntry) : Bool :=
  let bundledFVs := bundled.map (·.fv)
  let bundledIdxs := bundled.map (·.index.val)
  let retOk := bundledFVs.all fun fv => !info.retType.containsFVar fv
  let restOk := info.entries.all fun e =>
    if bundledIdxs.contains e.index.val then true
    else bundledFVs.all fun fv => !e.dom.containsFVar fv
  retOk && restOk

private def matchMemberAligned
    (firstEntries : List TheoremTelescopeEntry)
    (alignedFirst : List TheoremTelescopeEntry)
    (firstParamsLen : Nat)
    (firstParamTypeKeys : List String)
    (firstJointKeys : List String)
    (m : ParsedTheoremInfo) :
    Option (ParsedTheoremInfo × List TheoremTelescopeEntry) :=
  match matchPremisesForMember firstEntries alignedFirst m with
  | none => none
  | some mPrems =>
    if !premNotDependedOn m mPrems then none
    else
      let mParams := dedupOrderedFVars (mPrems.map (·.orderedFVars))
      let mParamEntries := mParams.filterMap (entryByFV? m.entries)
      if mParams.length != firstParamsLen ||
         mParamEntries.length != firstParamsLen then none
      else if mParamEntries.map (·.typeKey.raw) != firstParamTypeKeys then none
      else
        let mJointKeys := mPrems.map fun mp =>
          canonicalExprKey (mp.dom.abstract (mParams.toArray.map Lean.Expr.fvar))
        if mJointKeys != firstJointKeys then none
        else some (m, mPrems)

private theorem matchMemberAligned_fst
    (firstEntries alignedFirst : List TheoremTelescopeEntry)
    (firstParamsLen : Nat) (firstParamTypeKeys firstJointKeys : List String)
    (m : ParsedTheoremInfo)
    (q : ParsedTheoremInfo × List TheoremTelescopeEntry)
    (h : matchMemberAligned firstEntries alignedFirst firstParamsLen
      firstParamTypeKeys firstJointKeys m = some q) :
    q.1 = m := by
  unfold matchMemberAligned at h
  cases hM : matchPremisesForMember firstEntries alignedFirst m with
  | none => rw [hM] at h; cases h
  | some mPrems =>
    rw [hM] at h; dsimp only at h
    split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · split at h
          · cases h
          · cases h; rfl

private def sharedPremiseMatches (first : ParsedTheoremInfo) (rest : List ParsedTheoremInfo) :
    Option (List TheoremTelescopeEntry × List (ParsedTheoremInfo × List TheoremTelescopeEntry)) :=
  let eligFirst := first.entries.filter (premIsBundleableWithParams first.entries)
  let sharedFirst := eligFirst.filter fun fp =>
    rest.all fun m =>
      m.entries.any fun mp =>
        premIsBundleableWithParams m.entries mp && mp.absPremKey == fp.absPremKey
  -- Greedily pick mutually consistent premises matching every member (distinct indices).
  let rec alignAll (chosenFirst : List TheoremTelescopeEntry)
      (remaining : List TheoremTelescopeEntry) :
      List TheoremTelescopeEntry :=
    match remaining with
    | [] => chosenFirst.reverse
    | fp :: tail =>
      let trial := fp :: chosenFirst
      let ok := rest.all fun m => (matchPremisesForMember first.entries trial m).isSome
      if ok then alignAll trial tail else alignAll chosenFirst tail
  let alignedFirst := alignAll [] sharedFirst
  -- Ensure all members have identical joint parameter structure and non-dependent premises.
  let firstParams := dedupOrderedFVars (alignedFirst.map (·.orderedFVars))
  let firstParamEntries := firstParams.filterMap (entryByFV? first.entries)
  if firstParamEntries.length != firstParams.length then none
  else
    let firstParamTypeKeys := firstParamEntries.map (·.typeKey.raw)
    let firstJointKeys := alignedFirst.map fun fp =>
      canonicalExprKey (fp.dom.abstract (firstParams.toArray.map Lean.Expr.fvar))
    if !premNotDependedOn first alignedFirst then none
    else
      match rest.mapM (matchMemberAligned first.entries alignedFirst
          firstParams.length firstParamTypeKeys firstJointKeys) with
      | none => none
      | some mRest =>
        -- Deduplicate field names (if two distinct premises somehow share binderName, skip second).
        let dedupRes : List Nat × Std.HashSet String :=
          (alignedFirst.zipIdx).foldl (init := ([], {}))
            fun (keep, seen) (fp, i) =>
              if seen.contains fp.binderName.toString then (keep, seen)
              else (i :: keep, seen.insert fp.binderName.toString)
        let keepIdxs := dedupRes.1.reverse
        if keepIdxs.length < 2 then none
        else
          let filt {α : Type} (xs : List α) : List α :=
            keepIdxs.filterMap fun i => xs[i]?
          let fKept := filt alignedFirst
          let rKept := mRest.map fun (m, ps) => (m, filt ps)
          some (fKept, rKept)

private def stripHypPrefixStem (raw : String) : String :=
  match raw.toList with
  | 'h' :: c :: rest =>
    if 'A' ≤ c && c ≤ 'Z' then String.ofList (c :: rest) else raw
  | _ => raw

private def chooseBundleBinderName (members : List ParsedTheoremInfo) : Option NonEmptyText :=
  let candidates :=
    ["hBundle", "hPrem", "hPrems", "hCond", "hConds", "hHyp", "hHyps", "hCtx", "hValid"]
  match candidates.find? fun cand =>
    let nm := Lean.Name.mkStr1 cand
    members.all fun m => !identOccursInSyntax m.cmdStx nm
  with
  | some s =>
    match NonEmptyText.parse s with
    | .ok ne => some ne
    | .error _ => none
  | none => none

private def buildMemberBinderSlots (binderGroups : List NonEmptyText)
    (bundledGroupIdxs : List Nat) : List BinderSlot :=
  let rec go (inserted : Bool) : List (NonEmptyText × Nat) → List BinderSlot
    | [] => if inserted then [] else [.bundledHere]
    | (raw, gi) :: rest =>
      if bundledGroupIdxs.contains gi then
        if inserted then go true rest
        else .bundledHere :: go true rest
      else
        .kept raw :: go inserted rest
  go false binderGroups.zipIdx

private def sortParsedTheoremsByStart (infos : List ParsedTheoremInfo) : List ParsedTheoremInfo :=
  infos.mergeSort fun a b =>
    a.anchor.span.startByte.val < b.anchor.span.startByte.val ||
      (a.anchor.span.startByte.val == b.anchor.span.startByte.val &&
        a.declName.toString ≤ b.declName.toString)

private theorem mem_sortParsedTheoremsByStart_iff (infos : List ParsedTheoremInfo)
    (x : ParsedTheoremInfo) :
    x ∈ sortParsedTheoremsByStart infos ↔ x ∈ infos :=
  (List.mergeSort_perm infos _).mem_iff

private theorem mapM_option_mem {α β : Type} (f : α → Option β) :
    ∀ {xs : List α} {ys : List β}, xs.mapM f = some ys →
      ∀ y ∈ ys, ∃ x ∈ xs, f x = some y
  | [], ys, hMap, y, hy => by
    simp [List.mapM_nil] at hMap
    subst hMap
    cases hy
  | x :: xs, ys, hMap, y, hy => by
    rw [List.mapM_cons] at hMap
    cases hx : f x with
    | none => simp [hx] at hMap
    | some y0 =>
      simp only [hx, Option.bind_eq_bind, Option.bind_some] at hMap
      cases hxs : xs.mapM f with
      | none => simp [hxs] at hMap
      | some ys0 =>
        simp only [hxs, Option.bind_some, Option.pure_def, Option.some.injEq] at hMap
        subst hMap
        rcases List.mem_cons.mp hy with rfl | htail
        · exact ⟨x, List.mem_cons_self, hx⟩
        · rcases mapM_option_mem f hxs y htail with ⟨x', hx', hfx'⟩
          exact ⟨x', List.mem_cons_of_mem _ hx', hfx'⟩

private theorem sharedPremiseMatches_members_in
    (first : ParsedTheoremInfo) (rest : List ParsedTheoremInfo)
    (firstPrems : List TheoremTelescopeEntry)
    (restMatches : List (ParsedTheoremInfo × List TheoremTelescopeEntry))
    (hSh : sharedPremiseMatches first rest = some (firstPrems, restMatches)) :
    ∀ p ∈ restMatches, p.1 ∈ rest := by
  unfold sharedPremiseMatches at hSh
  dsimp only at hSh
  split at hSh
  · cases hSh
  · split at hSh
    · cases hSh
    · cases hMR : rest.mapM (matchMemberAligned first.entries _ _ _ _) with
      | none =>
        rw [hMR] at hSh
        cases hSh
      | some mRest =>
        rw [hMR] at hSh
        dsimp only at hSh
        split at hSh
        · cases hSh
        · cases hSh
          intro p hp
          rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
          rcases mapM_option_mem _ hMR q hq with ⟨m, hm, hfm⟩
          have heq := matchMemberAligned_fst _ _ _ _ _ m q hfm
          rw [heq]
          exact hm

private def buildPremiseMember? (bundleBinderNe : NonEmptyText)
    (firstPrems : List TheoremTelescopeEntry)
    (entry : (ParsedTheoremInfo × List TheoremTelescopeEntry) × Nat) :
    Option ConceptMemberSpec :=
  let ((info, prems), idx) := entry
  let mParams := dedupOrderedFVars (prems.map (·.orderedFVars))
  let mParamArgs? := mParams.mapM fun fv =>
    match entryByFV? info.entries fv with
    | some pe =>
      match NonEmptyText.parse pe.binderName.toString with
      | .ok ne => some ne
      | .error _ => none
    | none => none
  let unpack? : Option (List PremiseUnpackBinding) :=
    (prems.zip firstPrems).mapM fun (mp, fp) =>
      match NonEmptyText.parse mp.binderName.toString,
            NonEmptyText.parse fp.binderName.toString with
      | .ok loc, .ok fld => some { localName := loc, fieldName := fld }
      | _, _ => none
  match mParamArgs?, unpack? with
  | some paramArgs, some unpackBindings =>
    let groupIdxs := prems.map (·.groupIdx.val)
    let slots := buildMemberBinderSlots info.binderGroups groupIdxs
    some {
      declName   := info.declName
      sourceSpan := info.anchor.span
      nodeKind   := info.anchor.nodeKind
      rewrite    := .bundlePremises
        info.headerPrefix slots bundleBinderNe paramArgs
        info.retAndBy unpackBindings info.indentSpaces info.bodyTail
      topoDepth  := FiniteCount.saturate idx
    }
  | _, _ => none

private theorem buildPremiseMember?_declName (bundleBinderNe : NonEmptyText)
    (firstPrems : List TheoremTelescopeEntry)
    (entry : (ParsedTheoremInfo × List TheoremTelescopeEntry) × Nat)
    (m : ConceptMemberSpec)
    (h : buildPremiseMember? bundleBinderNe firstPrems entry = some m) :
    m.declName = entry.1.1.declName := by
  unfold buildPremiseMember? at h
  cases entry with
  | mk p idx =>
    cases p with
    | mk info prems =>
      dsimp only at h
      split at h
      · cases h; rfl
      · cases h

private def buildPremiseBundleSpec?
    (protectedRoots : List Lean.Name)
    (referencedConsts : Std.HashSet Lean.Name)
    (claimed : Std.HashSet Lean.Name)
    (conceptIdx : Nat)
    (candidates : List ParsedTheoremInfo) : Option ConceptBundleSpec :=
  let eligible := candidates.filter fun info =>
    !protectedRoots.contains info.declName &&
    !claimed.contains info.declName &&
    !referencedConsts.contains info.constName
  let sorted := sortParsedTheoremsByStart eligible
  match sorted with
  | first :: rest =>
    if 2 ≤ (first :: rest).length then
      if (first :: rest).all (fun info => info.nsPrefix == first.nsPrefix) then
        match sharedPremiseMatches first rest with
        | none => none
        | some (firstPrems, restMatches) =>
          if 2 ≤ firstPrems.length then
            match chooseBundleBinderName (first :: rest) with
            | none => none
            | some bundleBinderNe =>
              let firstParams := dedupOrderedFVars (firstPrems.map (·.orderedFVars))
              let firstParamEntries := firstParams.filterMap (entryByFV? first.entries)
              let paramSpecs? : Option (List BundledParamSpec) :=
                firstParamEntries.mapM fun pe =>
                  match pe.typeSrc, NonEmptyText.parse pe.binderName.toString with
                  | .present ts, .ok pn => some { paramName := pn, paramType := ts }
                  | _, _ => none
              let paramKeyTag := String.intercalate "," (firstParamEntries.map (·.typeKey.raw))
              let bundledFields? : Option (List BundledFieldSpec) :=
                firstPrems.mapM fun fp =>
                  let jointKey := canonicalExprKey
                    (fp.dom.abstract (firstParams.toArray.map Lean.Expr.fvar))
                  let taggedKey := s!"Prop({paramKeyTag})=>{jointKey}"
                  match fp.typeSrc, NonEmptyText.parse fp.binderName.toString,
                        NonEmptyText.parse taggedKey with
                  | .present ts, .ok fn, .ok kn =>
                    some { fieldName := fn, fieldTypeSrc := ts, canonicalTypeKey := kn }
                  | _, _, _ => none
              match paramSpecs?, bundledFields? with
              | some paramSpecs, some bundledFields =>
                if 2 ≤ bundledFields.length then
                  let allPairs := (first, firstPrems) :: restMatches
                  match allPairs.zipIdx.mapM (buildPremiseMember? bundleBinderNe firstPrems) with
                  | some members =>
                    if 2 ≤ members.length then
                      let startOff := first.anchor.span.startByte
                      let zeroSpan := ByteSpan.ofProof startOff startOff (Nat.le_refl _)
                      let insertAnchor : SubtreeAnchor := {
                        nodeKind := NonEmptyText.ofLiteral "insert"
                        span     := zeroSpan
                      }
                      let nameSpec : ConceptNameSpec := {
                        conceptIndex   := FiniteCount.saturate conceptIdx
                        predicateStems := bundledFields.map fun f =>
                          NonEmptyText.ofOr "Valid" (stripHypPrefixStem f.fieldName.raw)
                        carrierStems   := []
                        fields         := bundledFields.map fun f =>
                          { fieldName := f.fieldName, canonicalTypeKey := f.canonicalTypeKey }
                      }
                      some {
                        conceptIndex    := FiniteCount.saturate conceptIdx
                        nameSpec        := nameSpec
                        insertAnchor    := insertAnchor
                        fields          := bundledFields
                        members         := members
                        derivingClasses := []
                        bundleKind      := .propPremise paramSpecs bundleBinderNe
                      }
                    else none
                  | none => none
                else none
              | _, _ => none
          else none
      else none
    else none
  | [] => none

private theorem buildPremiseBundleSpec?_cardinalities
    (protectedRoots : List Lean.Name)
    (referencedConsts : Std.HashSet Lean.Name)
    (claimed : Std.HashSet Lean.Name)
    (conceptIdx : Nat)
    (candidates : List ParsedTheoremInfo)
    (spec : ConceptBundleSpec)
    (hSome : buildPremiseBundleSpec? protectedRoots referencedConsts claimed conceptIdx candidates = some spec) :
    2 ≤ spec.fields.length ∧ 2 ≤ spec.members.length := by
  unfold buildPremiseBundleSpec? at hSome
  dsimp only at hSome
  cases hSort : sortParsedTheoremsByStart
      (candidates.filter fun info =>
        !protectedRoots.contains info.declName &&
        !claimed.contains info.declName &&
        !referencedConsts.contains info.constName) with
  | nil => rw [hSort] at hSome; cases hSome
  | cons first rest =>
    rw [hSort] at hSome
    dsimp only at hSome
    split at hSome
    · split at hSome
      · cases hSh : sharedPremiseMatches first rest with
        | none => rw [hSh] at hSome; cases hSome
        | some pair =>
          rcases pair with ⟨firstPrems, restMatches⟩
          rw [hSh] at hSome; dsimp only at hSome
          split at hSome
          · cases hBn : chooseBundleBinderName (first :: rest) with
            | none => rw [hBn] at hSome; cases hSome
            | some bundleBinderNe =>
              rw [hBn] at hSome; dsimp only at hSome
              split at hSome
              · rename_i paramSpecs bundledFields _ _
                split at hSome
                · rename_i hBF
                  cases hMs : List.mapM (buildPremiseMember? bundleBinderNe firstPrems) _ with
                  | none => rw [hMs] at hSome; cases hSome
                  | some members =>
                    rw [hMs] at hSome; dsimp only at hSome
                    split at hSome
                    · rename_i hMem
                      cases hSome
                      exact ⟨hBF, hMem⟩
                    · cases hSome
                · cases hSome
              · cases hSome
          · cases hSome
      · cases hSome
    · cases hSome

private theorem buildPremiseBundleSpec?_no_protected
    (protectedRoots : List Lean.Name)
    (referencedConsts : Std.HashSet Lean.Name)
    (claimed : Std.HashSet Lean.Name)
    (conceptIdx : Nat)
    (candidates : List ParsedTheoremInfo)
    (spec : ConceptBundleSpec)
    (hSome : buildPremiseBundleSpec? protectedRoots referencedConsts claimed conceptIdx candidates = some spec)
    (m : ConceptMemberSpec) (hm : m ∈ spec.members) :
    m.declName ∉ protectedRoots := by
  unfold buildPremiseBundleSpec? at hSome
  dsimp only at hSome
  cases hSort : sortParsedTheoremsByStart
      (candidates.filter fun info =>
        !protectedRoots.contains info.declName &&
        !claimed.contains info.declName &&
        !referencedConsts.contains info.constName) with
  | nil => rw [hSort] at hSome; cases hSome
  | cons first rest =>
    rw [hSort] at hSome
    dsimp only at hSome
    split at hSome
    · split at hSome
      · cases hSh : sharedPremiseMatches first rest with
        | none => rw [hSh] at hSome; cases hSome
        | some pair =>
          rcases pair with ⟨firstPrems, restMatches⟩
          rw [hSh] at hSome; dsimp only at hSome
          split at hSome
          · cases hBn : chooseBundleBinderName (first :: rest) with
            | none => rw [hBn] at hSome; cases hSome
            | some bundleBinderNe =>
              rw [hBn] at hSome; dsimp only at hSome
              split at hSome
              · rename_i paramSpecs bundledFields _ _
                split at hSome
                · cases hMs : List.mapM (buildPremiseMember? bundleBinderNe firstPrems) _ with
                  | none => rw [hMs] at hSome; cases hSome
                  | some members =>
                    rw [hMs] at hSome; dsimp only at hSome
                    split at hSome
                    · cases hSome
                      rcases mapM_option_mem _ hMs m hm with ⟨entry, hEntryZip, hEntryEq⟩
                      have hDeclEq := buildPremiseMember?_declName bundleBinderNe firstPrems entry m hEntryEq
                      have hEntryMem : entry.1 ∈ (first, firstPrems) :: restMatches := by
                        rcases List.mem_iff_getElem.mp hEntryZip with ⟨k, hk, hGet⟩
                        have hk' : k < ((first, firstPrems) :: restMatches).length := by
                          simpa [List.length_zipIdx] using hk
                        rw [List.getElem_zipIdx] at hGet
                        have hFst : ((first, firstPrems) :: restMatches)[k]'hk' = entry.1 := by
                          simpa using congrArg Prod.fst hGet
                        exact hFst ▸ List.getElem_mem hk'
                      have hInfoSorted : entry.1.1 ∈ first :: rest := by
                        rcases List.mem_cons.mp hEntryMem with hHead | hTail
                        · rw [hHead]; exact List.mem_cons_self
                        · exact List.mem_cons_of_mem _
                            (sharedPremiseMatches_members_in first rest firstPrems restMatches hSh entry.1 hTail)
                      have hInfoSort : entry.1.1 ∈ sortParsedTheoremsByStart
                          (candidates.filter fun info =>
                            !protectedRoots.contains info.declName &&
                            !claimed.contains info.declName &&
                            !referencedConsts.contains info.constName) := by
                        rw [hSort]; exact hInfoSorted
                      have hInfoFilt := (mem_sortParsedTheoremsByStart_iff _ entry.1.1).mp hInfoSort
                      have hPred := (List.mem_filter.mp hInfoFilt).2
                      simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
                        decide_eq_false_iff_not] at hPred
                      rw [hDeclEq]
                      exact hPred.1.1
                    · cases hSome
                · cases hSome
              · cases hSome
          · cases hSome
      · cases hSome
    · cases hSome

private def premiseConceptCandidates (pctx : Fca.TheoremPremiseContext)
    (parsedMap : Std.HashMap Lean.Name ParsedTheoremInfo) (c : Fca.FormalConcept) :
    List ParsedTheoremInfo :=
  (List.range pctx.objects.size).filterMap fun g =>
    if c.extent.get g then
      match pctx.objects[g]? with
      | some nmText => parsedMap[nmText.raw.toName]?
      | none => none
    else none

private def synthesizePremiseFromConcepts
    (pctx : Fca.TheoremPremiseContext)
    (parsedMap : Std.HashMap Lean.Name ParsedTheoremInfo)
    (protectedRoots : List Lean.Name)
    (referencedConsts : Std.HashSet Lean.Name)
    (claimed : Std.HashSet Lean.Name)
    (conceptIdx : Nat) :
    List Fca.FormalConcept → List ConceptBundleSpec
  | [] => []
  | c :: rest =>
    if c.extent.popCount ≥ 2 && c.intent.popCount ≥ 2 then
      let candidates := premiseConceptCandidates pctx parsedMap c
      match buildPremiseBundleSpec? protectedRoots referencedConsts claimed conceptIdx candidates with
      | some spec =>
        let claimed' := spec.members.foldl (fun s m => s.insert m.declName) claimed
        spec :: synthesizePremiseFromConcepts pctx parsedMap protectedRoots referencedConsts
          claimed' (conceptIdx + 1) rest
      | none =>
        synthesizePremiseFromConcepts pctx parsedMap protectedRoots referencedConsts
          claimed conceptIdx rest
    else
      synthesizePremiseFromConcepts pctx parsedMap protectedRoots referencedConsts
        claimed conceptIdx rest

private theorem synthesizePremiseFromConcepts_no_protected
    (pctx : Fca.TheoremPremiseContext)
    (parsedMap : Std.HashMap Lean.Name ParsedTheoremInfo)
    (protectedRoots : List Lean.Name)
    (referencedConsts : Std.HashSet Lean.Name)
    (claimed : Std.HashSet Lean.Name)
    (conceptIdx : Nat)
    (concepts : List Fca.FormalConcept)
    (spec : ConceptBundleSpec)
    (hSpec : spec ∈ synthesizePremiseFromConcepts pctx parsedMap protectedRoots referencedConsts
      claimed conceptIdx concepts)
    (m : ConceptMemberSpec) (hm : m ∈ spec.members) :
    m.declName ∉ protectedRoots := by
  induction concepts generalizing claimed conceptIdx with
  | nil => simp [synthesizePremiseFromConcepts] at hSpec
  | cons c rest ih =>
    unfold synthesizePremiseFromConcepts at hSpec
    split at hSpec
    · dsimp only at hSpec
      cases hB : buildPremiseBundleSpec? protectedRoots referencedConsts claimed conceptIdx
          (premiseConceptCandidates pctx parsedMap c) with
      | none =>
        rw [hB] at hSpec
        exact ih claimed conceptIdx hSpec
      | some headSpec =>
        rw [hB] at hSpec
        rcases List.mem_cons.mp hSpec with rfl | hTail
        · exact buildPremiseBundleSpec?_no_protected protectedRoots referencedConsts
            claimed conceptIdx _ spec hB m hm
        · exact ih _ (conceptIdx + 1) hTail
    · exact ih claimed conceptIdx hSpec

private theorem synthesizePremiseFromConcepts_cardinalities
    (pctx : Fca.TheoremPremiseContext)
    (parsedMap : Std.HashMap Lean.Name ParsedTheoremInfo)
    (protectedRoots : List Lean.Name)
    (referencedConsts : Std.HashSet Lean.Name)
    (claimed : Std.HashSet Lean.Name)
    (conceptIdx : Nat)
    (concepts : List Fca.FormalConcept)
    (spec : ConceptBundleSpec)
    (hSpec : spec ∈ synthesizePremiseFromConcepts pctx parsedMap protectedRoots referencedConsts
      claimed conceptIdx concepts) :
    2 ≤ spec.fields.length ∧ 2 ≤ spec.members.length := by
  induction concepts generalizing claimed conceptIdx with
  | nil => simp [synthesizePremiseFromConcepts] at hSpec
  | cons c rest ih =>
    unfold synthesizePremiseFromConcepts at hSpec
    split at hSpec
    · dsimp only at hSpec
      cases hB : buildPremiseBundleSpec? protectedRoots referencedConsts claimed conceptIdx
          (premiseConceptCandidates pctx parsedMap c) with
      | none =>
        rw [hB] at hSpec
        exact ih claimed conceptIdx hSpec
      | some headSpec =>
        rw [hB] at hSpec
        rcases List.mem_cons.mp hSpec with rfl | hTail
        · exact buildPremiseBundleSpec?_cardinalities protectedRoots referencedConsts
            claimed conceptIdx _ spec hB
        · exact ih _ (conceptIdx + 1) hTail
    · exact ih claimed conceptIdx hSpec

/-- Fast pre-loaded detector returning modules that have at least one unprotected `Fca`
    theorem-premise concept bundle candidate (`≥ 2` shared `Prop` premises across `≥ 2`
    unprotected theorems with zero external/internal call sites). -/
def detectPremiseBundleCandidateModules (env : Lean.Environment)
    (targetModules : List NonEmptyText) (protectedRoots : List Lean.Name := []) :
    Std.HashSet String :=
  if targetModules.isEmpty then {}
  else
    let protSet : Std.HashSet String :=
      protectedRoots.foldl (fun s n => s.insert n.toString) {}
    let allTargetModSet : Std.HashSet String :=
      targetModules.foldl (fun s m => s.insert m.raw) {}
    let perMod := targetModules.filterMap fun modNe =>
      let (userThmMap, targetSet) := collectTargetTheorems env [modNe.raw.toName]
      if userThmMap.size < 2 then none else some (modNe, userThmMap, targetSet)
    if perMod.isEmpty then {}
    else
      let allTargetSet : Std.HashSet Lean.Name :=
        perMod.foldl (init := {}) fun acc (_, _, ts) =>
          ts.fold (init := acc) fun s nm => s.insert nm
      let referenced := collectReferencedTargets env allTargetModSet allTargetSet
      let constMap := KernelEnv.envConstMap env
      let subClasses := Fca.collectSubsingletonClasses env constMap
      perMod.foldl (init := ({} : Std.HashSet String)) fun acc (modNe, userThmMap, _) =>
        let pctx := Fca.buildTheoremPremiseContextWithMap env constMap subClasses [modNe]
        let concepts := Fca.cover (Fca.concepts2Plus pctx.ctx)
        let hasBundle := concepts.any fun c =>
          if c.intent.popCount < 2 || c.extent.popCount < 2 then false
          else
            let unprot : Nat := (List.range pctx.objects.size).foldl (init := (0 : Nat)) fun n g =>
              if c.extent.get g then
                match pctx.objects[g]? with
                | some objNm =>
                  if protSet.contains objNm.raw then n
                  else
                    match userThmMap[objNm.raw.toName]? with
                    | some (constNm, _) => if referenced.contains constNm then n else n + 1
                    | none => n
                | none => n
              else n
            unprot ≥ 2
        if hasBundle then acc.insert modNe.raw else acc

/-- Automatically synthesize deterministic `ConceptBundleSpec`s from a module's theorems via
    `Fca.buildTheoremPremiseContext → Fca.concepts2Plus → Fca.cover`.
    - Filters to concepts with `≥ 2` shared non-dependent explicit `Prop` premises across `≥ 2`
      unprotected `by ...`-proof theorems in the same module & namespace with zero call sites.
    - Emits a `Prop` `structure` with `@[simp]` constructor-projection lemmas and rewrites each
      member theorem to accept `(hBundle : <BundleName> <params>)`, prepending
      `have <local> := hBundle.<field>` inside its `by ...` proof body.
    - Fails closed on term-mode proofs, dependent hypotheses, bracketed `tacticSeq`s, or any
      theorem referenced by another constant in `env`. -/
def synthesizePremiseBundleSpecs
    (env : Lean.Environment)
    (targetModules : List Lean.Name)
    (cmds : List ShellSupport.ParsedCommand)
    (src : SourceBytes)
    (protectedRoots : List Lean.Name := []) : List ConceptBundleSpec :=
  let modTexts := targetModules.filterMap fun mn =>
    match NonEmptyText.parse mn.toString with
    | .ok ne => some ne
    | .error _ => none
  let pctx := Fca.buildTheoremPremiseContext env modTexts
  let concepts := Fca.cover (Fca.concepts2Plus pctx.ctx)
  let (parsedMap, referenced) := collectSimpleTheorems env targetModules cmds src
  synthesizePremiseFromConcepts pctx parsedMap protectedRoots referenced {} 0 concepts

/-- No synthesized premise bundle specification ever includes a theorem in `protectedRoots`. -/
theorem synthesizePremiseBundleSpecs_no_protected
    (env : Lean.Environment)
    (targetModules : List Lean.Name)
    (cmds : List ShellSupport.ParsedCommand)
    (src : SourceBytes)
    (protectedRoots : List Lean.Name)
    (spec : ConceptBundleSpec)
    (hSpec : spec ∈ synthesizePremiseBundleSpecs env targetModules cmds src protectedRoots)
    (m : ConceptMemberSpec) (hm : m ∈ spec.members) :
    m.declName ∉ protectedRoots :=
  synthesizePremiseFromConcepts_no_protected _ _ protectedRoots _ {} 0 _ spec hSpec m hm

/-- Every synthesized premise bundle specification bundles at least 2 shared `Prop` premises
    across at least 2 member theorems. -/
theorem synthesizePremiseBundleSpecs_cardinalities
    (env : Lean.Environment)
    (targetModules : List Lean.Name)
    (cmds : List ShellSupport.ParsedCommand)
    (src : SourceBytes)
    (protectedRoots : List Lean.Name)
    (spec : ConceptBundleSpec)
    (hSpec : spec ∈ synthesizePremiseBundleSpecs env targetModules cmds src protectedRoots) :
    2 ≤ spec.fields.length ∧ 2 ≤ spec.members.length :=
  synthesizePremiseFromConcepts_cardinalities _ _ protectedRoots _ {} 0 _ spec hSpec

/-! ### Section 6: `InfoTree` Lifted-Projection Co-Rewriting (Snelting & Tip 2000) -/

/-- Target rewrite metadata for one lifted `Child.field` projection constant removed when
    `Child` is rewritten to `extends Parent`. -/
structure LiftedProjTarget where
  childStruct : Lean.Name
  parentProj  : Lean.Name
  fieldName   : NonEmptyText
  deriving Repr, BEq

/-- Collect lifted `Child.field` constant names and parent rewrite targets across all planned
    `extendsStruct` bundles. -/
def collectLiftedProjTargets (specs : List ConceptBundleSpec) (results : List BundleResult) :
    Std.HashMap Lean.Name LiftedProjTarget :=
  .ofList <| (specs.zip results).flatMap fun
    | (spec, .planned plan) =>
      spec.members.flatMap fun m =>
        match m.rewrite with
        | .extendsStruct _ _ _ =>
          spec.fields.map fun f =>
            (m.declName.str f.fieldName.raw,
              ⟨m.declName, plan.structName.str f.fieldName.raw, f.fieldName⟩)
        | _ => []
    | _ => []

section ProjCoRewrite

variable (targets : Std.HashMap Lean.Name LiftedProjTarget) (src : SourceBytes)

/-- Classify one `InfoTree` node against lifted projection targets: leaves dot-notation
    (`identProj`) and binders untouched, co-rewrites original `ident`/`explicit` references in
    term or `simp`/`dsimp`/`simp_all`/`unfold` tactic-list position, and fails closed on
    non-original macro spans or synthetic projection nodes. -/
def stepProjInfo (parentKind : Lean.SyntaxNodeKind) (info : Lean.Elab.Info)
    (acc : List RawSpanPatch) : Except String (List RawSpanPatch) := do
  let .ofTermInfo ti := info | return acc
  if ti.isBinder then return acc
  let .const nm _ := KernelEnv.peelMData ti.expr | return acc
  let some target := targets[nm]? | return acc
  let k := ti.stx.getKind
  if k == `Lean.Parser.Term.identProj || k == ``Lean.Parser.Term.paren ||
     k == ``Lean.Parser.Term.typeAscription ||
     (k == `ident && parentKind == ``Lean.Parser.Term.explicit) then
    return acc
  if k != `ident && k != ``Lean.Parser.Term.explicit then
    throw "synthetic lifted projection reference"
  if (ti.stx.getPos? true).isNone || (ti.stx.getTailPos? true).isNone then
    throw "non-original macro span for lifted projection"
  let some anchor := ShellSupport.mkExactAnchor? src ti.stx
    | throw "out-of-bounds lifted projection span"
  let txt :=
    if k == `ident && (parentKind == ``Lean.Parser.Tactic.simp ||
        parentKind == ``Lean.Parser.Tactic.simpAll ||
        parentKind == ``Lean.Parser.Tactic.dsimp ||
        parentKind == ``Lean.Parser.Tactic.unfold) then
      s!"_root_.{target.parentProj}"
    else
      s!"(fun x : _root_.{target.childStruct} => x.{target.fieldName.raw})"
  return ⟨anchor, ← SourceBytes.parse txt.toUTF8⟩ :: acc

mutual
private def collectProjRefsNode (parentKind : Lean.SyntaxNodeKind)
    (node : Lean.PersistentArrayNode Lean.Elab.InfoTree) (acc : List RawSpanPatch) :
    Except String (List RawSpanPatch) :=
  match node with
  | .node cs => cs.attach.foldlM (fun a ⟨c, _⟩ => collectProjRefsNode parentKind c a) acc
  | .leaf vs => vs.attach.foldlM (fun a ⟨t, _⟩ => collectProjRefsTree parentKind t a) acc
termination_by sizeOf node
decreasing_by all_goals (have := Array.sizeOf_lt_of_mem ‹_›; simp_wf; omega)

private def collectProjRefsTree (parentKind : Lean.SyntaxNodeKind) (tree : Lean.Elab.InfoTree)
    (acc : List RawSpanPatch) : Except String (List RawSpanPatch) :=
  match tree with
  | .context _ inner => collectProjRefsTree parentKind inner acc
  | .hole _ => .ok acc
  | .node info children => do
    let childParent :=
      match info with
      | .ofTacticInfo ti => ti.stx.getKind
      | .ofTermInfo ti => if ti.stx.getKind == `ident then parentKind else ti.stx.getKind
      | _ => parentKind
    let acc' ← collectProjRefsNode childParent children.root
      (← stepProjInfo targets src parentKind info acc)
    children.tail.attach.foldlM (fun a ⟨t, _⟩ => collectProjRefsTree childParent t a) acc'
termination_by sizeOf tree
decreasing_by
  all_goals
    (try cases children)
    (try have h := Array.sizeOf_lt_of_mem ‹_›; dsimp only at h)
    simp_wf; omega
end

/-- Structurally walk elaborated `InfoTree`s (zero string/regex scanning, zero fuel, zero
    `partial`) to plan verified `DisjointPatches` co-rewriting every explicit lifted `Child.field`
    reference while leaving dot-notation untouched and failing closed on non-original spans. -/
def planLiftedProjCoRewrites (trees : List Lean.Elab.InfoTree) : Except String DisjointPatches := do
  let ps ← trees.foldlM (fun a t => collectProjRefsTree targets src .anonymous t a) []
  DisjointPatches.fromList ps.eraseDups

variable (parentKind : Lean.SyntaxNodeKind) (ti : Lean.Elab.TermInfo) (acc : List RawSpanPatch)

/-- Dot-notation (`Lean.Parser.Term.identProj`) leaves the patch accumulator untouched. -/
theorem stepProjInfo_identProj_untouched (hProj : ti.stx.getKind = `Lean.Parser.Term.identProj) :
    stepProjInfo targets src parentKind (.ofTermInfo ti) acc = .ok acc := by
  simp only [stepProjInfo]
  split <;> try rfl
  split <;> try rfl
  split <;> try rfl
  simp [hProj]; rfl

/-- A non-original macro `ident` span referencing a lifted projection always fails closed. -/
theorem stepProjInfo_nonOriginal_blocks (nm : Lean.Name) (lvls : List Lean.Level)
    (tgt : LiftedProjTarget) (hNotBinder : ti.isBinder = false)
    (hExpr : KernelEnv.peelMData ti.expr = .const nm lvls) (hMem : targets[nm]? = some tgt)
    (hIdent : ti.stx.getKind = `ident) (hNotExp : parentKind ≠ ``Lean.Parser.Term.explicit)
    (hNonOrig : ti.stx.getPos? true = none) :
    ∃ err, stepProjInfo targets src parentKind (.ofTermInfo ti) acc = .error err := by
  simp only [stepProjInfo, hNotBinder, hExpr, hMem, hIdent, beq_false_of_ne hNotExp, hNonOrig]
  exact ⟨_, rfl⟩

end ProjCoRewrite

end AspergillusV2.Temper.Bundle
