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

/-- How a concept member declaration's replacement source is rendered once `Temper.Naming`
    resolves the bundled structure name (zero magic placeholder tokens). -/
inductive MemberRewrite where
  | verbatim (src : NonEmptyText)
  | extendsStruct
      (headerPrefix : NonEmptyText)
      (extraFields  : List NonEmptyText)
      (derivingTail : List NonEmptyText)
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

/-- Render the bundled `structure` declaration for `structName`, `fields`, and optional
    `derivingClasses`. -/
def renderStructureDecl (structName : Lean.Name) (fields : List BundledFieldSpec)
    (derivingClasses : List NonEmptyText := []) : NonEmptyText :=
  let sn := shortStructName structName
  let fieldLines := fields.map fun f => s!"  {f.fieldName.raw} : {f.fieldTypeSrc.raw}"
  let derivingLine :=
    if derivingClasses.isEmpty then []
    else [s!"  deriving {String.intercalate ", " (derivingClasses.map (·.raw))}"]
  let body := String.intercalate "\n" (fieldLines ++ derivingLine)
  NonEmptyText.ofOr "structure Bundle where" s!"structure {sn} where\n{body}\n"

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

/-- Render `@[simp]` constructor-projection lemmas and an `@[ext]` extensionality lemma for
    the bundled `structure`. -/
def renderSimpLemmas (structName : Lean.Name) (fields : List BundledFieldSpec) : List NonEmptyText :=
  let sn := shortStructName structName
  let binders := String.intercalate " " (fields.map fun f => s!"({f.fieldName.raw} : {f.fieldTypeSrc.raw})")
  let args := String.intercalate " " (fields.map fun f => f.fieldName.raw)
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
        .defineNew (renderStructureDecl nm spec.fields spec.derivingClasses)
          (renderSimpLemmas nm spec.fields)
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

/-- Fast pre-loaded detector returning modules that have at least one unprotected `Fca`
    `structure` concept bundle candidate (`≥ 2` shared fields across `≥ 2` unprotected simple
    unparametrized single-constructor non-`Prop` structures). Used by `moduleNeedsTemperPass` so
    modules with repeated sibling `structure`s are never fast-path skipped. -/
def detectBundleCandidateModules (env : Lean.Environment)
    (targetModules : List NonEmptyText) (protectedRoots : List Lean.Name := []) :
    Std.HashSet String :=
  let protSet : Std.HashSet String :=
    protectedRoots.foldl (fun s n => s.insert n.toString) {}
  targetModules.foldl (init := ({} : Std.HashSet String)) fun acc modNe =>
    let simpleCount := countSimpleStructsInModule env modNe.raw protSet
    if simpleCount < 2 then acc
    else
      let sctx := Fca.buildStructFieldContext env [modNe]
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
  let constMap := KernelEnv.envConstMap env
  let targetModSet : Std.HashSet String := targetModules.foldl (fun s m => s.insert m.raw) {}
  let localModSet : Std.HashSet String := allLocalModules.foldl (fun s m => s.insert m.raw) {}
  let ctorOrElimParent? (dep : Lean.Name) : Option Lean.Name :=
    match dep with
    | .str parent s =>
      if s == "mk" || s == "rec" || s == "recOn" || s == "casesOn" || s == "ndrec" || s == "ndrecOn" then
        match constMap[parent]? with
        | some (.inductInfo iv) =>
          if iv.ctors.length == 1 then some parent else none
        | _ => none
      else none
    | _ => none
  let found : Std.HashSet Lean.Name :=
    KernelEnv.foldConstants env {} fun acc nm ci =>
      match KernelEnv.moduleNameOf env nm with
      | none => acc
      | some callerMod =>
        if !localModSet.contains callerMod.toString then acc
        else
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

end AspergillusV2.Temper.Bundle
