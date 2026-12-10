import Lean
import AspergillusV2.Types.Values
import AspergillusV2.Types.NonEmpty
import AspergillusV2.Types.Domain
import AspergillusV2.TypeDoctrine

/-!
  Pure Lean 4 metaprogramming doctrine detector (`AspergillusV2.MetaDoctrine`).
  Detects the general architectural class of unhygienic string-spliced codegen over an elaborated
  `Lean.Environment`: declarations that transitively reach both a runtime string-to-`Syntax` parser
  API (`isStringParserApi`) and either an elaboration/codegen execution API (`isCodegenExecApi`)
  or an elaborator/macro declaration type (`isElabOrMacroTypeName`).

  - Zero `IO`, zero `Lean.Json`, zero `partial`, zero `sorry`, zero `unsafe`.
  - Zero raw primitives (`String`, `Nat`, `Bool`, `Option`) in any `structure` or `inductive` field.
  - Zero arbitrary fuel: call-graph traversal and type-alias unfolding terminate structurally on
    `constMap.size - visited.size` via `Std.HashSet` cardinality and `queue.length`.
  - Precision: pure file/syntax inspectors (such as `AspergillusV2.TypeDoctrine.checkProdSourceCommands`)
    that parse source text without elaborating or executing codegen produce zero false positives.
-/

namespace AspergillusV2.MetaDoctrine

open Lean
open AspergillusV2.Types
open AspergillusV2.Types.Values
open AspergillusV2.Types.Domain
open AspergillusV2.TypeDoctrine

/-! ### Section 1: Closed Domain Types (Zero Raw Primitives) -/

/-- Closed classification explaining why a declaration was flagged for unhygienic string-spliced
    codegen. -/
inductive StringSpliceReason where
  | dynamicParserInElaborator
  | stringConcatParserCall
  deriving Repr, BEq, DecidableEq

namespace StringSpliceReason

def describe : StringSpliceReason → String
  | .dynamicParserInElaborator => "dynamic string parser invoked in elaborator/macro codegen"
  | .stringConcatParserCall    => "dynamic string construction/formatting fed into parser and codegen"

end StringSpliceReason

/-- Closed finding record for a declaration that performs unhygienic string-spliced codegen
    (zero raw primitives). -/
structure StringSpliceFinding where
  declName           : NonEmptyText
  parserCallee       : NonEmptyText
  elabOrFormatCallee : NonEmptyText
  reason             : StringSpliceReason
  deriving Repr, BEq, DecidableEq

namespace StringSpliceFinding

def render (f : StringSpliceFinding) : String :=
  s!"{f.declName.raw}: unhygienic string-spliced codegen ({f.reason.describe}; parser='{f.parserCallee.raw}', elab/format='{f.elabOrFormatCallee.raw}')"

def toViolationWithTag (tag : TypeDoctrine.ViolationTag) (f : StringSpliceFinding) :
    TypeDoctrine.ViolationKind :=
  { tag    := tag
    target := f.declName
    detail := NonEmptyText.prependLiteral "unhygienic string-spliced codegen ("
      s!"{f.reason.describe}): reaches parser '{f.parserCallee.raw}' and '{f.elabOrFormatCallee.raw}' (use typed Lean quotation/Syntax APIs instead of string-spliced parsing)" }

end StringSpliceFinding

/-! ### Section 2: Structural Lean Meta API Predicates -/

/-- Runtime string-to-`Lean.Syntax` parser entrypoints in Lean's standard parser API. -/
def stringParserApiNames : List Name := [
  ``Lean.Parser.runParserCategory,
  `Lean.Parser.runParserCategory',
  ``Lean.Parser.parseCommand,
  ``Lean.Parser.mkInputContext,
  ``Lean.Parser.testParseModule,
  ``Lean.Parser.parseHeader,
  ``Lean.Parser.ParserFn.run
]

/-- Elaboration / codegen execution entrypoints in Lean's standard elaborator API. -/
def codegenExecApiNames : List Name := [
  ``Lean.Elab.Command.elabCommand,
  ``Lean.Elab.Command.elabCommandTopLevel,
  ``Lean.Elab.Command.elabDeclaration,
  ``Lean.Elab.Term.elabTerm,
  ``Lean.Elab.Term.elabTermAndSynthesize,
  ``Lean.Elab.Term.elabTermEnsuringType,
  ``Lean.Elab.Tactic.evalTactic,
  `Lean.Elab.elabCommand,
  ``Lean.Elab.process,
  ``Lean.Elab.runFrontend
]

/-- Metaprogramming elaborator / macro declaration types whose return value or effect injects
    elaborated Lean syntax. -/
def elabOrMacroTypeNames : List Name := [
  ``Lean.Elab.Command.CommandElab,
  ``Lean.Elab.Term.TermElab,
  ``Lean.Macro,
  ``Lean.MacroM,
  ``Lean.Elab.Tactic.Tactic
]

/-- Dynamic string construction, formatting, and syntax/expression reprinting APIs. -/
def dynamicStringApiNames : List Name := [
  ``String.append,
  ``HAppend.hAppend,
  ``String.join,
  ``String.intercalate,
  ``ToString.toString,
  ``Std.Format.pretty,
  ``Lean.Syntax.reprint,
  ``Lean.PrettyPrinter.ppExpr,
  ``Lean.PrettyPrinter.ppTerm,
  ``Lean.PrettyPrinter.ppCommand,
  ``Lean.PrettyPrinter.ppTactic
]

/-- True iff `n` is a Lean runtime string-parsing API entrypoint. -/
def isStringParserApi (n : Name) : Bool :=
  stringParserApiNames.contains n

/-- True iff `n` is a Lean elaboration / codegen execution API entrypoint. -/
def isCodegenExecApi (n : Name) : Bool :=
  codegenExecApiNames.contains n

/-- True iff `n` names a Lean metaprogramming elaborator or macro type. -/
def isElabOrMacroTypeName (n : Name) : Bool :=
  elabOrMacroTypeNames.contains n

/-- True iff `n` is a Lean dynamic string construction or pretty-printing/reprinting API. -/
def isDynamicStringApi (n : Name) : Bool :=
  dynamicStringApiNames.contains n

/-! ### Section 3: Auxiliary Declaration Filtering & Environment Helpers -/

private def userName (nm : Name) : Name :=
  match privateToUserName? nm with
  | some u => u
  | none => nm

private def nameToNonEmpty (fallbackPrefix : String) (nm : Name)
    (h : fallbackPrefix ≠ "" := by decide) : NonEmptyText :=
  match NonEmptyText.parse nm.toString with
  | .ok ne => ne
  | .error _ => NonEmptyText.prependLiteral fallbackPrefix nm.toString h

private def isNumberedAux (pre s : String) : Bool :=
  let rest := s.toList.drop pre.length
  s.startsWith pre && !rest.isEmpty && rest.all fun c => c.isDigit || c == '_'

private def compilerAuxExactComponents : List String :=
  ["eq_def", "injEq", "inj", "sizeOf_spec", "congr_simp", "induct", "fun_cases", "below", "ibelow",
   "brecOn", "binductionOn", "rec", "recOn", "casesOn", "noConfusion", "noConfusionType", "ctorIdx",
   "toCtorIdx", "ctorElim", "ctorElimType", "mutual", "unary", "redArg", "boxed"]

/-- True iff `c` is a compiler-generated helper name component. Preserves `_aux_*` top-level
    declarations emitted by Lean for `elab`/`elab_rules`/`macro`/`macro_rules` while filtering
    compiler-internal helpers (`_cstage*`, `_closed_*`, `_proof_*`, `_unsafe_rec`, `match_*`, etc.). -/
private def isInternalAuxComponent (c : String) : Bool :=
  (c.startsWith "_" && !c.startsWith "_aux_") ||
  c.endsWith "ctorIdx" ||
  isNumberedAux "eq_" c || isNumberedAux "proof_" c || isNumberedAux "match_" c ||
  isNumberedAux "sizeOf_" c || isNumberedAux "brecOn_" c || isNumberedAux "below_" c ||
  isNumberedAux "binductionOn_" c || isNumberedAux "ibelow_" c ||
  compilerAuxExactComponents.contains c

private def hasInternalAuxComponent : Name → Bool
  | .anonymous => false
  | .num _ _ => true
  | .str p s => isInternalAuxComponent s || hasInternalAuxComponent p

private def isMatchAuxDecl (env : Environment) (nm : Name) : Bool :=
  match env.getModuleIdxFor? nm with
  | some modIdx =>
    (Lean.Meta.Match.Extension.extension.getModuleEntries env modIdx).any (·.name == nm)
  | none => false

/-- Skip compiler-generated helper declarations (`._cstage*`, `.match_*`, `._proof_*`, `._unsafe_rec`,
    recursors, projections, matchers) so each real declaration produces at most one clean finding. -/
private def isCompilerInternalAux (env : Environment) (nm : Name) : Bool :=
  let u := userName nm
  u.hasMacroScopes ||
  hasInternalAuxComponent u ||
  env.isProjectionFn nm ||
  Lean.isAuxRecursor env nm ||
  isMatchAuxDecl env nm

private def envConstMap (env : Environment) : Std.HashMap Name ConstantInfo :=
  if env.constants.map₂.isEmpty then env.constants.map₁
  else env.constants.map₂.foldl (fun m n c => m.insert n c) env.constants.map₁

private def isSysrootModule (env : Environment) (sysrootModules : Std.HashSet Name) (nm : Name) : Bool :=
  match TypeDoctrine.moduleNameOf env nm with
  | some mn => sysrootModules.contains mn
  | none => false

/-! ### Section 4: Proved-Terminating `Std.HashSet` Cardinality Measure -/

/-- Inserting an unvisited constant `cur ∈ m` into `visited ⊆ m` strictly reduces the remaining
    unvisited constant cardinality `m.size - visited.size`. Eliminates arbitrary fuel. -/
private theorem hashSet_insert_measure_lt {m : Std.HashMap Name ConstantInfo}
    {visited : Std.HashSet Name} {cur : Name}
    (hsub : ∀ n ∈ visited, n ∈ m) (hmem : cur ∈ m) (hnot : cur ∉ visited) :
    m.size - (visited.insert cur).size < m.size - visited.size := by
  have hlen : ∀ (xs ys : List Name), xs.Nodup → (∀ x ∈ xs, x ∈ ys) → xs.length ≤ ys.length := by
    intro xs
    induction xs with
    | nil => intro _ _ _; exact Nat.zero_le _
    | cons x xs ih =>
      intro ys hnd hxy
      have hx : x ∈ ys := hxy x List.mem_cons_self
      have hnd' : xs.Nodup := (List.nodup_cons.mp hnd).2
      have hnotx : x ∉ xs := (List.nodup_cons.mp hnd).1
      have hsub' : ∀ z ∈ xs, z ∈ ys.erase x := fun z hz =>
        (List.mem_erase_of_ne (fun h => hnotx (by subst h; exact hz))).mpr
          (hxy z (List.mem_cons_of_mem _ hz))
      have hle := ih (ys.erase x) hnd' hsub'
      have herase : (ys.erase x).length + 1 = ys.length := by
        rw [List.length_erase_of_mem hx]
        have : 0 < ys.length := List.length_pos_of_mem hx
        omega
      simp only [List.length_cons]
      omega
  have hsubIns : ∀ n ∈ (visited.insert cur).toList, n ∈ m.keys := fun n hn => by
    have hn' : n ∈ visited.insert cur := Std.HashSet.mem_toList.mp hn
    rcases Std.HashSet.mem_insert.mp hn' with hbeq | hold
    · have heq : cur = n := beq_iff_eq.mp hbeq
      exact Std.HashMap.mem_keys.mpr (heq ▸ hmem)
    · exact Std.HashMap.mem_keys.mpr (hsub n hold)
  have hndIns : (visited.insert cur).toList.Nodup := by
    have hp := Std.HashSet.distinct_toList (m := visited.insert cur)
    exact hp.imp fun hne heq => by
      subst heq
      simp at hne
  have hle : (visited.insert cur).size ≤ m.size := by
    have h1 := hlen (visited.insert cur).toList m.keys hndIns hsubIns
    rw [Std.HashSet.length_toList, Std.HashMap.length_keys] at h1
    exact h1
  have hsize : (visited.insert cur).size = visited.size + 1 := by
    simp [Std.HashSet.size_insert, hnot]
  omega

/-! ### Section 5: Structural Elaborator/Macro Type Classification & Call-Graph Walk -/

/-- Closed optional constant name (replaces raw `Option Name` in pure records). -/
private inductive FoundName where
  | absent
  | found (name : Name)
  deriving Repr, BEq, DecidableEq

namespace FoundName

private def orElse : FoundName → FoundName → FoundName
  | .found n, _ => .found n
  | .absent, b  => b

private def isFound : FoundName → Bool
  | .found _ => true
  | .absent  => false

end FoundName

/-- Closed reachability summary collected for a single inspected declaration (zero raw primitives). -/
private structure ReachState where
  parserHit  : FoundName
  codegenHit : FoundName
  dynStrHit  : FoundName

private def ReachState.empty : ReachState :=
  { parserHit := .absent, codegenHit := .absent, dynStrHit := .absent }

private def ReachState.allFound (st : ReachState) : Bool :=
  st.parserHit.isFound && st.codegenHit.isFound && st.dynStrHit.isFound

private def ReachState.record (st : ReachState) (cur : Name) : ReachState :=
  { parserHit  := if isStringParserApi cur then st.parserHit.orElse (.found cur) else st.parserHit
    codegenHit := if isCodegenExecApi cur then st.codegenHit.orElse (.found cur) else st.codegenHit
    dynStrHit  := if isDynamicStringApi cur then st.dynStrHit.orElse (.found cur) else st.dynStrHit }

private def peelMData : Expr → Expr
  | .mdata _ inner => peelMData inner
  | e => e

private def returnTypeOf : Expr → Expr
  | .mdata _ inner => returnTypeOf inner
  | .forallE _ _ body _ => returnTypeOf body
  | e => e

/-- Unfold `.defnInfo` type aliases at the return-type head of `e` until reaching an
    elaborator/macro type constant (`isElabOrMacroTypeName`) or a non-alias head. Terminates
    structurally on `constMap.size - visited.size`. -/
private def elabOrMacroTypeGo (constMap : Std.HashMap Name ConstantInfo)
    (visited : Std.HashSet Name) (hsub : ∀ n ∈ visited, n ∈ constMap) (e : Expr) : FoundName :=
  let ret := peelMData (returnTypeOf e)
  match ret.getAppFn with
  | .const nm lvls =>
    if isElabOrMacroTypeName nm then .found nm
    else
      match hfind : constMap[nm]? with
      | some (.defnInfo dv) =>
        if hseen : visited.contains nm then .absent
        else
          have _hnot : nm ∉ visited := fun h => hseen (Std.HashSet.contains_iff_mem.mpr h)
          have hmem : nm ∈ constMap := (Std.HashMap.getElem?_eq_some_iff.mp hfind).1
          have hsub' : ∀ n ∈ visited.insert nm, n ∈ constMap := fun n hn =>
            match Std.HashSet.mem_insert.mp hn with
            | .inl hbeq => (beq_iff_eq.mp hbeq) ▸ hmem
            | .inr hold => hsub n hold
          let body := dv.value.instantiateLevelParams dv.levelParams lvls
          let reduced := ret.getAppArgs.foldl (init := body) fun fn arg =>
            match peelMData fn with
            | .lam _ _ b _ => b.instantiate1 arg
            | other => .app other arg
          elabOrMacroTypeGo constMap (visited.insert nm) hsub' reduced
      | _ => .absent
  | _ => .absent
termination_by constMap.size - visited.size
decreasing_by
  simp_wf
  exact hashSet_insert_measure_lt hsub ‹_› ‹_›

private def elabOrMacroTypeOf (constMap : Std.HashMap Name ConstantInfo) (ty : Expr) : FoundName :=
  elabOrMacroTypeGo constMap {} (fun _ h => by simp at h) ty

/-- Direct computational callees of `cur` from its body (plus `@[implemented_by]` and compiler
    `._unsafe_rec` bodies so recursive `partial def` elaborators are walked accurately). -/
private def bodyCallees (env : Environment) (constMap : Std.HashMap Name ConstantInfo)
    (cur : Name) (ci : ConstantInfo) : List Name :=
  let direct : List Name :=
    match ci with
    | .defnInfo dv => dv.value.getUsedConstantsAsSet.foldl (init := []) fun acc c => c :: acc
    | .opaqueInfo ov => ov.value.getUsedConstantsAsSet.foldl (init := []) fun acc c => c :: acc
    | _ => []
  let withImpl :=
    match Lean.Compiler.getImplementedBy? env cur with
    | some impl => impl :: direct
    | none => direct
  let unsafeRec := Name.str cur "_unsafe_rec"
  if constMap.contains unsafeRec then unsafeRec :: withImpl else withImpl

/-- Visit-once transitive call-graph walk over `constMap`, stopping expansion at verified
    `sysrootModules` boundaries and matched Lean API entrypoints. Terminates structurally on
    `(constMap.size - visited.size, queue.length)` with zero arbitrary fuel and zero `partial`. -/
private def walkReachGo (env : Environment) (constMap : Std.HashMap Name ConstantInfo)
    (sysrootModules : Std.HashSet Name)
    (visited : Std.HashSet Name) (hsub : ∀ n ∈ visited, n ∈ constMap)
    (st : ReachState) (queue : List Name) : ReachState :=
  if st.allFound then st
  else
    match queue with
    | [] => st
    | cur :: rest =>
      let st1 := st.record cur
      if st1.allFound then st1
      else if hseen : visited.contains cur then
        walkReachGo env constMap sysrootModules visited hsub st1 rest
      else
        match hfind : constMap[cur]? with
        | none =>
          walkReachGo env constMap sysrootModules visited hsub st1 rest
        | some ci =>
          have _hnot : cur ∉ visited := fun h => hseen (Std.HashSet.contains_iff_mem.mpr h)
          have hmem : cur ∈ constMap := (Std.HashMap.getElem?_eq_some_iff.mp hfind).1
          have hsub' : ∀ n ∈ visited.insert cur, n ∈ constMap := fun n hn =>
            match Std.HashSet.mem_insert.mp hn with
            | .inl hbeq => (beq_iff_eq.mp hbeq) ▸ hmem
            | .inr hold => hsub n hold
          let stopHere :=
            isSysrootModule env sysrootModules cur ||
            isStringParserApi cur ||
            isCodegenExecApi cur ||
            isDynamicStringApi cur
          let nextQueue :=
            if stopHere then rest
            else bodyCallees env constMap cur ci ++ rest
          walkReachGo env constMap sysrootModules (visited.insert cur) hsub' st1 nextQueue
termination_by (constMap.size - visited.size, queue.length)
decreasing_by
  all_goals simp_wf
  all_goals first
    | exact Prod.Lex.left _ _ (hashSet_insert_measure_lt hsub ‹_› ‹_›)
    | exact Prod.Lex.right _ (by simp)

private def inspectDeclaration (env : Environment) (constMap : Std.HashMap Name ConstantInfo)
    (sysrootModules : Std.HashSet Name) (nm : Name) (ci : ConstantInfo) : Option StringSpliceFinding :=
  let ⟨visited0, hsub0⟩ : { v : Std.HashSet Name // ∀ n ∈ v, n ∈ constMap } :=
    match hfind : constMap[nm]? with
    | some _ =>
      have hmem : nm ∈ constMap := (Std.HashMap.getElem?_eq_some_iff.mp hfind).1
      ⟨({} : Std.HashSet Name).insert nm, fun n hn =>
        match Std.HashSet.mem_insert.mp hn with
        | .inl hbeq => (beq_iff_eq.mp hbeq) ▸ hmem
        | .inr hold => False.elim (by simp at hold)⟩
    | none => ⟨{}, fun _ h => False.elim (by simp at h)⟩
  let seeds := bodyCallees env constMap nm ci
  let st := walkReachGo env constMap sysrootModules visited0 hsub0 ReachState.empty seeds
  match st.parserHit with
  | .absent => none
  | .found parserNm =>
    let elabTypeHit := elabOrMacroTypeOf constMap ci.type
    match st.codegenHit, elabTypeHit with
    | .found codegenNm, _ =>
      let reason : StringSpliceReason :=
        if st.dynStrHit.isFound then .stringConcatParserCall
        else .dynamicParserInElaborator
      some {
        declName           := nameToNonEmpty "<decl>:" (userName nm)
        parserCallee       := nameToNonEmpty "<parser>:" parserNm
        elabOrFormatCallee := nameToNonEmpty "<elab>:" codegenNm
        reason             := reason
      }
    | .absent, .found elabTyNm =>
      let (reason, secondCallee) : StringSpliceReason × Name :=
        match st.dynStrHit with
        | .found fmtNm => (.stringConcatParserCall, fmtNm)
        | .absent      => (.dynamicParserInElaborator, elabTyNm)
      some {
        declName           := nameToNonEmpty "<decl>:" (userName nm)
        parserCallee       := nameToNonEmpty "<parser>:" parserNm
        elabOrFormatCallee := nameToNonEmpty "<elab>:" secondCallee
        reason             := reason
      }
    | .absent, .absent => none

private def findingLess (a b : StringSpliceFinding) : Bool :=
  a.declName.raw < b.declName.raw ||
  (a.declName.raw == b.declName.raw && a.parserCallee.raw < b.parserCallee.raw)

/-- Inspect all non-auxiliary computational declarations in `targetModules` within `env` and return
    a deterministically sorted list of declarations that transitively reach both a runtime
    string-parsing API (`isStringParserApi`) and either an elaboration/codegen execution API
    (`isCodegenExecApi`) or an elaborator/macro declaration type (`isElabOrMacroTypeName`). -/
def checkStringSplicedCodegen (env : Environment) (sysrootModules : Std.HashSet Name)
    (targetModules : List NonEmptyText) : List StringSpliceFinding :=
  if targetModules.isEmpty then []
  else
    let constMap := envConstMap env
    let targetSet : Std.HashSet String := targetModules.foldl (fun s m => s.insert m.raw) {}
    let findings := TypeDoctrine.foldConstants env ([] : List StringSpliceFinding) fun acc nm ci =>
      match ci with
      | .defnInfo _ | .opaqueInfo _ =>
        match TypeDoctrine.moduleNameOf env nm with
        | some mn =>
          if targetSet.contains mn.toString && !isCompilerInternalAux env nm then
            match inspectDeclaration env constMap sysrootModules nm ci with
            | some f => f :: acc
            | none => acc
          else acc
        | none => acc
      | _ => acc
    (findings.toArray.qsort findingLess).toList

/-! ### Section 6: Kernel-Checked Properties -/

@[simp] theorem checkStringSplicedCodegen_nil (env : Environment)
    (sysrootModules : Std.HashSet Name) :
    checkStringSplicedCodegen env sysrootModules [] = [] := rfl

@[simp] theorem isStringParserApi_runParserCategory :
    isStringParserApi ``Lean.Parser.runParserCategory = true := rfl

@[simp] theorem isStringParserApi_parseCommand :
    isStringParserApi ``Lean.Parser.parseCommand = true := rfl

@[simp] theorem isCodegenExecApi_elabCommand :
    isCodegenExecApi ``Lean.Elab.Command.elabCommand = true := rfl

@[simp] theorem isCodegenExecApi_elabTerm :
    isCodegenExecApi ``Lean.Elab.Term.elabTerm = true := rfl

@[simp] theorem isElabOrMacroTypeName_commandElab :
    isElabOrMacroTypeName ``Lean.Elab.Command.CommandElab = true := rfl

@[simp] theorem isElabOrMacroTypeName_macro :
    isElabOrMacroTypeName ``Lean.Macro = true := rfl

@[simp] theorem isDynamicStringApi_stringAppend :
    isDynamicStringApi ``String.append = true := rfl

@[simp] theorem toViolationWithTag_tag (tag : TypeDoctrine.ViolationTag) (f : StringSpliceFinding) :
    (f.toViolationWithTag tag).tag = tag := rfl

@[simp] theorem toViolationWithTag_target (tag : TypeDoctrine.ViolationTag) (f : StringSpliceFinding) :
    (f.toViolationWithTag tag).target = f.declName := rfl

theorem stringParserApi_disjoint_codegenExecApi :
    ∀ n ∈ stringParserApiNames, isCodegenExecApi n = false := by
  decide

theorem stringParserApi_disjoint_dynamicStringApi :
    ∀ n ∈ stringParserApiNames, isDynamicStringApi n = false := by
  decide

theorem codegenExecApi_disjoint_dynamicStringApi :
    ∀ n ∈ codegenExecApiNames, isDynamicStringApi n = false := by
  decide

end AspergillusV2.MetaDoctrine
