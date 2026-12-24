import Lean
import AspergillusV2.Types.Values
import AspergillusV2.KernelEnv
import AspergillusV2.TypeDoctrine

/-!
  Pure software-proof quality detectors (`AspergillusV2.ProofQuality`, `docs/writing-proofs.md`).
  Every detector inspects the elaborated `Lean.Environment` (`ConstantInfo`, `Expr`) of the selected
  pure modules; there is no source-text matching. Violations are `TypeDoctrine.ViolationKind` values
  tagged with the proof-quality constructors of the single authoritative `TypeDoctrine.ViolationTag`.

  The `Environment` handed to `checkProofQuality` may be imported with `loadExts := false`
  (that is how `aspergillus check` imports it): `getState` of every extension is then empty, so
  no detector reads one. Extension data comes from the `.olean` module entries instead
  (`PersistentEnvExtension.getModuleEntries`), which `loadExts := false` keeps:
  - matchers: `Match.Extension.extension` entries of the declaring module; `casesOn` by name;
  - `@[simp]`/`@[grind]` API: `simpExtension`/`grindExt` entries of the module that declares the theorem.
  Only declarations of *imported* modules are inspected (module membership comes from
  `Environment.getModuleIdxFor?`).

  Compiler-generated auxiliary declarations (`eq_N`, `proof_N`, `match_N`, `_unsafe_rec`, `_sunfold`,
  `_unary`, `_mutual`, `_cstage*`, `_closed_*`, `_boxed`, `_redArg`, derive-handler helpers, private-name
  prefixes, hygienic names) are never inspected, so Lean's own equation compiler cannot trigger a rule.

  Every traversal over `Expr` is structural recursion on the term: no fuel, no `partial`.
-/

namespace AspergillusV2.ProofQuality

open Lean
open AspergillusV2.Types.Values
open AspergillusV2.KernelEnv
open AspergillusV2.TypeDoctrine

/-! ### Naming, module attribution, and auxiliary-declaration filtering -/

private def mkViolation (tag : ViolationTag) (nm : Name) (detail : String) : ViolationKind :=
  mkViol tag (userName nm).toString detail

private def mkAliasViolation (nm : Name) (detail : String) : ViolationKind :=
  ViolationKind.aliasHypothesis
    (NonEmptyText.ofOr "<target>:" (userName nm).toString)
    (NonEmptyText.ofOr "violation: " detail)

/-- Shared declaration identity header (name and defining module). -/
private structure DeclHeader where
  name   : Name
  module : Name

/-- One inspected declaration together with its defining module. -/
private structure Candidate extends DeclHeader where
  info : ConstantInfo

/-! ### Structural `Expr` helpers -/

private def appArgsOf (nm : Name) (e : Expr) : Option (List Expr) :=
  match e.getAppFn with
  | .const c _ => if c == nm then some e.getAppArgs.toList else none
  | _ => none

private def isConstNamed (nm : Name) : Expr → Bool
  | .const c _ => c == nm
  | .mdata _ b => isConstNamed nm b
  | _ => false

private def isRawScalarType (e : Expr) : Bool :=
  match e with
  | .const nm _ =>
    nm == ``Nat || nm == ``String || nm == ``Int || nm == ``Char || nm == ``UInt8 ||
    nm == ``UInt16 || nm == ``UInt32 || nm == ``UInt64 || nm == ``USize
  | _ => false

/-- The condition is `x = lit` / `x == lit` / `decide (x = lit)` over a raw scalar carrier. -/
private def isRawScalarTest : Expr → Bool
  | .mdata _ b => isRawScalarTest b
  -- `BEq.beq α inst a b`, `bne α inst a b`
  | .app (.app (.app (.app (.const nm _) t) _) _) _ =>
    (nm == ``BEq.beq || nm == ``bne) && isRawScalarType t
  -- `Eq α a b`, `Ne α a b`
  | .app (.app (.app (.const nm _) t) a) _ =>
    if nm == ``Eq then isRawScalarType t || (isConstNamed ``Bool t && isRawScalarTest a)
    else nm == ``Ne && isRawScalarType t
  -- `Decidable.decide p inst`
  | .app (.app (.const nm _) p) _ => nm == ``Decidable.decide && isRawScalarTest p
  -- `Not p`
  | .app (.const nm _) p => nm == ``Not && isRawScalarTest p
  | _ => false

/-- Length of the `else`-spine of `ite`/`dite`/`cond` nodes whose conditions test raw scalars. -/
private def scalarChainDepth : Expr → Nat
  | .mdata _ b => scalarChainDepth b
  | .lam _ _ b _ => scalarChainDepth b
  -- `ite α c inst t e`, `dite α c inst t e`
  | .app (.app (.app (.app (.app (.const nm _) _) c) _) _) el =>
    if (nm == ``ite || nm == ``dite) && isRawScalarTest c then 1 + scalarChainDepth el else 0
  -- `cond α c t e`
  | .app (.app (.app (.app (.const nm _) _) c) _) el =>
    if nm == ``cond && isRawScalarTest c then 1 + scalarChainDepth el else 0
  | _ => 0

/-- Number of nested `And` nodes along the right spine if the spine ends in `True`. -/
private def trueTerminatedAnds : Expr → Option Nat
  | .mdata _ b => trueTerminatedAnds b
  | .app (.app (.const nm _) _) b =>
    if nm == ``And then (trueTerminatedAnds b).map (· + 1) else none
  | .const nm _ => if nm == ``True then some 0 else none
  | _ => none

private def isSplitConst (nm : Name) : Bool :=
  nm == ``ite || nm == ``dite || nm == ``cond || nm == ``Decidable.byCases || nm == ``Classical.byCases ||
  nm == ``Or.elim || nm == ``Or.casesOn || nm == ``Or.rec

private def countSplitsGo (e : Expr) (memo : Std.HashMap Expr Nat) :
    Nat × Std.HashMap Expr Nat :=
  match memo[e]? with
  | some c => (c, memo)
  | none =>
    let (c, m') :=
      match e with
      | .const nm _ => (if isSplitConst nm then 1 else 0, memo)
      | .app f a =>
        let (cf, m1) := countSplitsGo f memo
        if cf ≥ 3 then (3, m1)
        else
          let (ca, m2) := countSplitsGo a m1
          (Nat.min 3 (cf + ca), m2)
      | .lam _ d b _ | .forallE _ d b _ =>
        let (cd, m1) := countSplitsGo d memo
        if cd ≥ 3 then (3, m1)
        else
          let (cb, m2) := countSplitsGo b m1
          (Nat.min 3 (cd + cb), m2)
      | .letE _ t v b _ =>
        let (ct, m1) := countSplitsGo t memo
        if ct ≥ 3 then (3, m1)
        else
          let (cv, m2) := countSplitsGo v m1
          if ct + cv ≥ 3 then (3, m2)
          else
            let (cb, m3) := countSplitsGo b m2
            (Nat.min 3 (ct + cv + cb), m3)
      | .mdata _ b | .proj _ _ b => countSplitsGo b memo
      | _ => (0, memo)
    (c, m'.insert e c)

private def countSplits (e : Expr) : Nat :=
  (countSplitsGo e {}).1

private def appNodesGo (e : Expr) (st : List Expr × Std.HashSet Expr) :
    List Expr × Std.HashSet Expr :=
  if st.2.contains e then st
  else
    let seen := st.2.insert e
    match e with
    | .app f a => appNodesGo a (appNodesGo f (e :: st.1, seen))
    | .lam _ d b _ => appNodesGo b (appNodesGo d (st.1, seen))
    | .forallE _ d b _ => appNodesGo b (appNodesGo d (st.1, seen))
    | .letE _ t v b _ => appNodesGo b (appNodesGo v (appNodesGo t (st.1, seen)))
    | .mdata _ b => appNodesGo b (st.1, seen)
    | .proj _ _ b => appNodesGo b (st.1, seen)
    | _ => (st.1, seen)

/-- Every distinct application node of `e` (DAG-memoized, partial applications included). -/
private def appNodes (e : Expr) : List Expr :=
  (appNodesGo e ([], {})).1.reverse

/-! ### Class 1: `reexportWrapperTheorem` (`docs/writing-proofs.md` §3.3) -/

/-- Peel proof-term wrappers that restate their argument unchanged: `have h := p; h`, `id p`,
    `Eq.mp rfl p`, `(p.symm).symm`. Every result is a subterm of the input (structural recursion). -/
def peelProofWrappers : Expr → Expr
  | .mdata _ b => peelProofWrappers b
  | .letE _ _ v (.bvar 0) _ => peelProofWrappers v
  | e@(.app (.app (.const nm _) _) x) => if nm == ``id then peelProofWrappers x else e
  | e@(.app (.app (.app (.app (.const nm _) _) _) h) x) =>
    if nm == ``Eq.mp && (h.getAppFn.isConstOf ``rfl || h.getAppFn.isConstOf ``Eq.refl) then
      peelProofWrappers x
    else if nm == ``letFun then
      match x with
      | .lam _ _ (.bvar 0) _ => peelProofWrappers h
      | _ => e
    else if nm == ``Eq.symm then
      match x with
      | .app (.app (.app (.app (.const nm2 _) _) _) _) y =>
        if nm2 == ``Eq.symm then peelProofWrappers y else e
      | _ => e
    else e
  | e => e

private def reexportViolations (env : Environment) (d : Candidate) : List ViolationKind :=
  match d.info with
  | .thmInfo tv =>
    match (peelProofWrappers (stripLams tv.value)).getAppFn with
    | .const c _ =>
      -- `True.intro`/`trivial` prove the unit proposition: restating `True` is not a re-export.
      if c == d.name || isStructuralAuxDecl env c || c == ``True.intro || c == ``trivial then []
      else
        match env.find? c with
        | some (.thmInfo other) =>
          if other.type.eqv tv.type then
            [mkViolation .reexportWrapperTheorem d.name
              s!"proof is a direct application of theorem '{c}' of the identical statement"]
          else []
        | _ => []
    | _ => []
  | _ => []

/-! ### Class 2: `trivialCasesRflRestatement` (`docs/writing-proofs.md` §3.3) -/

/-- `rfl`, `Eq.refl`, or an `Exists.intro`/`And.intro`/`Prod.mk` whose proof components are trivial,
    possibly transported along `Eq.ndrec`. -/
private def isTrivialReflProof : Expr → Bool
  | .lam _ _ b _ => isTrivialReflProof b
  | .mdata _ b => isTrivialReflProof b
  | e@(.app f a) =>
    match e.getAppFn with
    | .const nm _ =>
      if nm == ``rfl || nm == ``Eq.refl then true
      else if nm == ``Exists.intro || nm == ``Or.inl || nm == ``Or.inr then isTrivialReflProof a
      else if nm == ``Eq.ndrec || nm == ``Eq.rec then
        -- `cases` on an indexed discriminant transports the branch proof along `Eq.ndrec`.
        match f with
        | .app (.app _ m) _ => isTrivialReflProof m
        | _ => false
      else if nm == ``And.intro || nm == ``Prod.mk || nm == ``PProd.mk then
        match f with
        | .app _ x => isTrivialReflProof x && isTrivialReflProof a
        | _ => false
      else false
    | _ => false
  | _ => false

/-- Alternatives of a `casesOn` or matcher application (empty when `e` is neither). -/
private def eliminationAlternatives (env : Environment) (e : Expr) : List Expr :=
  let args := e.getAppArgs.toList
  match e.getAppFn with
  | .const nm _ =>
    match matcherInfoOf env nm with
    | some info =>
      (args.drop (info.numParams + 1 + info.numDiscrs)).take info.numAlts
    | none =>
      if isCasesOnRecursor env nm || lastNameComponent nm == "casesOn" || lastNameComponent nm == "casesAuxOn" then
        match env.find? nm.getPrefix with
        | some (.inductInfo iv) =>
          (args.drop (iv.numParams + 1 + iv.numIndices + 1)).take iv.ctors.length
        | _ => []
      else []
  | _ => []

private def trivialCasesViolations (env : Environment) (d : Candidate) : List ViolationKind :=
  match d.info with
  | .thmInfo tv =>
    let alts := eliminationAlternatives env (stripLams tv.value)
    if alts.length ≥ 2 && alts.all isTrivialReflProof then
      [mkViolation .trivialCasesRflRestatement d.name
        s!"proof is a single case split whose {alts.length} branches are all `rfl`-style"]
    else []
  | _ => []

/-! ### Class 3: `echoingOrHardcodedNegationHyp` (`docs/writing-proofs.md` §3.1–3.2) -/

private def isLiteralExpr (env : Environment) : Expr → Bool
  | .lit _ => true
  | .mdata _ b => isLiteralExpr env b
  | e =>
    match e.getAppFn with
    | .const nm _ =>
      if nm == ``OfNat.ofNat then
        match e.getAppArgs.toList with
        | [_, .lit _, _] => true
        | _ => false
      else if nm == ``Char.ofNat then true
      else
        match env.find? nm with
        | some (.ctorInfo cv) => cv.numFields == 0
        | _ => false
    | _ => false

/-- Telescope of a theorem statement: hypotheses with their depth, plus the conclusion and its depth. -/
private def statementTelescope : Nat → List (Nat × Expr) → Expr → List (Nat × Expr) × Nat × Expr
  | k, acc, .forallE _ d b _ => statementTelescope (k + 1) ((k, d) :: acc) b
  | k, acc, .mdata _ b => statementTelescope k acc b
  | k, acc, e => (acc.reverse, k, e)

/-- Absolute binder index `v` when the hypothesis (at depth `k`) is `v ≠ literal` or `literal ≠ v`. -/
private def negatedLiteralVar (env : Environment) (k : Nat) (h : Expr) : Option Nat :=
  let sides : Option (Expr × Expr) :=
    match appArgsOf ``Ne h with
    | some [_, a, b] => some (a, b)
    | _ =>
      match appArgsOf ``Not h with
      | some [inner] =>
        match appArgsOf ``Eq inner with
        | some [_, a, b] => some (a, b)
        | _ => none
      | _ => none
  match sides with
  | some (.bvar i, b) => if i < k && isLiteralExpr env b then some (k - 1 - i) else none
  | some (a, .bvar i) => if i < k && isLiteralExpr env a then some (k - 1 - i) else none
  | _ => none

private def hasRepeatedVar (vars : List Nat) : Bool :=
  vars.any fun v => (vars.filter (· == v)).length ≥ 3

/-- Strip `¬`, `= true`/`= false`, and `decide` so `p`, `¬p`, `p = false`, `decide p` compare equal. -/
private def conditionCore : Expr → Expr
  | e@(.app (.app (.app (.const nm _) t) a) b) =>
    if nm == ``Eq && isConstNamed ``Bool t && (isConstNamed ``Bool.true b || isConstNamed ``Bool.false b)
    then conditionCore a else e
  | e@(.app (.app (.const nm _) p) _) => if nm == ``Decidable.decide then conditionCore p else e
  | e@(.app (.const nm _) p) => if nm == ``Not then conditionCore p else e
  | e => e

/-- `c` seen from `depth` binders down, when it does not mention any of them. -/
private def conditionOutsideBinders (depth : Nat) (c : Expr) : List Expr :=
  if (List.range depth).any c.hasLooseBVar then [] else [c.lowerLooseBVars depth depth]

/-- Every `ite`/`dite`/`cond` condition reachable through the branches of `e`; `depth` counts the
    binders entered so far (the `dite` branch lambdas). -/
private def branchConditions (depth : Nat) : Expr → List Expr
  | .mdata _ b => branchConditions depth b
  | .lam _ _ b _ => branchConditions (depth + 1) b
  | .app (.app (.app (.app (.app (.const nm _) _) c) _) t) el =>
    if nm == ``ite || nm == ``dite then
      conditionOutsideBinders depth c ++ branchConditions depth t ++ branchConditions depth el
    else []
  | .app (.app (.app (.app (.const nm _) _) c) t) el =>
    if nm == ``cond then
      conditionOutsideBinders depth c ++ branchConditions depth t ++ branchConditions depth el
    else []
  | _ => []

/-- Conditions of the functions applied in `concl`, instantiated with the actual arguments. -/
private def appliedFunctionConditions (env : Environment) (concl : Expr) : List Expr :=
  (appNodes concl).flatMap fun app =>
    match app.getAppFn with
    | .const c lvls =>
      if isStructuralAuxDecl env c then []
      else
        match env.find? c with
        | some (.defnInfo dv) =>
          let body := (dv.value.instantiateLevelParams dv.levelParams lvls).beta app.getAppArgs
          branchConditions 0 body
        | _ => []
    | _ => []

private def echoesCondition (conds : List Expr) (hyp : Expr) : Bool :=
  let core := conditionCore hyp
  core.isApp && conds.any fun c => (conditionCore c).eqv core

private def negationViolations (env : Environment) (d : Candidate) : List ViolationKind :=
  match d.info with
  | .thmInfo tv =>
    let (hyps, depth, concl) := statementTelescope 0 [] tv.type
    let vars := hyps.filterMap fun (k, h) => negatedLiteralVar env k h
    let hardcoded :=
      if hasRepeatedVar vars then
        [mkViolation .echoingOrHardcodedNegationHyp d.name
          "three or more `x ≠ literal` hypotheses on one variable (quantify over the closed source of truth)"]
      else []
    let conds := appliedFunctionConditions env concl
    let echoing :=
      if conds.isEmpty then []
      else
        let echoed := hyps.any fun (k, h) => echoesCondition conds (h.liftLooseBVars 0 (depth - k))
        if echoed then
          [mkViolation .echoingOrHardcodedNegationHyp d.name
            "hypothesis restates an `if` condition of the function in the conclusion"]
        else []
    hardcoded ++ echoing
  | _ => []

/-! ### Class 5: `rawScalarIfChain` (`docs/writing-proofs.md` §1.3) -/

private def isInstanceName (nm : Name) : Bool :=
  (lastNameComponent (userName nm)).startsWith "inst"

/-- The value of `dv` plus the values of its compiler-generated recursion helpers (`name._f`,
    `name._unary`, ...), where structural and well-founded recursion keep the user-written body. -/
private def definitionBodies (env : Environment) (nm : Name) (dv : DefinitionVal) : List Expr :=
  dv.value :: (dv.value.getUsedConstants.toList.filterMap fun c =>
    if c.getPrefix == nm && isStructuralAuxDecl env c then
      match env.find? c with
      | some (.defnInfo hv) => if hv.safety == .safe then some hv.value else none
      | _ => none
    else none)

private def scalarChainViolations (env : Environment) (d : Candidate) : List ViolationKind :=
  match d.info with
  | .defnInfo dv =>
    if isInstanceName d.name then []
    else
      match (definitionBodies env d.name dv).findSome? (·.find? (fun s => scalarChainDepth s ≥ 3)) with
      | some _ =>
        [mkViolation .rawScalarIfChain d.name
          "`if`/`else if` chain of depth ≥ 3 over a raw scalar (dispatch on a closed inductive instead)"]
      | none => []
  | _ => []

/-! ### Class 6: `anonymousNestedConjProp` (`docs/writing-proofs.md` §1.4) -/

private def isRecursorConst (nm : Name) : Bool :=
  let l := lastNameComponent nm
  l == "brecOn" || l == "binductionOn" || l == "rec" || nm == ``WellFounded.fix

private def conjViolations (env : Environment) (d : Candidate) : List ViolationKind :=
  match d.info with
  | .defnInfo dv =>
    let isProp := match returnTypeOf dv.type with
      | .sort .zero => true
      | _ => false
    let bodies := definitionBodies env d.name dv
    let recursive := bodies.any fun b => b.getUsedConstants.any isRecursorConst
    let chained := bodies.any fun b => (b.find? fun s =>
      match trueTerminatedAnds s with
      | some k => k ≥ 2
      | none => false).isSome
    if isProp && recursive && chained then
      [mkViolation .anonymousNestedConjProp d.name
        "recursive `Prop` definition built from an anonymous `A ∧ (B ∧ True)` chain (use a `Decidable` predicate)"]
    else []
  | _ => []

/-! ### Class 7: `manualBitBlastOrMissingSimpApi` (`docs/writing-proofs.md` §1.1, §2, §5) -/

private def bitBlastLemmas : List Name :=
  [`Nat.eq_of_testBit_eq, `BitVec.eq_of_getLsbD_eq, `BitVec.eq_of_getElem_eq]

private def bitBlastViolations (d : Candidate) : List ViolationKind :=
  match d.info with
  | .thmInfo tv =>
    let usesBitBlast := tv.value.getUsedConstants.any (bitBlastLemmas.contains ·)
    if !usesBitBlast then []
    else
      let splits := countSplits tv.value
      if splits ≥ 3 then
        [mkViolation .manualBitBlastOrMissingSimpApi d.name
          s!"manual bit-blasting via testBit/getLsbD extensionality with {splits} case splits (use arithmetic + omega/grind)"]
      else []
  | _ => []

/-- The theorem a simp entry registers; `@[simp] def` unfolding entries register none. -/
private def simpEntryTheorem? : Lean.Meta.SimpEntry → Option Name
  | .thm t =>
    match t.origin with
    | .decl nm _ _ => some nm
    | .fvar .. | .stx .. | .other .. => none
  | .toUnfold _ | .toUnfoldThms .. => none

private def grindOriginTheorem? : Lean.Meta.Grind.Origin → Option Name
  | .decl nm => some nm
  | .fvar .. | .stx .. | .local .. => none

/-- The theorem a grind entry registers; `ext`/`funCC`/`cases` entries name types or functions. -/
private def grindEntryTheorem? : Lean.Meta.Grind.Entry → Option Name
  | .ematch t => grindOriginTheorem? t.origin
  | .inj t => grindOriginTheorem? t.origin
  | .ext _ | .funCC _ | .cases .. => none

/-- Names of the theorems that module `modIdx` itself registered with `@[simp]`/`@[grind]`, read
    from the module entries of its `.olean` (populated under `loadExts := false`, unlike
    `getState`). Whether a name is a theorem of module `modIdx` is the caller's concern. -/
private def moduleApiNames (env : Environment) (modIdx : Nat) : Std.HashSet Name :=
  let simp := (Lean.Meta.simpExtension.ext.getModuleEntries env modIdx).toList.filterMap fun
    | .global e | .scoped _ e => simpEntryTheorem? e
  let grind := (Lean.Meta.Grind.grindExt.ext.getModuleEntries env modIdx).toList.filterMap fun
    | .global e | .scoped _ e => grindEntryTheorem? e
  Std.HashSet.ofList (simp ++ grind)

private def isTheoremCandidate (d : Candidate) : Bool :=
  match d.info with
  | .thmInfo _ => true
  | _ => false

private def isMatcherOrElimConst (env : Environment) (c : Name) : Bool :=
  isRecursorConst c ||
  (matcherInfoOf env c).isSome ||
  isCasesOnRecursor env c ||
  lastNameComponent c == "casesOn" ||
  lastNameComponent c == "casesAuxOn"

/-- `d` is a public, non-instance, computational (`¬ Prop`) `def` taking at least one argument
    whose elaborated body uses recursion or inductive pattern-matching. -/
private def isRecOrMatchCompDef (env : Environment) (d : Candidate) : Bool :=
  if isPrivateName d.name || isInstanceName d.name then false
  else
    match d.info with
    | .defnInfo dv =>
      let isProp := match returnTypeOf dv.type with
        | .sort .zero => true
        | _ => false
      if isProp || !hasForallBinder dv.type then false
      else
        (definitionBodies env d.name dv).any fun b =>
          b.getUsedConstants.any (isMatcherOrElimConst env)
    | _ => false

/-- The proof is a pure `by decide` check or a ground (0-binder) `rfl` validation. -/
private def isGroundOrDecideProof (tv : TheoremVal) : Bool :=
  let head := (stripLams tv.value).getAppFn
  let isDecideHead :=
    head.isConstOf ``of_decide_eq_true || head.isConstOf ``of_decide_eq_false
  isDecideHead || (!hasForallBinder tv.type && isTrivialReflProof tv.value)

/-- A module that defines recursive/inductive-pattern-matching computational `def`s and proves
    five or more public non-trivial theorems reasoning over those `def`s without registering any
    `@[simp]`/`@[grind]` lemma for its own theorems. Theorem-only modules, private dependent-type
    proof obligations, and ground `by decide` validation modules are structurally excluded. -/
private def missingApiViolations (env : Environment) (ds : List Candidate) : List ViolationKind :=
  let thms := ds.filter isTheoremCandidate
  (thms.map (·.module)).eraseDups.filterMap fun m =>
    let modDefs := ds.filter fun d => d.module == m && isRecOrMatchCompDef env d
    if modDefs.isEmpty then none
    else
      let defNames : Std.HashSet Name := modDefs.foldl (fun s d => s.insert d.name) {}
      let modThms := thms.filter (·.module == m)
      let relevantThms := modThms.filter fun d =>
        if isPrivateName d.name then false
        else
          match d.info with
          | .thmInfo tv =>
            !isGroundOrDecideProof tv &&
            tv.type.getUsedConstants.any (defNames.contains ·)
          | _ => false
      let hasApi := (env.getModuleIdx? m).any fun idx =>
        let api := moduleApiNames env idx
        modThms.any (api.contains ·.name)
      if relevantThms.length ≥ 5 && !hasApi then
        some (mkViol .manualBitBlastOrMissingSimpApi m.toString
          s!"{relevantThms.length} theorems over recursive/matching definitions but zero `@[simp]`/`@[grind]` lemmas (build a small equational API)")
      else none

/-! ### Class 8: `aliasHypothesis` (`docs/phase-1-plan.md`, `lean-temper/docs/design.md` §5.1–5.2 & §9) -/

/-- True iff `e` (unwrapping `mdata`) is an application of `Eq.refl` or `rfl`. -/
private def isReflExpr (e : Expr) : Bool :=
  match (peelMData e).getAppFn with
  | .const nm _ => nm == ``Eq.refl || nm == ``rfl
  | _           => false

/-- If `dom` at binder depth `k` has the shape `Eq _ lhs rhs` where one side is a bound variable
    `.bvar i` (`i < k`) and that variable does not occur free in the other side, return its
    0-based binder index `k - 1 - i` from the outermost binder. -/
private def aliasBinderIndex? (k : Nat) (dom : Expr) : Option Nat :=
  match appArgsOf ``Eq (peelMData dom) with
  | some [_, lhs, rhs] =>
    match peelMData lhs, peelMData rhs with
    | .bvar i, rhs' =>
      if i < k && !rhs'.hasLooseBVar i then some (k - 1 - i) else none
    | lhs', .bvar i =>
      if i < k && !lhs'.hasLooseBVar i then some (k - 1 - i) else none
    | _, _ => none
  | _ => none

/-- Signature alias binders in `ty`: any binder `(v : T)` paired with a later equality hypothesis
    `(hv : v = rhs)` or `(hv : rhs = v)` where `v` does not occur free in `rhs`. -/
private def signatureAliasBinders (ty : Expr) : List Nat :=
  let (hyps, _, _) := statementTelescope 0 [] ty
  hyps.filterMap fun (k, dom) => aliasBinderIndex? k dom

/-- True iff `dom` at lambda depth `depth` has the shape `Eq _ v rhs` (or `rhs = v`) where `v` is a
    lambda-bound `.bvar i` (`i < depth`) not free in `rhs`, AND `rhs` is not itself another
    lambda-bound variable `.bvar j` (`j < depth`, which distinguishes rebinding adapters from
    Lean's `congr 1` / `mkHCongrWithArity` congruence lambdas `(x x' : T) (hx : x = x')`). -/
private def isLambdaRebindEqDom (depth : Nat) (dom : Expr) : Bool :=
  match appArgsOf ``Eq (peelMData dom) with
  | some [_, lhs, rhs] =>
    match peelMData lhs, peelMData rhs with
    | .bvar i, .bvar j =>
      if i < depth && j ≥ depth then true
      else if j < depth && i ≥ depth then true
      else false
    | .bvar i, rhs' => i < depth && !rhs'.hasLooseBVar i
    | lhs', .bvar i => i < depth && !lhs'.hasLooseBVar i
    | _, _ => false
  | _ => false

/-- Walk the binders of an immediately beta-redexed lambda against its applied arguments,
    detecting a lambda-bound alias hypothesis `(hv : v = rhs)` (or `rhs = v`) applied directly
    to `Eq.refl`/`rfl` where `v` is bound by the same lambda and `rhs` is not a sibling binder. -/
private def betaRebindArgs : Expr → List Expr → Nat → Bool
  | .mdata _ b, args, depth => betaRebindArgs b args depth
  | .lam _ dom body _, arg :: rest, depth =>
    (isReflExpr arg && isLambdaRebindEqDom depth dom) ||
    betaRebindArgs body rest (depth + 1)
  | _, _, _ => false

/-- True iff `e` is an immediately beta-redexed rebinding lambda `((fun v hv ... => body) rhs rfl)`. -/
private def isBetaRebindingAdapter (e : Expr) : Bool :=
  match peelMData e.getAppFn with
  | .lam .. => betaRebindArgs e.getAppFn e.getAppArgs.toList 0
  | _       => false

/-- True iff `e` is an `Eq.ndrec`/`Eq.rec` emitted internally by Lean's `split` tactic
    (macro-scoped motive binder applied to `Eq.refl` of the exact same discriminant, with a
    `Match.Extension` matcher constant in the motive). -/
private def isSplitGeneratedEqRec (env : Environment) (e : Expr) : Bool :=
  match e.getAppArgs.toList with
  | _ :: a :: .lam nm _ mBody _ :: _ :: b :: _ =>
    a.eqv b && nm.hasMacroScopes &&
    mBody.getUsedConstants.any (fun c => (matcherInfoOf env c).isSome)
  | _ => false

/-- True iff `e` is `Eq.ndrec` or `Eq.rec` applied directly to `Eq.refl`/`rfl` (argument index 5),
    excluding internal `split`-tactic `Eq.ndrec` scaffolding. -/
private def isDirectEqRecOnRefl (env : Environment) (e : Expr) : Bool :=
  match peelMData e.getAppFn with
  | .const nm _ =>
    if nm == ``Eq.ndrec || nm == ``Eq.rec then
      match e.getAppArgs.toList.drop 5 with
      | h :: _ => isReflExpr h && !isSplitGeneratedEqRec env e
      | []     => false
    else false
  | _ => false

/-- Scan the proof/definition spine (`.lam`, `.mdata`, `.letE` value & body) structurally
    (zero fuel) for rebinding adapters `((fun v hv ... => body) rhs rfl)` or `Eq.ndrec`/`Eq.rec`
    applied directly to `Eq.refl`/`rfl`, without false-positiving on tactic-synthesized
    proof-argument casts inside `.app` subterms (`Array.getElem`, `dite`, `simp`/`rw`). -/
private def findBodyAliasAdapter (env : Environment) : Expr → Option String
  | e@(.app _ _) =>
    if isBetaRebindingAdapter e then
      some "body contains beta-redexed rebinding adapter `((fun v hv ... => body) rhs rfl)`"
    else if isDirectEqRecOnRefl env e then
      some "body contains `Eq.ndrec`/`Eq.rec` applied directly to `Eq.refl`/`rfl`"
    else none
  | .lam _ _ b _ => findBodyAliasAdapter env b
  | .letE _ _ v b _ => findBodyAliasAdapter env v <|> findBodyAliasAdapter env b
  | .mdata _ b => findBodyAliasAdapter env b
  | _ => none

private def aliasHypothesisForDecl (env : Environment) (nm : Name) (ci : ConstantInfo) :
    List ViolationKind :=
  let pair? := match ci with
    | .thmInfo tv  => some (tv.type, tv.value)
    | .defnInfo dv => some (dv.type, dv.value)
    | _            => none
  match pair? with
  | none => []
  | some (ty, val) =>
    let sigViol :=
      match signatureAliasBinders ty with
      | [] => []
      | _  =>
        [mkAliasViolation nm
          "signature introduces alias binder `(v : T)` with `(hv : v = rhs)` or `(hv : rhs = v)` where `v` is not free in `rhs`"]
    let bodyViol :=
      match findBodyAliasAdapter env val with
      | some detail => [mkAliasViolation nm detail]
      | none        => []
    sigViol ++ bodyViol
/-! ### Entry point -/

private def inspectedCandidates (env : Environment) (pureMods : List NonEmptyText) : List Candidate :=
  let modSet : Std.HashSet String := pureMods.foldl (fun s m => s.insert m.raw) {}
  let step (acc : List Candidate) (nm : Name) (ci : ConstantInfo) : List Candidate :=
    match moduleNameOf env nm with
    | some mn =>
      if modSet.contains mn.toString && !isStructuralAuxDecl env nm then
        { name := nm, module := mn, info := ci } :: acc
      else acc
    | none => acc
  foldConstants env [] step

/-- Detect signature alias binders and proof-body rebinding adapters across all non-auxiliary
    `.thmInfo` and `.defnInfo` declarations of `pureMods` in `env` (`loadExts := false`-safe,
    zero fuel, zero `partial`).
    Enforces: INV-PROOF-ALIAS-01 -/
def aliasHypothesisViolations (env : Environment) (pureMods : List NonEmptyText) :
    List ViolationKind :=
  (inspectedCandidates env pureMods).flatMap fun d => aliasHypothesisForDecl env d.name d.info

private def violationLess (a b : ViolationKind) : Bool :=
  a.target.raw < b.target.raw || (a.target.raw == b.target.raw && a.tag.code < b.tag.code)

/-- Run all seven software-proof quality detectors over the declarations of `pureMods` in `env`
    (duplicate theorem statements are enforced all-scope by `AspergillusV2.Dedupe`).
    Output is sorted by target then tag, so results are deterministic. -/
def checkProofQuality (env : Environment) (pureMods : List NonEmptyText) : List ViolationKind :=
  let ds := inspectedCandidates env pureMods
  let perDecl := ds.flatMap fun d =>
    reexportViolations env d ++ trivialCasesViolations env d ++ negationViolations env d ++
    scalarChainViolations env d ++ conjViolations env d ++ bitBlastViolations d
  let all := perDecl ++ missingApiViolations env ds ++
    aliasHypothesisViolations env pureMods
  (all.toArray.qsort violationLess).toList

end AspergillusV2.ProofQuality
