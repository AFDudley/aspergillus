import Lean
import AspergillusV2.Types.Values
import AspergillusV2.TypeDoctrine

/-!
  Pure software-proof quality detectors (`AspergillusV2.ProofQuality`, `docs/writing-proofs.md`).
  Every detector inspects the elaborated `Lean.Environment` (`ConstantInfo`, `Expr`) of the selected
  pure modules; there is no source-text matching. Violations are `TypeDoctrine.ViolationKind` values
  tagged with the proof-quality constructors of the single authoritative `TypeDoctrine.ViolationTag`.

  The `Environment` handed to `checkProofQuality` may be imported with `loadExts := false`
  (that is how `aspergillus check` imports it), so no detector depends on an extension state:
  - matchers are recognised from their `match_N` constant and its type, `casesOn` from its name;
  - `@[simp]`/`@[grind]` presence comes from the modules whose parsed `Lean.Syntax` declared one
    (`simpGrindMods`, see `TypeDoctrine.extractPureSourceFacts`), plus the simp/grind extension states
    when they happen to be populated.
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
open AspergillusV2.TypeDoctrine

/-! ### Naming, module attribution, and auxiliary-declaration filtering -/

private def userName (nm : Name) : Name :=
  match privateToUserName? nm with
  | some u => u
  | none => nm

private def mkViolation (tag : ViolationTag) (nm : Name) (detail : String) : ViolationKind :=
  mkViol tag (userName nm).toString detail

/-- `s` is `pre` followed by decimal digits and `_` separators (`eq_1`, `match_2`, `match_1_1`, `proof_3`). -/
private def isNumberedAux (pre s : String) : Bool :=
  let rest := s.toList.drop pre.length
  s.startsWith pre && !rest.isEmpty && rest.all fun c => c.isDigit || c == '_'

private def auxExactComponents : List String :=
  ["eq_def", "injEq", "inj", "sizeOf_spec", "congr_simp", "induct", "fun_cases", "below", "ibelow",
   "brecOn", "binductionOn", "rec", "recOn", "casesOn", "noConfusion", "noConfusionType", "ctorIdx",
   "toCtorIdx", "ctorElim", "ctorElimType", "mutual", "unary", "redArg", "boxed"]

private def auxComponent (c : String) : Bool :=
  c.startsWith "_" || c.endsWith "ctorIdx" || isNumberedAux "eq_" c || isNumberedAux "proof_" c || isNumberedAux "match_" c ||
  isNumberedAux "sizeOf_" c || isNumberedAux "brecOn_" c || isNumberedAux "below_" c ||
  isNumberedAux "binductionOn_" c || isNumberedAux "ibelow_" c || auxExactComponents.contains c

private def hasAuxComponent : Name → Bool
  | .anonymous => false
  | .num _ _ => true
  | .str p s => auxComponent s || hasAuxComponent p

/-- Compiler- or deriving-generated declaration names (after private-prefix removal). -/
private def isAuxName (nm : Name) : Bool :=
  let u := userName nm
  u.hasMacroScopes || hasAuxComponent u

private def lastComponent : Name → String
  | .str _ s => s
  | _ => ""

/-- One inspected declaration together with its defining module. -/
private structure Candidate where
  name   : Name
  info   : ConstantInfo
  module : Name

/-! ### Structural `Expr` helpers -/

private def stripLams : Expr → Expr
  | .lam _ _ b _ => stripLams b
  | .mdata _ b => stripLams b
  | e => e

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

private def countSplits : Expr → Nat
  | .const nm _ => if isSplitConst nm then 1 else 0
  | .app f a => countSplits f + countSplits a
  | .lam _ d b _ => countSplits d + countSplits b
  | .forallE _ d b _ => countSplits d + countSplits b
  | .letE _ t v b _ => countSplits t + countSplits v + countSplits b
  | .mdata _ b => countSplits b
  | .proj _ _ b => countSplits b
  | _ => 0

/-- Every application node of `e` (partial applications included). -/
private def appNodes : Expr → List Expr
  | e@(.app f a) => e :: (appNodes f ++ appNodes a)
  | .lam _ d b _ => appNodes d ++ appNodes b
  | .forallE _ d b _ => appNodes d ++ appNodes b
  | .letE _ t v b _ => appNodes t ++ appNodes v ++ appNodes b
  | .mdata _ b => appNodes b
  | .proj _ _ b => appNodes b
  | _ => []

/-! ### Class 1: `reexportWrapperTheorem` (`docs/writing-proofs.md` §3.3) -/

/-- Peel proof-term wrappers that restate their argument unchanged: `have h := p; h`, `id p`,
    `Eq.mp rfl p`, `(p.symm).symm`. Every result is a subterm of the input (structural recursion). -/
private def peelProofWrappers : Expr → Expr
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
      if c == d.name || isAuxName c || c == ``True.intro || c == ``trivial then []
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

/-- The type ends in a `Sort` after at least one binder (the shape of a matcher's `motive`). -/
private def isMotiveType : Expr → Bool
  | .forallE _ _ b _ => endsInSort b
  | .mdata _ b => isMotiveType b
  | _ => false
where
  endsInSort : Expr → Bool
    | .forallE _ _ b _ => endsInSort b
    | .mdata _ b => endsInSort b
    | .sort _ => true
    | _ => false

/-- The type's result is an application headed by the loose bound variable `idx`. -/
private def endsInBVar (idx : Nat) : Expr → Bool
  | .forallE _ _ b _ => endsInBVar (idx + 1) b
  | .mdata _ b => endsInBVar idx b
  | e => match e.getAppFn with
    | .bvar i => i == idx
    | _ => false

/-- Argument positions of the alternatives of a matcher, read from its type
    `params → motive → discrs → alts → motive discrs`: the alternatives are exactly the binders after
    the motive whose result is headed by the motive. -/
private def matcherAltPositions (pos : Nat) (motive : Option Nat) : Expr → List Nat
  | .forallE _ d b _ =>
    match motive with
    | none => matcherAltPositions (pos + 1) (if isMotiveType d then some pos else none) b
    | some m =>
      (if endsInBVar (pos - 1 - m) d then [pos] else []) ++ matcherAltPositions (pos + 1) motive b
  | .mdata _ b => matcherAltPositions pos motive b
  | _ => []

private def isMatcherName (nm : Name) : Bool :=
  isNumberedAux "match_" (lastComponent nm)

/-- Alternatives of a `casesOn` or matcher application (empty when `e` is neither). Works without
    extension state: matchers are found by name and type, `casesOn` by name and its inductive. -/
private def eliminationAlternatives (env : Environment) (e : Expr) : List Expr :=
  let args := e.getAppArgs.toList
  match e.getAppFn with
  | .const nm _ =>
    match Lean.Meta.Match.Extension.getMatcherInfo? env nm with
    | some info =>
      (args.drop (info.numParams + 1 + info.numDiscrs)).take info.numAlts
    | none =>
      if isMatcherName nm then
        match env.find? nm with
        | some (.defnInfo dv) => (matcherAltPositions 0 none dv.type).filterMap (args[·]?)
        | _ => []
      else if isCasesOnRecursor env nm || lastComponent nm == "casesOn" || lastComponent nm == "casesAuxOn" then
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
      if isAuxName c then []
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
  (lastComponent (userName nm)).startsWith "inst"

/-- The value of `dv` plus the values of its compiler-generated recursion helpers (`name._f`,
    `name._unary`, ...), where structural and well-founded recursion keep the user-written body. -/
private def definitionBodies (env : Environment) (nm : Name) (dv : DefinitionVal) : List Expr :=
  dv.value :: (dv.value.getUsedConstants.toList.filterMap fun c =>
    if c.getPrefix == nm && isAuxName c then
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

private def resultType : Expr → Expr
  | .forallE _ _ b _ => resultType b
  | .mdata _ b => resultType b
  | e => e

private def isRecursorConst (nm : Name) : Bool :=
  let l := lastComponent nm
  l == "brecOn" || l == "binductionOn" || l == "rec" || nm == ``WellFounded.fix

private def conjViolations (env : Environment) (d : Candidate) : List ViolationKind :=
  match d.info with
  | .defnInfo dv =>
    let isProp := match resultType dv.type with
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
    let splits := countSplits tv.value
    if usesBitBlast && splits ≥ 3 then
      [mkViolation .manualBitBlastOrMissingSimpApi d.name
        s!"manual bit-blasting via testBit/getLsbD extensionality with {splits} case splits (use arithmetic + omega/grind)"]
    else []
  | _ => []

private def isSimpOrGrindLemma (env : Environment) (nm : Name) : Bool :=
  let simpState := Lean.Meta.simpExtension.getState env
  let grindState := Lean.Meta.Grind.grindExt.getState env
  simpState.isLemma (Lean.Meta.Origin.decl nm true false) ||
  simpState.isLemma (Lean.Meta.Origin.decl nm true true) ||
  grindState.ematch.contains (Lean.Meta.Grind.Origin.decl nm)

private def isTheoremCandidate (d : Candidate) : Bool :=
  match d.info with
  | .thmInfo _ => true
  | _ => false

/-- A module with five or more theorems and no `@[simp]`/`@[grind]` lemma, as seen by its parsed
    source (`simpGrindMods`) or by the simp/grind extension states when populated. -/
private def missingApiViolations (env : Environment) (simpGrindMods : List NonEmptyText)
    (ds : List Candidate) : List ViolationKind :=
  let thms := ds.filter isTheoremCandidate
  (thms.map (·.module)).eraseDups.filterMap fun m =>
    let ts := thms.filter (·.module == m)
    let hasApi := simpGrindMods.any (·.raw == m.toString) || ts.any (isSimpOrGrindLemma env ·.name)
    if ts.length ≥ 5 && !hasApi then
      some (mkViol .manualBitBlastOrMissingSimpApi m.toString
        s!"{ts.length} theorems but zero `@[simp]`/`@[grind]` lemmas (build a small equational API)")
    else none

/-! ### Class 4: `duplicatedPrivateHelperLemma` (`docs/writing-proofs.md` §3.4) -/

private structure PrivateTheorem where
  name   : Name
  module : Name
  type   : Expr

private def normalizePrivateNames (e : Expr) : Expr :=
  e.replace fun
    | .const nm lvls => if isPrivateName nm then some (.const (userName nm) lvls) else none
    | _ => none

private def privateTheorems (ds : List Candidate) : List PrivateTheorem :=
  ds.filterMap fun d =>
    match d.info with
    | .thmInfo tv =>
      if isPrivateName d.name then
        some { name := d.name, module := d.module, type := normalizePrivateNames tv.type }
      else none
    | _ => none

private def duplicatePairs : List PrivateTheorem → List (PrivateTheorem × PrivateTheorem)
  | [] => []
  | x :: rest =>
    (rest.filter fun y => x.module != y.module && x.type.eqv y.type).map (x, ·) ++ duplicatePairs rest

private def duplicateViolations (ds : List Candidate) : List ViolationKind :=
  (duplicatePairs (privateTheorems ds)).map fun (x, y) =>
    mkViolation .duplicatedPrivateHelperLemma x.name
      s!"private lemma of identical statement also in '{y.module}' as '{userName y.name}' (hoist once onto the type)"

/-! ### Entry point -/

private def inspectedCandidates (env : Environment) (pureMods : List NonEmptyText) : List Candidate :=
  let modSet : Std.HashSet String := pureMods.foldl (fun s m => s.insert m.raw) {}
  let step (acc : List Candidate) (nm : Name) (ci : ConstantInfo) : List Candidate :=
    match moduleNameOf env nm with
    | some mn => if modSet.contains mn.toString && !isAuxName nm then ⟨nm, ci, mn⟩ :: acc else acc
    | none => acc
  foldConstants env [] step

private def violationLess (a b : ViolationKind) : Bool :=
  a.target.raw < b.target.raw || (a.target.raw == b.target.raw && a.tag.code < b.tag.code)

/-- Run all seven proof-quality detectors over the declarations of `pureMods` in `env`.
    `simpGrindMods` are the pure modules whose parsed source declared a `@[simp]`/`@[grind]` lemma.
    Output is sorted by target then tag, so results are deterministic. -/
def checkProofQuality (env : Environment) (pureMods : List NonEmptyText)
    (simpGrindMods : List NonEmptyText := []) : List ViolationKind :=
  let ds := inspectedCandidates env pureMods
  let perDecl := ds.flatMap fun d =>
    reexportViolations env d ++ trivialCasesViolations env d ++ negationViolations env d ++
    scalarChainViolations env d ++ conjViolations env d ++ bitBlastViolations d
  let all := perDecl ++ duplicateViolations ds ++ missingApiViolations env simpGrindMods ds
  (all.toArray.qsort violationLess).toList

end AspergillusV2.ProofQuality
