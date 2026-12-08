import Lean
import AspergillusV2.Types.Values

/-!
  Pure software-proof quality detectors (`AspergillusV2.ProofQuality`, `docs/writing-proofs.md`).
  Every detector inspects the elaborated `Lean.Environment` (`ConstantInfo`, `Expr`, the simp and
  grind attribute extensions) of the selected pure modules; there is no source-text matching.

  Preconditions on the `Environment` handed to `checkProofQuality`:
  - imported with `loadExts := true`, so `simpExtension`, `grindExt`, and the matcher extension carry
    their imported state (without it every module looks simp-less);
  - only declarations of *imported* modules are inspected (module membership comes from
    `Environment.getModuleIdxFor?`).

  Compiler-generated auxiliary declarations (`eq_N`, `proof_N`, `match_N`, `_unsafe_rec`, `_sunfold`,
  `_unary`, `_mutual`, `_cstage*`, `_closed_*`, `_boxed`, `_redArg`, derive-handler helpers, private-name
  prefixes, hygienic names) are never inspected, so Lean's own equation compiler cannot trigger a rule.

  Traversals over `Expr` are bounded by an explicit depth budget (`exprFuel`) instead of `partial`.
-/

namespace AspergillusV2.ProofQuality

open Lean
open AspergillusV2.Types.Values

/-- Closed diagnostic tag for the seven software-proof quality classes of `docs/writing-proofs.md`. -/
inductive ProofQualityTag where
  | reexportWrapperTheorem
  | trivialCasesRflRestatement
  | echoingOrHardcodedNegationHyp
  | duplicatedPrivateHelperLemma
  | rawScalarIfChain
  | anonymousNestedConjProp
  | manualBitBlastOrMissingSimpApi
  deriving Repr, DecidableEq

namespace ProofQualityTag

def code : ProofQualityTag → String
  | .reexportWrapperTheorem          => "reexportWrapperTheorem"
  | .trivialCasesRflRestatement      => "trivialCasesRflRestatement"
  | .echoingOrHardcodedNegationHyp   => "echoingOrHardcodedNegationHyp"
  | .duplicatedPrivateHelperLemma    => "duplicatedPrivateHelperLemma"
  | .rawScalarIfChain                => "rawScalarIfChain"
  | .anonymousNestedConjProp         => "anonymousNestedConjProp"
  | .manualBitBlastOrMissingSimpApi  => "manualBitBlastOrMissingSimpApi"

def all : List ProofQualityTag := [
  .reexportWrapperTheorem,
  .trivialCasesRflRestatement,
  .echoingOrHardcodedNegationHyp,
  .duplicatedPrivateHelperLemma,
  .rawScalarIfChain,
  .anonymousNestedConjProp,
  .manualBitBlastOrMissingSimpApi
]

theorem mem_all (t : ProofQualityTag) : t ∈ all := by cases t <;> decide

theorem all_nodup : all.Nodup := by decide

theorem code_injective (a b : ProofQualityTag) (h : a.code = b.code) : a = b := by
  cases a <;> cases b <;> simp_all [code]

@[simp] theorem all_length : all.length = 7 := rfl

end ProofQualityTag

/-- Closed structured proof-quality violation (zero raw primitives). -/
structure ProofQualityViolation where
  tag    : ProofQualityTag
  target : NonEmptyText
  detail : NonEmptyText
  deriving Repr, BEq

namespace ProofQualityViolation

def render (v : ProofQualityViolation) : String :=
  s!"[{v.tag.code}] {v.target.raw}: {v.detail.raw}"

@[simp] theorem render_eq (v : ProofQualityViolation) :
    v.render = s!"[{v.tag.code}] {v.target.raw}: {v.detail.raw}" := rfl

end ProofQualityViolation

/-! ### Naming, module attribution, and auxiliary-declaration filtering -/

private def text (s : String) : NonEmptyText :=
  match NonEmptyText.parse s with
  | .ok t => t
  | .error _ => NonEmptyText.prependLiteral "<empty>" s

private def userName (nm : Name) : Name :=
  match privateToUserName? nm with
  | some u => u
  | none => nm

private def mkViolation (tag : ProofQualityTag) (nm : Name) (detail : String) : ProofQualityViolation :=
  { tag := tag, target := text (userName nm).toString, detail := text detail }

/-- `s` is `pre` followed by one or more decimal digits (`eq_1`, `match_2`, `proof_3`). -/
private def isNumberedAux (pre s : String) : Bool :=
  let rest := s.toList.drop pre.length
  s.startsWith pre && !rest.isEmpty && rest.all Char.isDigit

private def auxExactComponents : List String :=
  ["eq_def", "injEq", "inj", "sizeOf_spec", "congr_simp", "induct", "fun_cases", "below", "ibelow",
   "brecOn", "binductionOn", "rec", "recOn", "casesOn", "noConfusion", "noConfusionType", "ctorIdx",
   "toCtorIdx", "ctorElim", "ctorElimType", "mutual", "unary", "redArg", "boxed"]

private def auxComponent (c : String) : Bool :=
  c.startsWith "_" || c.endsWith "ctorIdx" || isNumberedAux "eq_" c || isNumberedAux "proof_" c || isNumberedAux "match_" c ||
  isNumberedAux "sizeOf_" c || auxExactComponents.contains c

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

private def moduleNameOf (env : Environment) (n : Name) : Option Name :=
  match env.getModuleIdxFor? n with
  | some idx =>
    if h : idx.toNat < env.header.moduleNames.size then
      some env.header.moduleNames[idx.toNat]
    else none
  | none => none

/-- One inspected declaration together with its defining module. -/
private structure Candidate where
  name   : Name
  info   : ConstantInfo
  module : Name

/-! ### Bounded `Expr` helpers -/

/-- Depth budget for every recursive `Expr` walk (replaces `partial`). -/
private def exprFuel : Nat := 256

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

/-- Replace the bound variable of a `dite` branch by an opaque constant. -/
private def openBranch : Expr → Expr
  | .lam _ _ b _ => b.instantiate1 (.const `AspergillusV2.ProofQuality.branchHyp [])
  | e => e

/-- `(condition, then, else)` of an `ite`/`dite`/`cond` application. -/
private def branchesOf (e : Expr) : Option (Expr × Expr × Expr) :=
  match e.getAppFn, e.getAppArgs.toList with
  | .const nm _, [_, c, _, t, el] =>
    if nm == ``ite then some (c, t, el)
    else if nm == ``dite then some (c, openBranch t, openBranch el)
    else none
  | .const nm _, [_, c, t, el] => if nm == ``cond then some (c, t, el) else none
  | _, _ => none

private def isRawScalarType (e : Expr) : Bool :=
  match e with
  | .const nm _ =>
    nm == ``Nat || nm == ``String || nm == ``Int || nm == ``Char || nm == ``UInt8 ||
    nm == ``UInt16 || nm == ``UInt32 || nm == ``UInt64 || nm == ``USize
  | _ => false

/-- The condition is `x = lit` / `x == lit` / `decide (x = lit)` over a raw scalar carrier. -/
private def isRawScalarTest : Nat → Expr → Bool
  | 0, _ => false
  | n + 1, e =>
    match appArgsOf ``Eq e with
    | some [t, a, _] => if isRawScalarType t then true else isBoolOf t n a
    | _ =>
      match appArgsOf ``BEq.beq e with
      | some [t, _, _, _] => isRawScalarType t
      | _ =>
        match appArgsOf ``bne e with
        | some [t, _, _, _] => isRawScalarType t
        | _ =>
          match appArgsOf ``Decidable.decide e with
          | some [p, _] => isRawScalarTest n p
          | _ =>
            match appArgsOf ``Not e with
            | some [p] => isRawScalarTest n p
            | _ =>
              match appArgsOf ``Ne e with
              | some [t, _, _] => isRawScalarType t
              | _ => false
where
  isBoolOf (t : Expr) (n : Nat) (a : Expr) : Bool :=
    if isConstNamed ``Bool t then isRawScalarTest n a else false

/-- Length of the `else`-spine of `ite`/`dite`/`cond` nodes whose conditions test raw scalars. -/
private def scalarChainDepth : Nat → Expr → Nat
  | 0, _ => 0
  | n + 1, e =>
    match branchesOf e with
    | some (c, _, el) => if isRawScalarTest exprFuel c then 1 + scalarChainDepth n el else 0
    | none => 0

/-- Number of nested `And` nodes along the right spine if the spine ends in `True`. -/
private def trueTerminatedAnds : Nat → Expr → Option Nat
  | 0, _ => none
  | n + 1, e =>
    match appArgsOf ``And e with
    | some [_, b] => (trueTerminatedAnds n b).map (· + 1)
    | _ => if isConstNamed ``True e then some 0 else none

private def isSplitConst (nm : Name) : Bool :=
  nm == ``ite || nm == ``dite || nm == ``cond || nm == ``Decidable.byCases || nm == ``Classical.byCases

private def countSplits : Nat → Expr → Nat
  | 0, _ => 0
  | n + 1, e =>
    match e with
    | .const nm _ => if isSplitConst nm then 1 else 0
    | .app f a => countSplits n f + countSplits n a
    | .lam _ d b _ => countSplits n d + countSplits n b
    | .forallE _ d b _ => countSplits n d + countSplits n b
    | .letE _ t v b _ => countSplits n t + countSplits n v + countSplits n b
    | .mdata _ b => countSplits n b
    | .proj _ _ b => countSplits n b
    | _ => 0

/-- Every application node of `e` (partial applications included). -/
private def appNodes : Nat → Expr → List Expr
  | 0, _ => []
  | n + 1, e =>
    match e with
    | .app f a => e :: (appNodes n f ++ appNodes n a)
    | .lam _ d b _ => appNodes n d ++ appNodes n b
    | .forallE _ d b _ => appNodes n d ++ appNodes n b
    | .letE _ t v b _ => appNodes n t ++ appNodes n v ++ appNodes n b
    | .mdata _ b => appNodes n b
    | .proj _ _ b => appNodes n b
    | _ => []

/-! ### Class 1: `reexportWrapperTheorem` (`docs/writing-proofs.md` §3.3) -/

private def reexportViolations (env : Environment) (d : Candidate) : List ProofQualityViolation :=
  match d.info with
  | .thmInfo tv =>
    match (stripLams tv.value).getAppFn with
    | .const c _ =>
      if c == d.name || isAuxName c then []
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
      else if nm == ``Exists.intro then isTrivialReflProof a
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
    match Lean.Meta.Match.Extension.getMatcherInfo? env nm with
    | some info =>
      (args.drop (info.numParams + 1 + info.numDiscrs)).take info.numAlts
    | none =>
      if isCasesOnRecursor env nm then
        match env.find? nm.getPrefix with
        | some (.inductInfo iv) =>
          (args.drop (iv.numParams + 1 + iv.numIndices + 1)).take iv.ctors.length
        | _ => []
      else []
  | _ => []

private def trivialCasesViolations (env : Environment) (d : Candidate) : List ProofQualityViolation :=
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
private def conditionCore : Nat → Expr → Expr
  | 0, e => e
  | n + 1, e =>
    match appArgsOf ``Not e with
    | some [p] => conditionCore n p
    | _ =>
      match appArgsOf ``Decidable.decide e with
      | some [p, _] => conditionCore n p
      | _ =>
        match appArgsOf ``Eq e with
        | some [t, a, b] =>
          if isConstNamed ``Bool t && (isConstNamed ``Bool.true b || isConstNamed ``Bool.false b)
          then conditionCore n a else e
        | _ => e

/-- Every `ite`/`dite`/`cond` condition reachable through the branches of `e`. -/
private def branchConditions : Nat → Expr → List Expr
  | 0, _ => []
  | n + 1, e =>
    match branchesOf e with
    | some (c, t, el) => c :: (branchConditions n t ++ branchConditions n el)
    | none => []

/-- Conditions of the functions applied in `concl`, instantiated with the actual arguments. -/
private def appliedFunctionConditions (env : Environment) (concl : Expr) : List Expr :=
  (appNodes exprFuel concl).flatMap fun app =>
    match app.getAppFn with
    | .const c lvls =>
      if isAuxName c then []
      else
        match env.find? c with
        | some (.defnInfo dv) =>
          let body := (dv.value.instantiateLevelParams dv.levelParams lvls).beta app.getAppArgs
          branchConditions exprFuel body
        | _ => []
    | _ => []

private def echoesCondition (conds : List Expr) (hyp : Expr) : Bool :=
  let core := conditionCore exprFuel hyp
  core.isApp && conds.any fun c => (conditionCore exprFuel c).eqv core

private def negationViolations (env : Environment) (d : Candidate) : List ProofQualityViolation :=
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

private def scalarChainViolations (env : Environment) (d : Candidate) : List ProofQualityViolation :=
  match d.info with
  | .defnInfo dv =>
    if isInstanceName d.name then []
    else
      match (definitionBodies env d.name dv).findSome? (·.find? (fun s => scalarChainDepth exprFuel s ≥ 3)) with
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

private def conjViolations (env : Environment) (d : Candidate) : List ProofQualityViolation :=
  match d.info with
  | .defnInfo dv =>
    let isProp := match resultType dv.type with
      | .sort .zero => true
      | _ => false
    let bodies := definitionBodies env d.name dv
    let recursive := bodies.any fun b => b.getUsedConstants.any isRecursorConst
    let chained := bodies.any fun b => (b.find? fun s =>
      match trueTerminatedAnds exprFuel s with
      | some k => k ≥ 2
      | none => false).isSome
    if isProp && recursive && chained then
      [mkViolation .anonymousNestedConjProp d.name
        "recursive `Prop` definition built from an anonymous `A ∧ (B ∧ True)` chain (use a `Decidable` predicate)"]
    else []
  | _ => []

/-! ### Class 7: `manualBitBlastOrMissingSimpApi` (`docs/writing-proofs.md` §1.1, §2, §5) -/

private def bitBlastLemmas : List Name :=
  [`Nat.eq_of_testBit_eq, `BitVec.eq_of_getLsbD_eq]

private def bitBlastViolations (d : Candidate) : List ProofQualityViolation :=
  match d.info with
  | .thmInfo tv =>
    let usesBitBlast := tv.value.getUsedConstants.any (bitBlastLemmas.contains ·)
    let splits := countSplits exprFuel tv.value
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

/-- Theorem count and simp/grind presence per module. -/
private structure ModuleProofStats where
  module   : Name
  theorems : Nat
  hasApi   : Bool

private def addTheorem (env : Environment) (stats : List ModuleProofStats) (d : Candidate) :
    List ModuleProofStats :=
  let api := isSimpOrGrindLemma env d.name
  if stats.any (·.module == d.module) then
    stats.map fun s =>
      if s.module == d.module then { s with theorems := s.theorems + 1, hasApi := s.hasApi || api } else s
  else
    { module := d.module, theorems := 1, hasApi := api } :: stats

private def missingApiViolations (env : Environment) (ds : List Candidate) : List ProofQualityViolation :=
  let thms := ds.filter fun d => match d.info with | .thmInfo _ => true | _ => false
  (thms.foldl (addTheorem env) []).filterMap fun s =>
    if s.theorems ≥ 5 && !s.hasApi then
      some { tag := .manualBitBlastOrMissingSimpApi
             target := text s.module.toString
             detail := text s!"{s.theorems} theorems but zero `@[simp]`/`@[grind]` lemmas (build a small equational API)" }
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

private def duplicateViolations (ds : List Candidate) : List ProofQualityViolation :=
  (duplicatePairs (privateTheorems ds)).map fun (x, y) =>
    mkViolation .duplicatedPrivateHelperLemma x.name
      s!"private lemma of identical statement also in '{y.module}' as '{userName y.name}' (hoist once onto the type)"

/-! ### Entry point -/

private def inspectedCandidates (env : Environment) (pureMods : List NonEmptyText) : List Candidate :=
  let modSet : Std.HashSet String := pureMods.foldl (fun s m => s.insert m.raw) {}
  env.constants.map₁.fold (init := []) fun acc nm ci =>
    match moduleNameOf env nm with
    | some mn => if modSet.contains mn.toString && !isAuxName nm then ⟨nm, ci, mn⟩ :: acc else acc
    | none => acc

private def violationLess (a b : ProofQualityViolation) : Bool :=
  a.target.raw < b.target.raw || (a.target.raw == b.target.raw && a.tag.code < b.tag.code)

/-- Run all seven proof-quality detectors over the declarations of `pureMods` in `env`.
    Output is sorted by target then tag, so results are deterministic. -/
def checkProofQuality (env : Environment) (pureMods : List NonEmptyText) : List ProofQualityViolation :=
  let ds := inspectedCandidates env pureMods
  let perDecl := ds.flatMap fun d =>
    reexportViolations env d ++ trivialCasesViolations env d ++ negationViolations env d ++
    scalarChainViolations env d ++ conjViolations env d ++ bitBlastViolations d
  let all := perDecl ++ duplicateViolations ds ++ missingApiViolations env ds
  (all.toArray.qsort violationLess).toList

end AspergillusV2.ProofQuality
