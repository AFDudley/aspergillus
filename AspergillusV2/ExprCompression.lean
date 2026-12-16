import Lean
import AspergillusV2.Types.Values
import AspergillusV2.Types.Values.Count
import AspergillusV2.TypeDoctrine

/-!
  Pure, deterministic elaborated-`Lean.Expr` complexity and anti-unification /
  structural-duplication scanner (`AspergillusV2.ExprCompression`).
  - Zero `IO`, zero `Lean.Json`, zero `partial`, zero `unsafe`, zero `sorry`,
    zero `native_decide`, standard axioms only.
  - Zero raw primitives (`String`, `Nat`, `Bool`, `Option`, ...) in any domain
    `structure` or `inductive` field.
  - All traversals over `Lean.Expr` terminate structurally (zero `partial`).
-/

namespace AspergillusV2.ExprCompression

open Lean
open AspergillusV2.Types.Values
open AspergillusV2.TypeDoctrine

/-! ### Closed domain types (zero raw primitives) -/

/-- Elaborated AST node-count complexity of a single user declaration. -/
structure DeclComplexity where
  declName   : NonEmptyText
  moduleName : NonEmptyText
  valueNodes : FiniteCount
  typeNodes  : FiniteCount
  deriving Repr, BEq, DecidableEq

/-- Ranked structural duplication / anti-unification cluster across elaborated expressions. -/
structure AbstractionOpportunity where
  schemaKey        : NonEmptyText
  headSymbol       : NonEmptyText
  subtreeNodes     : PosNat
  occurrences      : PosNat
  estimatedSavings : FiniteCount
  sampleDecls      : List NonEmptyText
  deriving Repr, BEq, DecidableEq

/-- Canonical normalized field signature `(fieldName, typeSchema)` extracted from a `structure`. -/
structure StructFieldSpec where
  fieldName  : NonEmptyText
  typeSchema : NonEmptyText
  deriving Repr, BEq, DecidableEq

/-- Ranked repeated multi-field bundle shared across sibling `structure` declarations
    (either by exact field names or via a uniform per-structure camelCase/snake_case prefix). -/
structure StructFieldBundleOpportunity where
  bundleKey        : NonEmptyText
  fields           : List StructFieldSpec
  bundleFields     : PosNat
  occurrences      : PosNat
  estimatedSavings : FiniteCount
  sampleStructures : List NonEmptyText
  deriving Repr, BEq, DecidableEq

/-- Aggregated elaborated-`Expr` complexity and top ranked abstraction opportunities. -/
structure ElaborationComplexityReport where
  totalDecls                : FiniteCount
  totalValueNodes           : FiniteCount
  totalTypeNodes            : FiniteCount
  opportunities             : List AbstractionOpportunity
  structBundleOpportunities : List StructFieldBundleOpportunity := []
  deriving Repr, BEq, DecidableEq

/-! ### Pure structural `Expr` metrics and alpha-invariant anti-unification -/

/-- Peel outer `.mdata` annotations structurally. -/
def stripMData : Expr → Expr
  | .mdata _ inner => stripMData inner
  | e              => e

/-- Exact elaborated AST node count of `e` (pure structural recursion, zero fuel). -/
def exprNodeCount : Expr → Nat
  | .bvar _          => 1
  | .fvar _          => 1
  | .mvar _          => 1
  | .sort _          => 1
  | .const _ _       => 1
  | .lit _           => 1
  | .app f a         => 1 + exprNodeCount f + exprNodeCount a
  | .lam _ d b _     => 1 + exprNodeCount d + exprNodeCount b
  | .forallE _ d b _ => 1 + exprNodeCount d + exprNodeCount b
  | .letE _ t v b _  => 1 + exprNodeCount t + exprNodeCount v + exprNodeCount b
  | .mdata _ b       => 1 + exprNodeCount b
  | .proj _ _ b      => 1 + exprNodeCount b

/-- Estimated node savings from factoring out a subtree of size `subtreeNodes`
    appearing `occurrences` times into one shared combinator. -/
def estimatedSavingsCalc (occurrences subtreeNodes : Nat) : Nat :=
  (occurrences - 1) * subtreeNodes

/-- Estimated field-declaration savings from factoring out a shared `bundleFields`-field
    bundle appearing across `occurrences` sibling `structure` declarations. -/
def structBundleSavingsCalc (occurrences bundleFields : Nat) : Nat :=
  (occurrences - 1) * bundleFields

/-- Default structural depth bound for `alphaNormalizeSchema` during environment scans. -/
def defaultSchemaDepth : Nat := 8

private def toNonEmptyOr (fallback s : String) (h : fallback ≠ "" := by decide) :
    NonEmptyText :=
  match NonEmptyText.parse s with
  | .ok ne   => ne
  | .error _ => NonEmptyText.ofLiteral fallback h

private def userDeclName (nm : Name) : Name :=
  match privateToUserName? nm with
  | some u => u
  | none   => nm

private def isNumberedSuffix (pre s : String) : Bool :=
  let rest := s.toList.drop pre.length
  s.startsWith pre && !rest.isEmpty && rest.all fun c => c.isDigit || c == '_'

private def auxDeclExactComponents : List String :=
  ["eq_def", "injEq", "inj", "sizeOf_spec", "congr_simp", "induct", "fun_cases", "below", "ibelow",
   "brecOn", "binductionOn", "rec", "recOn", "casesOn", "noConfusion", "noConfusionType", "ctorIdx",
   "toCtorIdx", "ctorElim", "ctorElimType", "mutual", "unary", "redArg", "boxed"]

private def isAuxComponent (c : String) : Bool :=
  c.startsWith "_" || c.endsWith "ctorIdx" ||
  isNumberedSuffix "eq_" c || isNumberedSuffix "proof_" c || isNumberedSuffix "match_" c ||
  isNumberedSuffix "sizeOf_" c || isNumberedSuffix "brecOn_" c || isNumberedSuffix "below_" c ||
  isNumberedSuffix "binductionOn_" c || isNumberedSuffix "ibelow_" c ||
  auxDeclExactComponents.contains c

private def hasAuxComponent : Name → Bool
  | .anonymous => false
  | .num _ _   => true
  | .str p s   => isAuxComponent s || hasAuxComponent p

/-- True iff `nm` is a compiler-, equation-compiler-, or recursor-generated auxiliary declaration. -/
def isAuxDeclName (nm : Name) : Bool :=
  let u := userDeclName nm
  u.hasMacroScopes || hasAuxComponent u

private def lastNameSegment : Name → String
  | .str _ s => s
  | _        => ""

/-- Normalize a constant name for alpha-invariant anti-unification:
    strips private prefixes and maps per-declaration matcher helpers (`*.match_N`) to `_match`
    so identical `match` expressions across different functions share the same schema key. -/
private def normalizeConstName (nm : Name) : String :=
  let u := userDeclName nm
  let last := lastNameSegment u
  if isNumberedSuffix "match_" last then
    "_match"
  else
    u.toString

private def headSymbolOf (e : Expr) : String :=
  match stripMData e with
  | .lam _ _ _ _      => "fun"
  | .forallE _ _ _ _  => "forall"
  | .letE _ _ _ _ _   => "let"
  | .proj tyName i _  => s!"{normalizeConstName tyName}.{i}"
  | .lit (.natVal _)  => "lit.nat"
  | .lit (.strVal _)  => "lit.str"
  | .bvar _           => "bvar"
  | .fvar _           => "fvar"
  | .mvar _           => "mvar"
  | .sort _           => "Sort"
  | other             =>
    match stripMData other.getAppFn with
    | .const nm _      => normalizeConstName nm
    | .bvar _          => "bvar.app"
    | .fvar _          => "fvar.app"
    | .lam _ _ _ _     => "fun.app"
    | .proj tyName i _ => s!"{normalizeConstName tyName}.{i}"
    | _                => "expr"

private def ineligibleHeads : List String :=
  ["OfNat.ofNat", "Eq.refl", "rfl", "Sort", "forall", "bvar", "fvar", "mvar", "lit.nat", "lit.str"]

private def isEligibleHead (head : String) : Bool :=
  if head.isEmpty || ineligibleHeads.contains head then false
  else
    let seg :=
      match (head.splitOn ".").reverse with
      | last :: _ => last
      | []        => head
    !seg.startsWith "inst"

private def lookupOrInsertFree (key : String) (st : Nat × Std.HashMap String Nat) :
    String × (Nat × Std.HashMap String Nat) :=
  match st.2[key]? with
  | some idx => (s!"${idx}", st)
  | none =>
    let idx := st.1
    (s!"${idx}", (idx + 1, st.2.insert key idx))

/-- Structural recursion on `remDepth`: produces an alpha-invariant structural skeleton string
    where:
    - binder names and universe levels are erased,
    - locally bound `.bvar`s (`idx < localDepth`) retain canonical de Bruijn `#idx`,
    - free/external `.bvar`s (`idx ≥ localDepth`) and `.fvar`s are canonically renumbered
      `$0, $1, ...` in first-seen left-to-right order (true anti-unification across distinct
      outer binder scopes),
    - numeric and string literals are normalized to `#nat` / `#str`,
    - application spines are flattened so all arguments receive symmetric remaining depth, and
    - subexpressions beyond `remDepth` collapse to `_`. -/
private def alphaNormalizeGo (remDepth localDepth : Nat)
    (st : Nat × Std.HashMap String Nat) (e : Expr) :
    String × (Nat × Std.HashMap String Nat) :=
  match remDepth with
  | 0 => ("_", st)
  | d + 1 =>
    match stripMData e with
    | .bvar idx =>
      if idx < localDepth then
        (s!"#{idx}", st)
      else
        lookupOrInsertFree s!"b:{idx - localDepth}" st
    | .fvar fid =>
      lookupOrInsertFree s!"f:{fid.name}" st
    | .mvar _ => ("?m", st)
    | .sort _ => ("Sort", st)
    | .const nm _ => (s!"C:{normalizeConstName nm}", st)
    | .lit (.natVal _) => ("#nat", st)
    | .lit (.strVal _) => ("#str", st)
    | appE@(.app _ _) =>
      let fn := stripMData appE.getAppFn
      let args := appE.getAppArgs.toList
      let (sfn, st1) := alphaNormalizeGo d localDepth st fn
      let (sargsRev, st2) :=
        args.foldl (init := (([] : List String), st1)) fun (acc, curSt) arg =>
          let (sa, nextSt) := alphaNormalizeGo d localDepth curSt arg
          (sa :: acc, nextSt)
      let joined := " ".intercalate (sfn :: sargsRev.reverse)
      (s!"({joined})", st2)
    | .lam _ ty body _ =>
      let (sty, st1) := alphaNormalizeGo d localDepth st ty
      let (sbody, st2) := alphaNormalizeGo d (localDepth + 1) st1 body
      (s!"(λ:{sty}.{sbody})", st2)
    | .forallE _ ty body _ =>
      let (sty, st1) := alphaNormalizeGo d localDepth st ty
      let (sbody, st2) := alphaNormalizeGo d (localDepth + 1) st1 body
      (s!"(∀:{sty}.{sbody})", st2)
    | .letE _ ty val body _ =>
      let (sty, st1) := alphaNormalizeGo d localDepth st ty
      let (sval, st2) := alphaNormalizeGo d localDepth st1 val
      let (sbody, st3) := alphaNormalizeGo d (localDepth + 1) st2 body
      (s!"(let:{sty}={sval} in {sbody})", st3)
    | .proj tyName idx struct =>
      let (ss, st1) := alphaNormalizeGo d localDepth st struct
      (s!"(proj:{normalizeConstName tyName}.{idx} {ss})", st1)
    | .mdata _ inner =>
      alphaNormalizeGo d localDepth st inner

/-- Deterministic alpha-invariant structural skeleton of `e` bounded by `maxDepth`. -/
def alphaNormalizeSchema (maxDepth : Nat) (e : Expr) : String :=
  (alphaNormalizeGo maxDepth 0 (0, {}) e).1

/-! ### Single-pass structural subtree harvesting & dominated-cluster pruning -/

private abbrev RawCandidate := String × String × PosNat × List String × Bool

private def emitCandidate (maxDepth minNodes : Nat) (e : Expr) (total : Nat) (hPos : 0 < total)
    (children : List RawCandidate) : Nat × List RawCandidate :=
  if total ≥ minNodes then
    let head := headSymbolOf e
    if isEligibleHead head then
      let key := alphaNormalizeSchema maxDepth e
      let children' := children.map fun (k, h, n, anc, ic) => (k, h, n, key :: anc, ic)
      (total, (key, head, PosNat.ofProof total hPos, [], false) :: children')
    else
      (total, children)
  else
    (total, children)

/-- Single-pass structural recursion over `e` returning `(exprNodeCount e, candidates)`.
    Skips partial application-spine prefixes (`inAppSpine = true`) so only maximal
    application roots, lambdas, `let`-bindings, and projections are surfaced. -/
private def collectCandidatesAux (maxDepth minNodes : Nat) (inAppSpine : Bool) :
    Expr → Nat × List RawCandidate
  | .bvar _    => (1, [])
  | .fvar _    => (1, [])
  | .mvar _    => (1, [])
  | .sort _    => (1, [])
  | .const _ _ => (1, [])
  | .lit _     => (1, [])
  | e@(.app f a) =>
    let (nf, cf) := collectCandidatesAux maxDepth minNodes true f
    let (na, ca) := collectCandidatesAux maxDepth minNodes false a
    let total := 1 + nf + na
    let children := cf ++ ca
    if !inAppSpine then
      emitCandidate maxDepth minNodes e total (by omega) children
    else
      (total, children)
  | e@(.lam _ ty body _) =>
    let nt := exprNodeCount ty
    let (nb, cb) := collectCandidatesAux maxDepth minNodes false body
    let total := 1 + nt + nb
    emitCandidate maxDepth minNodes e total (by omega) cb
  | .forallE _ ty body _ =>
    (1 + exprNodeCount ty + exprNodeCount body, [])
  | e@(.letE _ ty val body _) =>
    let nt := exprNodeCount ty
    let (nv, cv) := collectCandidatesAux maxDepth minNodes false val
    let (nb, cb) := collectCandidatesAux maxDepth minNodes false body
    let total := 1 + nt + nv + nb
    emitCandidate maxDepth minNodes e total (by omega) (cv ++ cb)
  | .mdata _ inner =>
    let (ni, ci) := collectCandidatesAux maxDepth minNodes inAppSpine inner
    (1 + ni, ci)
  | e@(.proj _ _ struct) =>
    let (ns, cs) := collectCandidatesAux maxDepth minNodes false struct
    let total := 1 + ns
    emitCandidate maxDepth minNodes e total (by omega) cs

/-! ### Associative-operator and collection-pipeline chain normalization -/

private def peelAppSpineAux : Expr → List Expr → Expr × List Expr
  | .mdata _ inner, acc => peelAppSpineAux inner acc
  | .app f a,       acc => peelAppSpineAux f (a :: acc)
  | fn,             acc => (fn, acc)

private def peelAppSpine (e : Expr) : Expr × List Expr :=
  peelAppSpineAux e []

private theorem exprNodeCount_mem_peelAppSpineAux (e : Expr) (acc : List Expr)
    (x : Expr) (hx : x ∈ (peelAppSpineAux e acc).2) :
    exprNodeCount x < exprNodeCount e ∨ x ∈ acc := by
  induction e generalizing acc with
  | mdata _ inner ih =>
    simp only [peelAppSpineAux] at hx
    rcases ih acc hx with h | h
    · left; simp only [exprNodeCount]; omega
    · right; exact h
  | app f a ihf _ =>
    simp only [peelAppSpineAux] at hx
    rcases ihf (a :: acc) hx with h | h
    · left; simp only [exprNodeCount]; omega
    · simp only [List.mem_cons] at h
      rcases h with rfl | hacc
      · left; simp only [exprNodeCount]; omega
      · right; exact hacc
  | _ =>
    simp only [peelAppSpineAux] at hx
    right; exact hx

private theorem exprNodeCount_mem_peelAppSpine (e x : Expr)
    (hx : x ∈ (peelAppSpine e).2) :
    exprNodeCount x < exprNodeCount e := by
  rcases exprNodeCount_mem_peelAppSpineAux e [] x hx with h | h
  · exact h
  · cases h

private def isStructProjectionExpr : Expr → Bool
  | .mdata _ inner   => isStructProjectionExpr inner
  | .lam _ _ body _  => isStructProjectionExpr body
  | .proj _ _ arg    =>
    match stripMData arg with
    | .bvar 0 => true
    | _       => false
  | _                => false

private def isStructProjectionFn (env : Environment) (nm : Name) : Bool :=
  match env.find? nm with
  | some (.defnInfo dv) => isStructProjectionExpr dv.value
  | _                   => false

private def hasLocalBVar (localDepth : Nat) : Expr → Bool
  | .bvar idx        => idx < localDepth
  | .app f a         => hasLocalBVar localDepth f || hasLocalBVar localDepth a
  | .lam _ d b _     => hasLocalBVar localDepth d || hasLocalBVar (localDepth + 1) b
  | .forallE _ d b _ => hasLocalBVar localDepth d || hasLocalBVar (localDepth + 1) b
  | .letE _ t v b _  =>
    hasLocalBVar localDepth t || hasLocalBVar localDepth v || hasLocalBVar (localDepth + 1) b
  | .mdata _ inner   => hasLocalBVar localDepth inner
  | .proj _ _ s      => hasLocalBVar localDepth s
  | _                => false

private def isInstanceOrLitHead (nm : Name) : Bool :=
  let seg := lastNameSegment (userDeclName nm)
  seg.startsWith "inst" || nm == ``OfNat.ofNat

/-- Structural recursion on `remDepth`: normalizes an associative-chain operand or
    pipeline step function into a canonical schema where locally bound `.bvar`s keep
    `#idx`, while free variables, field projections of free variables, typeclass
    instances, and literals collapse to canonical leaf holes. -/
private def chainLeafSchema (env : Environment) (remDepth localDepth : Nat) (e : Expr) : String :=
  match remDepth with
  | 0 => "_"
  | d + 1 =>
    match stripMData e with
    | .bvar idx => if idx < localDepth then s!"#{idx}" else "_"
    | .fvar _ => "_"
    | .mvar _ => "?m"
    | .sort _ => "Sort"
    | .const nm _ =>
      if isInstanceOrLitHead nm then "_" else s!"C:{normalizeConstName nm}"
    | .lit (.natVal _) => "#nat"
    | .lit (.strVal _) => "#str"
    | .proj _ _ s =>
      if !hasLocalBVar localDepth s then "_"
      else s!"(proj:_ {chainLeafSchema env d localDepth s})"
    | appE@(.app _ _) =>
      let (fn, args) := peelAppSpine appE
      match fn with
      | .const nm _ =>
        if isInstanceOrLitHead nm then
          "_"
        else if isStructProjectionFn env nm && !hasLocalBVar localDepth appE then
          "_"
        else
          let sfn := s!"C:{normalizeConstName nm}"
          let sargs := args.map (chainLeafSchema env d localDepth)
          s!"({" ".intercalate (sfn :: sargs)})"
      | _ =>
        let sfn := chainLeafSchema env d localDepth fn
        let sargs := args.map (chainLeafSchema env d localDepth)
        s!"({" ".intercalate (sfn :: sargs)})"
    | .lam _ ty body _ =>
      let sty := chainLeafSchema env d localDepth ty
      let sbody := chainLeafSchema env d (localDepth + 1) body
      s!"(λ:{sty}.{sbody})"
    | .forallE _ ty body _ =>
      let sty := chainLeafSchema env d localDepth ty
      let sbody := chainLeafSchema env d (localDepth + 1) body
      s!"(∀:{sty}.{sbody})"
    | .letE _ ty val body _ =>
      let sty := chainLeafSchema env d localDepth ty
      let sval := chainLeafSchema env d localDepth val
      let sbody := chainLeafSchema env d (localDepth + 1) body
      s!"(let:{sty}={sval} in {sbody})"
    | .mdata _ inner => chainLeafSchema env d localDepth inner

private def matchAssocOp (e : Expr) :
    Option (String × { x : Expr // exprNodeCount x < exprNodeCount e } ×
      { x : Expr // exprNodeCount x < exprNodeCount e }) :=
  match hsp : peelAppSpine e with
  | (.const nm _, args) =>
    have hMem : ∀ x, x ∈ args → exprNodeCount x < exprNodeCount e := fun x hx =>
      exprNodeCount_mem_peelAppSpine e x (by rw [hsp]; exact hx)
    if nm == ``HAppend.hAppend then
      match args with
      | [_, _, resTy, _, lhs, rhs] =>
        let tag := s!"append[{alphaNormalizeSchema 4 resTy}]"
        some (tag, ⟨lhs, hMem lhs (by simp)⟩, ⟨rhs, hMem rhs (by simp)⟩)
      | _ => none
    else if nm == ``Append.append then
      match args with
      | [resTy, _, lhs, rhs] =>
        let tag := s!"append[{alphaNormalizeSchema 4 resTy}]"
        some (tag, ⟨lhs, hMem lhs (by simp)⟩, ⟨rhs, hMem rhs (by simp)⟩)
      | _ => none
    else if nm == ``List.append then
      match args with
      | [elemTy, lhs, rhs] =>
        let tag := s!"append[(C:List {alphaNormalizeSchema 4 elemTy})]"
        some (tag, ⟨lhs, hMem lhs (by simp)⟩, ⟨rhs, hMem rhs (by simp)⟩)
      | _ => none
    else if nm == ``Array.append then
      match args with
      | [elemTy, lhs, rhs] =>
        let tag := s!"append[(C:Array {alphaNormalizeSchema 4 elemTy})]"
        some (tag, ⟨lhs, hMem lhs (by simp)⟩, ⟨rhs, hMem rhs (by simp)⟩)
      | _ => none
    else if nm == ``String.append then
      match args with
      | [lhs, rhs] =>
        some ("append[C:String]", ⟨lhs, hMem lhs (by simp)⟩, ⟨rhs, hMem rhs (by simp)⟩)
      | _ => none
    else
      none
  | _ => none

private def flattenAssocOperands (targetTag : String) (e : Expr) :
    List { x : Expr // exprNodeCount x ≤ exprNodeCount e } :=
  match matchAssocOp e with
  | some (tag, ⟨lhs, hL⟩, ⟨rhs, hR⟩) =>
    if tag == targetTag then
      let leftOps := (flattenAssocOperands targetTag lhs).map fun ⟨x, hx⟩ =>
        ⟨x, Nat.le_trans hx (Nat.le_of_lt hL)⟩
      let rightOps := (flattenAssocOperands targetTag rhs).map fun ⟨x, hx⟩ =>
        ⟨x, Nat.le_trans hx (Nat.le_of_lt hR)⟩
      leftOps ++ rightOps
    else
      [⟨e, Nat.le_refl _⟩]
  | none => [⟨e, Nat.le_refl _⟩]
termination_by exprNodeCount e

private def matchPipeStage (e : Expr) :
    Option (String × { x : Expr // exprNodeCount x < exprNodeCount e } ×
      { x : Expr // exprNodeCount x < exprNodeCount e }) :=
  match hsp : peelAppSpine e with
  | (.const nm _, args) =>
    have hMem : ∀ x, x ∈ args → exprNodeCount x < exprNodeCount e := fun x hx =>
      exprNodeCount_mem_peelAppSpine e x (by rw [hsp]; exact hx)
    if nm == ``List.map || nm == ``List.flatMap || nm == ``List.filterMap ||
       nm == ``Array.map || nm == ``Array.flatMap then
      match args with
      | [_, _, stepFn, xs] =>
        some (normalizeConstName nm, ⟨stepFn, hMem stepFn (by simp)⟩, ⟨xs, hMem xs (by simp)⟩)
      | _ => none
    else if nm == ``List.filter then
      match args with
      | [_, predFn, xs] =>
        some (normalizeConstName nm, ⟨predFn, hMem predFn (by simp)⟩, ⟨xs, hMem xs (by simp)⟩)
      | _ => none
    else if nm == ``Array.filter then
      match args with
      | [_, predFn, xs, _, _] =>
        some (normalizeConstName nm, ⟨predFn, hMem predFn (by simp)⟩, ⟨xs, hMem xs (by simp)⟩)
      | _ => none
    else if nm == ``Array.filterMap then
      match args with
      | [_, _, stepFn, xs, _, _] =>
        some (normalizeConstName nm, ⟨stepFn, hMem stepFn (by simp)⟩, ⟨xs, hMem xs (by simp)⟩)
      | _ => none
    else
      none
  | _ => none

private def peelPipelineStages (e : Expr) :
    List (String × { x : Expr // exprNodeCount x < exprNodeCount e }) ×
      { x : Expr // exprNodeCount x ≤ exprNodeCount e } :=
  match matchPipeStage e with
  | some (stageName, ⟨stepFn, hStep⟩, ⟨xs, hXs⟩) =>
    let (innerStages, ⟨base, hBase⟩) := peelPipelineStages xs
    let liftedStages := innerStages.map fun (sn, ⟨sf, hsf⟩) =>
      (sn, ⟨sf, Nat.lt_trans hsf hXs⟩)
    (liftedStages ++ [(stageName, ⟨stepFn, hStep⟩)], ⟨base, Nat.le_trans hBase (Nat.le_of_lt hXs)⟩)
  | none => ([], ⟨e, Nat.le_refl _⟩)
termination_by exprNodeCount e

private def isPipeEligible (stages : List (String × Expr)) : Bool :=
  match stages with
  | []          => false
  | [(_, sf)]   => exprNodeCount sf ≥ 6
  | _ :: _ :: _ => true

/-- Canonical chain schema for a maximal associative append chain (`≥ 3` flattened
    operands) or collection pipeline (`List.map`/`List.filter`/`List.flatMap`/
    `List.filterMap` and `Array.*` equivalents), abstracting varying leaf variables
    and structure field projections to `_`. -/
def normalizeChainSchema (env : Environment) (e : Expr) : Option (String × String) :=
  match matchAssocOp e with
  | some (tag, ⟨lhs, _⟩, ⟨rhs, _⟩) =>
    let ops := (flattenAssocOperands tag lhs).map (·.val) ++
      (flattenAssocOperands tag rhs).map (·.val)
    if ops.length ≥ 3 then
      let opSchemas := ops.map (chainLeafSchema env 4 0)
      let key := s!"chain:{tag}({ops.length}: {", ".intercalate opSchemas})"
      some (key, "chain:append")
    else
      none
  | none =>
    match matchPipeStage e with
    | some (stageName, ⟨stepFn, _⟩, ⟨xs, _⟩) =>
      let (innerStages, _) := peelPipelineStages xs
      let allStages := innerStages.map (fun (sn, sf) => (sn, sf.val)) ++ [(stageName, stepFn)]
      if isPipeEligible allStages then
        let stageStrs := allStages.map fun (sn, sf) =>
          s!"{sn}[{chainLeafSchema env 4 0 sf}]"
        let key := s!"chain:pipe({" |> ".intercalate stageStrs})"
        some (key, "chain:pipe")
      else
        none
    | none => none

/-- Every `Lean.Expr` contains at least one AST node. -/
theorem exprNodeCount_pos (e : Expr) : 0 < exprNodeCount e := by
  cases e <;> simp only [exprNodeCount] <;> omega

private def collectChainCandidates (env : Environment) (maxDepth minNodes : Nat)
    (inAppSpine : Bool) (e : Expr) : List RawCandidate :=
  match e with
  | .bvar _ | .fvar _ | .mvar _ | .sort _ | .const _ _ | .lit _ | .forallE _ _ _ _ => []
  | .lam _ _ body _ =>
    collectChainCandidates env maxDepth minNodes false body
  | .letE _ _ val body _ =>
    collectChainCandidates env maxDepth minNodes false val ++
    collectChainCandidates env maxDepth minNodes false body
  | .mdata _ inner =>
    collectChainCandidates env maxDepth minNodes inAppSpine inner
  | .proj _ _ s =>
    collectChainCandidates env maxDepth minNodes false s
  | .app f a =>
    if inAppSpine then
      collectChainCandidates env maxDepth minNodes true f ++
      collectChainCandidates env maxDepth minNodes false a
    else
      match matchAssocOp (.app f a) with
      | some (tag, ⟨lhs, hL⟩, ⟨rhs, hR⟩) =>
        let leftOps := (flattenAssocOperands tag lhs).map fun ⟨x, hx⟩ =>
          ⟨x, Nat.lt_of_le_of_lt hx hL⟩
        let rightOps := (flattenAssocOperands tag rhs).map fun ⟨x, hx⟩ =>
          ⟨x, Nat.lt_of_le_of_lt hx hR⟩
        let ops : List { x : Expr // exprNodeCount x < exprNodeCount (.app f a) } := leftOps ++ rightOps
        let childCands := ops.flatMap fun ⟨op, _⟩ =>
          collectChainCandidates env maxDepth minNodes false op
        if ops.length ≥ 3 then
          let total := exprNodeCount (.app f a)
          if total ≥ minNodes then
            let opSchemas := ops.map fun ⟨op, _⟩ => chainLeafSchema env 4 0 op
            let key := s!"chain:{tag}({ops.length}: {", ".intercalate opSchemas})"
            let exactKey := alphaNormalizeSchema maxDepth (.app f a)
            let childCands' := childCands.map fun (k, h, n, anc, ic) => (k, h, n, key :: anc, ic)
            (key, "chain:append", PosNat.ofProof total (exprNodeCount_pos (.app f a)), [exactKey], true) :: childCands'
          else
            childCands
        else
          childCands
      | none =>
        match matchPipeStage (.app f a) with
        | some (stageName, ⟨stepFn, hStep⟩, ⟨xs, hXs⟩) =>
          let (innerStages, ⟨base, hBase⟩) := peelPipelineStages xs
          let allStages : List (String × { x : Expr // exprNodeCount x < exprNodeCount (.app f a) }) :=
            innerStages.map (fun (sn, ⟨sf, hsf⟩) => (sn, ⟨sf, Nat.lt_trans hsf hXs⟩)) ++
            [(stageName, ⟨stepFn, hStep⟩)]
          have : exprNodeCount base < exprNodeCount (.app f a) := Nat.lt_of_le_of_lt hBase hXs
          let stageChildCands := allStages.flatMap fun (_, ⟨sf, _⟩) =>
            collectChainCandidates env maxDepth minNodes false sf
          let baseChildCands := collectChainCandidates env maxDepth minNodes false base
          let childCands := stageChildCands ++ baseChildCands
          let rawStages := allStages.map fun (sn, sf) => (sn, sf.val)
          if isPipeEligible rawStages then
            let total := exprNodeCount (.app f a)
            if total ≥ minNodes then
              let stageStrs := rawStages.map fun (sn, sf) =>
                s!"{sn}[{chainLeafSchema env 4 0 sf}]"
              let key := s!"chain:pipe({" |> ".intercalate stageStrs})"
              let exactKey := alphaNormalizeSchema maxDepth (.app f a)
              let childCands' := childCands.map fun (k, h, n, anc, ic) => (k, h, n, key :: anc, ic)
              (key, "chain:pipe", PosNat.ofProof total (exprNodeCount_pos (.app f a)), [exactKey], true) :: childCands'
            else
              childCands
          else
            childCands
        | none =>
          collectChainCandidates env maxDepth minNodes true f ++
          collectChainCandidates env maxDepth minNodes false a
termination_by exprNodeCount e
decreasing_by
  all_goals
    first
    | assumption
    | (simp only [exprNodeCount]; omega)

/-! ### Repeated `structure` field-bundle detection (pure `env.constants`, `loadExts := false` safe) -/

private def stripParamWrapper : Expr → Expr
  | .mdata _ inner => stripParamWrapper inner
  | e@(.app (.app (.const nm _) ty) _) =>
    if nm == ``optParam || nm == ``autoParam then stripParamWrapper ty else e
  | e => e

private def extractCtorFieldsGo (skip rem : Nat) : Expr → List (Name × Expr)
  | .mdata _ inner => extractCtorFieldsGo skip rem inner
  | .forallE binderName dom body _ =>
    match skip with
    | s + 1 => extractCtorFieldsGo s rem body
    | 0 =>
      match rem with
      | 0     => []
      | r + 1 => (binderName, dom) :: extractCtorFieldsGo 0 r body
  | _ => []

private def extractStructFields (env : Environment) (iv : InductiveVal) :
    List (String × String) :=
  if iv.numIndices != 0 then
    []
  else
    match iv.ctors with
    | [ctorName] =>
      match env.find? ctorName with
      | some (.ctorInfo cv) =>
        let rawFields := extractCtorFieldsGo cv.numParams cv.numFields cv.type
        rawFields.filterMap fun (bName, dom) =>
          if bName.isAnonymous || bName.hasMacroScopes then
            none
          else
            let fn := lastNameSegment (userDeclName bName)
            if fn.isEmpty || fn.startsWith "_" then
              none
            else
              let tySchema := alphaNormalizeSchema defaultSchemaDepth (stripParamWrapper dom)
              some (fn, tySchema)
      | _ => []
    | _ => []

private def camelPrefixSplitsGo (revPfx : List Char) : List Char → List (String × String)
  | [] => []
  | c :: rest =>
    let here :=
      match revPfx with
      | [] => []
      | prev :: _ =>
        if c.isUpper && !prev.isUpper then
          [(String.ofList revPfx.reverse, String.ofList (c.toLower :: rest))]
        else if c == '_' then
          match rest with
          | []     => []
          | _ :: _ => [(String.ofList revPfx.reverse, String.ofList rest)]
        else
          []
    here ++ camelPrefixSplitsGo (c :: revPfx) rest

private def camelPrefixSplits (fieldName : String) : List (String × String) :=
  camelPrefixSplitsGo [] fieldName.toList

private def fieldSigKey (fn ty : String) : String :=
  s!"{fn}:{ty}"

private abbrev FieldMap := Std.HashMap String (String × String)
private abbrev StructViews := NonEmptyText × FieldMap × List FieldMap

private def buildStructViews (minFields : Nat) (structName : NonEmptyText)
    (fields : List (String × String)) : StructViews :=
  let exactMap : FieldMap :=
    fields.foldl (init := {}) fun m (fn, ty) => m.insert (fieldSigKey fn ty) (fn, ty)
  let pfxGroups : Std.HashMap String FieldMap :=
    fields.foldl (init := {}) fun gm (fn, ty) =>
      (camelPrefixSplits fn).foldl (init := gm) fun gm' (pfx, stem) =>
        let fm :=
          match gm'[pfx]? with
          | some existing => existing
          | none          => {}
        gm'.insert pfx (fm.insert (fieldSigKey stem ty) (stem, ty))
  let qualifiedPfxMaps : List FieldMap :=
    ((pfxGroups.toList.filter fun (_, fm) => fm.size ≥ minFields).mergeSort
      fun a b => a.1 ≤ b.1).map (·.2)
  (structName, exactMap, exactMap :: qualifiedPfxMaps)

private def collectTargetStructViews (env : Environment) (targetModules : List Name)
    (minFields : Nat) : List StructViews :=
  let modSet : Std.HashSet Name := targetModules.foldl (fun s m => s.insert m) {}
  let raw := foldConstants env ([] : List (Name × Name × List (String × String))) fun acc nm ci =>
    match moduleNameOf env nm with
    | some mn =>
      if modSet.contains mn && !isAuxDeclName nm then
        match ci with
        | .inductInfo iv =>
          let fields := extractStructFields env iv
          if fields.length ≥ minFields then (nm, mn, fields) :: acc else acc
        | _ => acc
      else acc
    | none => acc
  let sorted := raw.mergeSort fun a b =>
    let am := a.2.1.toString
    let bm := b.2.1.toString
    if am != bm then am < bm else a.1.toString ≤ b.1.toString
  sorted.map fun (nm, _mn, fields) =>
    buildStructViews minFields (toNonEmptyOr "<struct>" (userDeclName nm).toString) fields

private def dedupSortedTexts (xs : List NonEmptyText) : List NonEmptyText :=
  let sorted := xs.mergeSort fun a b => a.raw ≤ b.raw
  (sorted.foldl (init := (({} : Std.HashSet String), ([] : List NonEmptyText))) fun (seen, acc) x =>
    if seen.contains x.raw then (seen, acc)
    else (seen.insert x.raw, x :: acc)).2.reverse

private def structBundleOrder (a b : StructFieldBundleOpportunity) : Bool :=
  match compare b.estimatedSavings.val a.estimatedSavings.val with
  | .lt => true
  | .gt => false
  | .eq =>
    match compare b.bundleFields.val a.bundleFields.val with
    | .lt => true
    | .gt => false
    | .eq =>
      match compare b.occurrences.val a.occurrences.val with
      | .lt => true
      | .gt => false
      | .eq => a.bundleKey.raw ≤ b.bundleKey.raw

/-- Detect repeated multi-field bundles shared across `≥ 2` distinct `structure`
    declarations in `targetModules` (pure `env.constants` inspection; works with
    `loadExts := false`). Matches both exact `(fieldName, typeSchema)` intersections
    and uniform per-structure camelCase/snake_case prefix strips, deduplicates clusters
    across all supporting structures, prunes strictly dominated sub-bundles, and returns
    at most `maxOpportunities` opportunities ranked by `estimatedSavings` descending. -/
def analyzeStructFieldBundles (env : Environment) (targetModules : List Name)
    (minBundleFields : Nat := 2) (maxOpportunities : Nat := 25) :
    List StructFieldBundleOpportunity :=
  let minF := max 1 minBundleFields
  let views := collectTargetStructViews env targetModules minF
  let candMap : Std.HashMap String (List (String × String)) :=
    views.foldl (init := {}) fun acc (nmA, exactA, _) =>
      let exactEntries := exactA.toList
      views.foldl (init := acc) fun acc1 (nmB, _, allViewsB) =>
        if nmA.raw == nmB.raw then
          acc1
        else
          allViewsB.foldl (init := acc1) fun acc2 viewB =>
            let common := exactEntries.filter fun (k, _) => viewB.contains k
            if common.length ≥ minF then
              let sortedFields :=
                (common.map (·.2)).mergeSort fun x y =>
                  if x.1 != y.1 then x.1 < y.1 else x.2 ≤ y.2
              let bKey := "; ".intercalate (sortedFields.map fun (fn, ty) => fieldSigKey fn ty)
              acc2.insert bKey sortedFields
            else
              acc2
  let supported : List (String × List (String × String) × List NonEmptyText) :=
    candMap.toList.filterMap fun (bKey, bFields) =>
      let supporters :=
        views.filterMap fun (nm, _, allViews) =>
          if allViews.any fun fm => bFields.all fun (fn, ty) => fm.contains (fieldSigKey fn ty) then
            some nm
          else
            none
      if supporters.length ≥ 2 && bFields.length ≥ minF then
        some (bKey, bFields, supporters)
      else
        none
  let isSubBundleDominated (bFields : List (String × String)) (sup : List NonEmptyText) : Bool :=
    supported.any fun (_, otherFields, otherSup) =>
      bFields.length < otherFields.length &&
      bFields.all (fun f => otherFields.contains f) &&
      sup.all (fun s => otherSup.contains s)
  let surviving : List StructFieldBundleOpportunity :=
    supported.filterMap fun (bKey, bFields, sup) =>
      if hLen : 0 < bFields.length then
        if hOcc : 2 ≤ sup.length then
          if isSubBundleDominated bFields sup then
            none
          else
            let fieldSpecs := bFields.map fun (fn, ty) =>
              { fieldName  := toNonEmptyOr "<field>" fn
                typeSchema := toNonEmptyOr "<type>" ty }
            some {
              bundleKey        := toNonEmptyOr "<bundle>" bKey
              fields           := fieldSpecs
              bundleFields     := PosNat.ofProof bFields.length hLen
              occurrences      := PosNat.ofProof sup.length (by omega)
              estimatedSavings := FiniteCount.saturate (structBundleSavingsCalc sup.length bFields.length)
              sampleStructures := (dedupSortedTexts sup).take 10
            }
        else none
      else none
  (surviving.mergeSort structBundleOrder).take maxOpportunities

private def opportunityOrder (a b : AbstractionOpportunity) : Bool :=
  match compare b.estimatedSavings.val a.estimatedSavings.val with
  | .lt => true
  | .gt => false
  | .eq =>
    match compare b.subtreeNodes.val a.subtreeNodes.val with
    | .lt => true
    | .gt => false
    | .eq =>
      match compare b.occurrences.val a.occurrences.val with
      | .lt => true
      | .gt => false
      | .eq =>
        match compare a.headSymbol.raw b.headSymbol.raw with
        | .lt => true
        | .gt => false
        | .eq => a.schemaKey.raw ≤ b.schemaKey.raw

private def declTupleOrder (a b : Name × Name × Expr × Expr) : Bool :=
  let am := a.2.1.toString
  let bm := b.2.1.toString
  if am != bm then am < bm else a.1.toString ≤ b.1.toString

/-- Collect deterministic user `defnInfo` / `thmInfo` declarations in `targetModules`. -/
private def collectTargetDecls (env : Environment) (targetModules : List Name) :
    List (Name × Name × Expr × Expr) :=
  let modSet : Std.HashSet Name := targetModules.foldl (fun s m => s.insert m) {}
  let raw := foldConstants env ([] : List (Name × Name × Expr × Expr)) fun acc nm ci =>
    match moduleNameOf env nm with
    | some mn =>
      if modSet.contains mn && !isAuxDeclName nm then
        match ci with
        | .defnInfo dv => (nm, mn, dv.value, dv.type) :: acc
        | .thmInfo tv  => (nm, mn, tv.value, tv.type) :: acc
        | _            => acc
      else acc
    | none => acc
  raw.mergeSort declTupleOrder

/-- Per-declaration elaborated complexity breakdown for all user declarations in `targetModules`. -/
def analyzeDeclComplexities (env : Environment) (targetModules : List Name) :
    List DeclComplexity :=
  (collectTargetDecls env targetModules).map fun (nm, mn, val, ty) =>
    { declName   := toNonEmptyOr "<decl>" (userDeclName nm).toString
      moduleName := toNonEmptyOr "<module>" mn.toString
      valueNodes := FiniteCount.saturate (exprNodeCount val)
      typeNodes  := FiniteCount.saturate (exprNodeCount ty) }

/-- Analyze elaborated `Lean.Expr` complexity and surface ranked `AbstractionOpportunity`
    clusters across all user `defnInfo` and `thmInfo` declarations in `targetModules`.
    - Skips compiler/recursor auxiliary declarations (`_cstage*`, `rec`, `casesOn`,
      `noConfusion`, `mk.inj*`, `match_N`, `eq_N`, `proof_N`, etc.).
    - Prunes sub-subtrees strictly dominated by a larger repeated enclosing subtree.
    - Returns deterministic top `maxOpportunities` clusters ranked by
      `estimatedSavings = (occurrences - 1) * subtreeNodes` descending. -/
def analyzeEnvironmentComplexity (env : Environment) (targetModules : List Name)
    (minSubtreeNodes : Nat := 12) (maxOpportunities : Nat := 25) :
    ElaborationComplexityReport :=
  let decls := collectTargetDecls env targetModules
  let (totalVal, totalTy, groups) :=
    decls.foldl
      (init := (0, 0,
        ({} : Std.HashMap String (String × PosNat × Nat × List (List String) × List NonEmptyText × Bool))))
      fun (accVal, accTy, gmap) (nm, _mn, val, ty) =>
        let declText := toNonEmptyOr "<decl>" (userDeclName nm).toString
        let (vNodes, exactCands) := collectCandidatesAux defaultSchemaDepth minSubtreeNodes false val
        let chainCands := collectChainCandidates env defaultSchemaDepth minSubtreeNodes false val
        let cands := exactCands ++ chainCands
        let tNodes := exprNodeCount ty
        let gmap' :=
          cands.foldl (init := gmap) fun gm (key, head, nodes, anc, isChain) =>
            match gm[key]? with
            | none =>
              gm.insert key (head, nodes, 1, [anc], [declText], isChain)
            | some (h0, n0, occ, ancs, dls, ic0) =>
              let bestNodes := if nodes.val < n0.val then nodes else n0
              gm.insert key (h0, bestNodes, occ + 1, anc :: ancs, declText :: dls, ic0 && isChain)
        (accVal + vNodes, accTy + tNodes, gmap')
  let repeatedList :=
    groups.toList.filter fun (_, (_, _, occ, _, _, _)) => occ ≥ 2
  let repeatedMap : Std.HashMap String (Nat × Nat) :=
    repeatedList.foldl (init := {}) fun m (k, (_, nodes, occ, _, _, _)) =>
      m.insert k (occ, nodes.val)
  let isStrictlyDominated (k : String) (nodesVal occ : Nat) (isChain : Bool)
      (ancLists : List (List String)) : Bool :=
    match ancLists with
    | [] => false
    | firstAnc :: restAncs =>
      firstAnc.any fun parent =>
        parent != k &&
        (match repeatedMap[parent]? with
         | some (pOcc, pNodes) =>
           let sizeDom := if isChain then pNodes ≥ nodesVal else pNodes > nodesVal
           pOcc ≥ occ && sizeDom && restAncs.all (fun lst => lst.contains parent)
         | none => false)
  let surviving : List AbstractionOpportunity :=
    repeatedList.filterMap fun (key, (head, nodes, occ, ancLists, dls, isChain)) =>
      if hOcc : 2 ≤ occ then
        if isStrictlyDominated key nodes.val occ isChain ancLists then
          none
        else
          let occPos := PosNat.ofProof occ (by omega)
          let savings := FiniteCount.saturate (estimatedSavingsCalc occ nodes.val)
          let samples := (dedupSortedTexts dls).take 10
          some {
            schemaKey        := toNonEmptyOr "_" key
            headSymbol       := toNonEmptyOr "expr" head
            subtreeNodes     := nodes
            occurrences      := occPos
            estimatedSavings := savings
            sampleDecls      := samples
          }
      else none
  let sortedOpps := (surviving.mergeSort opportunityOrder).take maxOpportunities
  let structBundles := analyzeStructFieldBundles env targetModules 2 maxOpportunities
  { totalDecls                := FiniteCount.saturate decls.length
    totalValueNodes           := FiniteCount.saturate totalVal
    totalTypeNodes            := FiniteCount.saturate totalTy
    opportunities             := sortedOpps
    structBundleOpportunities := structBundles }

/-! ### Kernel theorems (standard axioms only, zero `sorry`) -/

@[simp] theorem exprNodeCount_bvar (i : Nat) : exprNodeCount (.bvar i) = 1 := rfl
@[simp] theorem exprNodeCount_const (nm : Name) (lvls : List Level) :
    exprNodeCount (.const nm lvls) = 1 := rfl
@[simp] theorem exprNodeCount_app (f a : Expr) :
    exprNodeCount (.app f a) = 1 + exprNodeCount f + exprNodeCount a := rfl
@[simp] theorem exprNodeCount_mdata (m : MData) (b : Expr) :
    exprNodeCount (.mdata m b) = 1 + exprNodeCount b := rfl

/-- Stripping outer `.mdata` wrappers never increases `exprNodeCount`. -/
theorem exprNodeCount_stripMData_le (e : Expr) :
    exprNodeCount (stripMData e) ≤ exprNodeCount e := by
  induction e with
  | mdata _ inner ih =>
    simp only [stripMData, exprNodeCount]
    omega
  | _ => exact Nat.le_refl _

@[simp] theorem estimatedSavingsCalc_def (occ nodes : Nat) :
    estimatedSavingsCalc occ nodes = (occ - 1) * nodes := rfl

/-- Estimated deduplication savings never exceed the total node footprint across all occurrences. -/
theorem estimatedSavings_le_total (occ nodes : Nat) :
    estimatedSavingsCalc occ nodes ≤ occ * nodes := by
  unfold estimatedSavingsCalc
  exact Nat.mul_le_mul_right nodes (Nat.sub_le occ 1)

/-- Estimated deduplication savings are monotone in both occurrence count and subtree size. -/
theorem estimatedSavings_monotone {occ1 occ2 nodes1 nodes2 : Nat}
    (hOcc : occ1 ≤ occ2) (hNodes : nodes1 ≤ nodes2) :
    estimatedSavingsCalc occ1 nodes1 ≤ estimatedSavingsCalc occ2 nodes2 := by
  unfold estimatedSavingsCalc
  exact Nat.mul_le_mul (Nat.sub_le_sub_right hOcc 1) hNodes

/-- Any repeated non-empty subtree (`occ ≥ 2`, `nodes > 0`) yields strictly positive savings. -/
theorem estimatedSavings_pos {occ nodes : Nat} (hOcc : 2 ≤ occ) (hNodes : 0 < nodes) :
    0 < estimatedSavingsCalc occ nodes := by
  unfold estimatedSavingsCalc
  exact Nat.mul_pos (by omega) hNodes

/-- `analyzeEnvironmentComplexity` is purely deterministic: equal inputs produce identical reports. -/
theorem analyzeEnvironmentComplexity_deterministic
    (env1 env2 : Environment) (mods1 mods2 : List Name)
    (min1 min2 max1 max2 : Nat)
    (hEnv : env1 = env2) (hMods : mods1 = mods2)
    (hMin : min1 = min2) (hMax : max1 = max2) :
    analyzeEnvironmentComplexity env1 mods1 min1 max1 =
      analyzeEnvironmentComplexity env2 mods2 min2 max2 := by
  subst hEnv; subst hMods; subst hMin; subst hMax
  rfl

/-- Returned abstraction opportunities are bounded by `maxOpportunities`. -/
theorem analyzeEnvironmentComplexity_opportunities_le
    (env : Environment) (targetModules : List Name)
    (minSubtreeNodes maxOpportunities : Nat) :
    (analyzeEnvironmentComplexity env targetModules minSubtreeNodes maxOpportunities).opportunities.length ≤
      maxOpportunities := by
  unfold analyzeEnvironmentComplexity
  exact List.length_take_le _ _

@[simp] theorem structBundleSavingsCalc_def (occ fields : Nat) :
    structBundleSavingsCalc occ fields = (occ - 1) * fields := rfl

/-- Estimated struct-bundle factoring savings never exceed the total field footprint. -/
theorem structBundleSavings_le_total (occ fields : Nat) :
    structBundleSavingsCalc occ fields ≤ occ * fields := by
  unfold structBundleSavingsCalc
  exact Nat.mul_le_mul_right fields (Nat.sub_le occ 1)

/-- Estimated struct-bundle factoring savings are monotone in both occurrence count and bundle width. -/
theorem structBundleSavings_monotone {occ1 occ2 fields1 fields2 : Nat}
    (hOcc : occ1 ≤ occ2) (hFields : fields1 ≤ fields2) :
    structBundleSavingsCalc occ1 fields1 ≤ structBundleSavingsCalc occ2 fields2 := by
  unfold structBundleSavingsCalc
  exact Nat.mul_le_mul (Nat.sub_le_sub_right hOcc 1) hFields

/-- Any repeated non-empty field bundle (`occ ≥ 2`, `fields > 0`) yields strictly positive savings. -/
theorem structBundleSavings_pos {occ fields : Nat} (hOcc : 2 ≤ occ) (hFields : 0 < fields) :
    0 < structBundleSavingsCalc occ fields := by
  unfold structBundleSavingsCalc
  exact Nat.mul_pos (by omega) hFields

/-- `analyzeStructFieldBundles` is purely deterministic: equal inputs produce identical opportunities. -/
theorem analyzeStructFieldBundles_deterministic
    (env1 env2 : Environment) (mods1 mods2 : List Name)
    (min1 min2 max1 max2 : Nat)
    (hEnv : env1 = env2) (hMods : mods1 = mods2)
    (hMin : min1 = min2) (hMax : max1 = max2) :
    analyzeStructFieldBundles env1 mods1 min1 max1 =
      analyzeStructFieldBundles env2 mods2 min2 max2 := by
  subst hEnv; subst hMods; subst hMin; subst hMax
  rfl

/-- Returned struct field-bundle opportunities are bounded by `maxOpportunities`. -/
theorem analyzeStructFieldBundles_bounded
    (env : Environment) (targetModules : List Name)
    (minBundleFields maxOpportunities : Nat) :
    (analyzeStructFieldBundles env targetModules minBundleFields maxOpportunities).length ≤
      maxOpportunities := by
  unfold analyzeStructFieldBundles
  exact List.length_take_le _ _

end AspergillusV2.ExprCompression
