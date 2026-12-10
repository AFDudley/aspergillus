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

/-- Aggregated elaborated-`Expr` complexity and top ranked abstraction opportunities. -/
structure ElaborationComplexityReport where
  totalDecls      : FiniteCount
  totalValueNodes : FiniteCount
  totalTypeNodes  : FiniteCount
  opportunities   : List AbstractionOpportunity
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

private abbrev RawCandidate := String × String × PosNat × List String

private def emitCandidate (maxDepth minNodes : Nat) (e : Expr) (total : Nat) (hPos : 0 < total)
    (children : List RawCandidate) : Nat × List RawCandidate :=
  if total ≥ minNodes then
    let head := headSymbolOf e
    if isEligibleHead head then
      let key := alphaNormalizeSchema maxDepth e
      let children' := children.map fun (k, h, n, anc) => (k, h, n, key :: anc)
      (total, (key, head, PosNat.ofProof total hPos, []) :: children')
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

private def dedupSortedTexts (xs : List NonEmptyText) : List NonEmptyText :=
  let sorted := xs.mergeSort fun a b => a.raw ≤ b.raw
  (sorted.foldl (init := (({} : Std.HashSet String), ([] : List NonEmptyText))) fun (seen, acc) x =>
    if seen.contains x.raw then (seen, acc)
    else (seen.insert x.raw, x :: acc)).2.reverse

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
        ({} : Std.HashMap String (String × PosNat × Nat × List (List String) × List NonEmptyText))))
      fun (accVal, accTy, gmap) (nm, _mn, val, ty) =>
        let declText := toNonEmptyOr "<decl>" (userDeclName nm).toString
        let (vNodes, cands) := collectCandidatesAux defaultSchemaDepth minSubtreeNodes false val
        let tNodes := exprNodeCount ty
        let gmap' :=
          cands.foldl (init := gmap) fun gm (key, head, nodes, anc) =>
            match gm[key]? with
            | none =>
              gm.insert key (head, nodes, 1, [anc], [declText])
            | some (h0, n0, occ, ancs, dls) =>
              let bestNodes := if nodes.val < n0.val then nodes else n0
              gm.insert key (h0, bestNodes, occ + 1, anc :: ancs, declText :: dls)
        (accVal + vNodes, accTy + tNodes, gmap')
  let repeatedList :=
    groups.toList.filter fun (_, (_, _, occ, _, _)) => occ ≥ 2
  let repeatedMap : Std.HashMap String (Nat × Nat) :=
    repeatedList.foldl (init := {}) fun m (k, (_, nodes, occ, _, _)) =>
      m.insert k (occ, nodes.val)
  let isStrictlyDominated (k : String) (nodesVal occ : Nat) (ancLists : List (List String)) : Bool :=
    match ancLists with
    | [] => false
    | firstAnc :: restAncs =>
      firstAnc.any fun parent =>
        parent != k &&
        (match repeatedMap[parent]? with
         | some (pOcc, pNodes) =>
           pOcc ≥ occ && pNodes > nodesVal && restAncs.all (fun lst => lst.contains parent)
         | none => false)
  let surviving : List AbstractionOpportunity :=
    repeatedList.filterMap fun (key, (head, nodes, occ, ancLists, dls)) =>
      if hOcc : 2 ≤ occ then
        if isStrictlyDominated key nodes.val occ ancLists then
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
  { totalDecls      := FiniteCount.saturate decls.length
    totalValueNodes := FiniteCount.saturate totalVal
    totalTypeNodes  := FiniteCount.saturate totalTy
    opportunities   := sortedOpps }

/-! ### Kernel theorems (standard axioms only, zero `sorry`) -/

@[simp] theorem exprNodeCount_bvar (i : Nat) : exprNodeCount (.bvar i) = 1 := rfl
@[simp] theorem exprNodeCount_const (nm : Name) (lvls : List Level) :
    exprNodeCount (.const nm lvls) = 1 := rfl
@[simp] theorem exprNodeCount_app (f a : Expr) :
    exprNodeCount (.app f a) = 1 + exprNodeCount f + exprNodeCount a := rfl
@[simp] theorem exprNodeCount_mdata (m : MData) (b : Expr) :
    exprNodeCount (.mdata m b) = 1 + exprNodeCount b := rfl

/-- Every `Lean.Expr` contains at least one AST node. -/
theorem exprNodeCount_pos (e : Expr) : 0 < exprNodeCount e := by
  cases e <;> simp only [exprNodeCount] <;> omega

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

end AspergillusV2.ExprCompression
