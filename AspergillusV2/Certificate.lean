import Lean
import AspergillusV2.Types.NonEmpty
import AspergillusV2.Types.Values
import AspergillusV2.Types.Values.Count
import AspergillusV2.KernelEnv
import AspergillusV2.TypeDoctrine

/-!
  Pure transitive specification-preservation certificate (`AspergillusV2.Certificate`,
  `INV-CERT-01`).

  - Tier 1 (`verifyProtectedClosure`): deterministic check over `baseEnv` and `candEnv` proving
    every protected theorem `T`:
    1. exists in both `baseEnv` and `candEnv`,
    2. depends only on axioms in `standardAxioms ∩ baseAxioms(T)` (blocking `Lean.ofReduceBool`,
       `sorryAx`, and new custom axioms),
    3. keeps every constant transitively reachable from `T`'s elaborated `type` (expanding both
       `type` and `value` of helper constants) α-identical between `baseEnv` and `candEnv`
       (blocking Residual Channel 2: silent helper-definition weakening while surface theorem
       text stays unchanged), and
    4. keeps `T`'s elaborated `type` α-identical OR carries a Tier-2 `BridgeWitness` whose
       `baseType`/`candType`/`levelParams` match `T` exactly.
  - Pure structural α-equality (`alphaEqLevel`, `alphaEqExpr`, `constantInfoAlphaEq`) avoids
    opaque `@[extern]` `Expr.eqv` so reflexivity and acceptance characterization are proved
    entirely inside the Lean kernel with standard axioms only.
  - Zero `IO`, zero `Lean.Json`, zero `partial`, zero `unsafe`, zero `sorry`, zero fuel,
    zero `!`/`getD`/`panic*`, zero raw primitives in domain structures, `loadExts := false`-safe.
-/

namespace AspergillusV2.Certificate

open Lean
open AspergillusV2.Types
open AspergillusV2.Types.Values
open AspergillusV2.KernelEnv
open AspergillusV2.TypeDoctrine

/-! ### Section 1: Closed Domain Types (Zero Raw Primitives) -/

/-- Reason a declaration is protected against specification weakening. -/
inductive ProtectedRootReason where
  | enforcesLedger
  | specModule
  | exportedTargetApi
  deriving Repr, BEq, DecidableEq

/-- One protected theorem or specification root identified by its exact kernel `Name`. -/
structure ProtectedRoot where
  name   : Name
  reason : ProtectedRootReason
  deriving Repr, BEq, DecidableEq

/-- Transitive type-dependency closure computed from `baseEnv` for a list of protected roots. -/
structure ProtectedClosure where
  roots   : List ProtectedRoot
  members : List Name
  deriving Repr, BEq, DecidableEq

/-- Verified Tier-2 strong-form entailment bridge minted strictly after
    `Lean.Kernel.Environment.replay` checks `bridgeName : candType → baseSnapType`
    under standard axioms only. Stores the exact elaborated `baseType`, `candType`,
    and universe level parameters so a witness minted for one pair can never be
    replayed against a weakened statement. -/
structure BridgeWitness where
  private mk ::
  rootName        : Name
  bridgeName      : Name
  baseLevelParams : List Name
  candLevelParams : List Name
  baseType        : Expr
  candType        : Expr
  deriving Repr

/-- Closed certificate failure diagnostics. -/
inductive CertFailure where
  | missingProtectedDecl (rootName : Name) (detail : NonEmptyText)
  | alteredReachableDef  (rootName : Name) (declName : Name) (detail : NonEmptyText)
  | unentailedStatement  (rootName : Name) (detail : NonEmptyText)
  | axiomWeakened        (rootName : Name) (axiomName : Name) (detail : NonEmptyText)
  | replayFailed         (rootName : Name) (detail : NonEmptyText)
  deriving Repr, BEq, DecidableEq

/-- Closed certificate verdict: exact match, Tier-2 kernel-replayed bridge, or non-empty refusal. -/
inductive CertVerdict where
  | unchangedExact
  | entailedByBridge (witnesses : NonEmpty BridgeWitness)
  | refused          (failures : NonEmpty CertFailure)
  deriving Repr

namespace CertVerdict

def isAccepted : CertVerdict → Bool
  | .unchangedExact     => true
  | .entailedByBridge _ => true
  | .refused _          => false

def code : CertVerdict → String
  | .unchangedExact     => "unchangedExact"
  | .entailedByBridge _ => "entailedByBridge"
  | .refused _          => "refused"

end CertVerdict

/-- Input supplying a Tier-2 strong-form entailment bridge proving `Cand.T → _BaseSnap.T`. -/
inductive BridgeSource where
  | proofExpr   (bridgeName : Name) (proof : Expr)
  | proofSource (bridgeName : Name) (source : NonEmptyText)

namespace BridgeSource

def bridgeName : BridgeSource → Name
  | .proofExpr n _   => n
  | .proofSource n _ => n

end BridgeSource

namespace CertFailure

def rootName : CertFailure → Name
  | .missingProtectedDecl r _ => r
  | .alteredReachableDef r _ _ => r
  | .unentailedStatement r _  => r
  | .axiomWeakened r _ _      => r
  | .replayFailed r _         => r

def kindCode : CertFailure → NonEmptyText
  | .missingProtectedDecl .. => NonEmptyText.ofLiteral "missingProtectedDecl"
  | .alteredReachableDef ..  => NonEmptyText.ofLiteral "alteredReachableDef"
  | .unentailedStatement ..  => NonEmptyText.ofLiteral "unentailedStatement"
  | .axiomWeakened ..        => NonEmptyText.ofLiteral "axiomWeakened"
  | .replayFailed ..         => NonEmptyText.ofLiteral "replayFailed"

def detail : CertFailure → NonEmptyText
  | .missingProtectedDecl _ d => d
  | .alteredReachableDef _ _ d => d
  | .unentailedStatement _ d  => d
  | .axiomWeakened _ _ d      => d
  | .replayFailed _ d         => d

end CertFailure

/-! ### Section 2: Pure Structural α-Equality (Zero Opaque `@[extern]`) -/

/-- Structural equality on universe `Level`s (pure, transparent to the kernel). -/
def alphaEqLevel : Level → Level → Bool
  | .zero,        .zero        => true
  | .succ u1,     .succ u2     => alphaEqLevel u1 u2
  | .max a1 b1,   .max a2 b2   => alphaEqLevel a1 a2 && alphaEqLevel b1 b2
  | .imax a1 b1,  .imax a2 b2  => alphaEqLevel a1 a2 && alphaEqLevel b1 b2
  | .param n1,    .param n2    => n1 == n2
  | .mvar id1,    .mvar id2    => id1.name == id2.name
  | _,            _            => false

@[simp] theorem alphaEqLevel_refl : ∀ u : Level, alphaEqLevel u u = true
  | .zero      => rfl
  | .succ u    => by simp [alphaEqLevel, alphaEqLevel_refl u]
  | .max a b   => by simp [alphaEqLevel, alphaEqLevel_refl a, alphaEqLevel_refl b]
  | .imax a b  => by simp [alphaEqLevel, alphaEqLevel_refl a, alphaEqLevel_refl b]
  | .param _   => by simp [alphaEqLevel]
  | .mvar _    => by simp [alphaEqLevel]

/-- Structural equality on lists of universe `Level`s. -/
def alphaEqLevels : List Level → List Level → Bool
  | [],      []      => true
  | x :: xs, y :: ys => alphaEqLevel x y && alphaEqLevels xs ys
  | _,       _       => false

@[simp] theorem alphaEqLevels_refl : ∀ us : List Level, alphaEqLevels us us = true
  | []      => rfl
  | _ :: xs => by simp [alphaEqLevels, alphaEqLevels_refl xs]

/-- Structural equality on Lean literals. -/
def alphaEqLiteral : Literal → Literal → Bool
  | .natVal n1, .natVal n2 => n1 == n2
  | .strVal s1, .strVal s2 => s1 == s2
  | _,          _          => false

@[simp] theorem alphaEqLiteral_refl : ∀ l : Literal, alphaEqLiteral l l = true
  | .natVal _ => by simp [alphaEqLiteral]
  | .strVal _ => by simp [alphaEqLiteral]

/-- Pure structural α-equality on `Expr`: peels `.mdata` and ignores binder names,
    `BinderInfo`, and `letE` `nondep` annotations while comparing de Bruijn indices,
    constants, universe levels, literals, projections, and subexpressions strictly.
    Terminates on `exprSize a + exprSize b` (zero fuel, zero `partial`, zero opaque externs). -/
def alphaEqExpr (a b : Expr) : Bool :=
  match a, b with
  | .mdata _ a', b0 => alphaEqExpr a' b0
  | a0, .mdata _ b' => alphaEqExpr a0 b'
  | .bvar i1, .bvar i2 => i1 == i2
  | .fvar id1, .fvar id2 => id1.name == id2.name
  | .mvar id1, .mvar id2 => id1.name == id2.name
  | .sort u1, .sort u2 => alphaEqLevel u1 u2
  | .const n1 us1, .const n2 us2 => n1 == n2 && alphaEqLevels us1 us2
  | .app f1 x1, .app f2 x2 => alphaEqExpr f1 f2 && alphaEqExpr x1 x2
  | .lam _ d1 e1 _, .lam _ d2 e2 _ => alphaEqExpr d1 d2 && alphaEqExpr e1 e2
  | .forallE _ d1 e1 _, .forallE _ d2 e2 _ => alphaEqExpr d1 d2 && alphaEqExpr e1 e2
  | .letE _ t1 v1 e1 _, .letE _ t2 v2 e2 _ =>
    alphaEqExpr t1 t2 && alphaEqExpr v1 v2 && alphaEqExpr e1 e2
  | .lit l1, .lit l2 => alphaEqLiteral l1 l2
  | .proj sn1 i1 s1, .proj sn2 i2 s2 => sn1 == sn2 && i1 == i2 && alphaEqExpr s1 s2
  | _, _ => false
termination_by exprSize a + exprSize b
decreasing_by
  all_goals simp_wf
  all_goals simp only [exprSize]
  all_goals omega

private theorem alphaEqExpr_mdata_left (d : MData) (a b : Expr) :
    alphaEqExpr (.mdata d a) b = alphaEqExpr a b := by
  rw [alphaEqExpr]

private theorem alphaEqExpr_mdata_right (d : MData) (a b : Expr) :
    alphaEqExpr a (.mdata d b) = alphaEqExpr a b := by
  induction a with
  | mdata d' a' ih =>
    rw [alphaEqExpr_mdata_left, ih, alphaEqExpr_mdata_left]
  | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | app _ _
  | lam _ _ _ _ | forallE _ _ _ _ | letE _ _ _ _ _ | lit _ | proj _ _ _ =>
    rw [alphaEqExpr]
    simp

/-- Reflexivity of `alphaEqExpr` proved purely inside the Lean kernel. -/
@[simp] theorem alphaEqExpr_refl (e : Expr) : alphaEqExpr e e = true := by
  induction e with
  | bvar _ => simp [alphaEqExpr]
  | fvar _ => simp [alphaEqExpr]
  | mvar _ => simp [alphaEqExpr]
  | sort _ => simp [alphaEqExpr]
  | const _ _ => simp [alphaEqExpr]
  | lit _ => simp [alphaEqExpr]
  | mdata d inner ih =>
    rw [alphaEqExpr_mdata_left, alphaEqExpr_mdata_right, ih]
  | app _ _ ihf iha => simp [alphaEqExpr, ihf, iha]
  | lam _ _ _ _ ihd ihb => simp [alphaEqExpr, ihd, ihb]
  | forallE _ _ _ _ ihd ihb => simp [alphaEqExpr, ihd, ihb]
  | letE _ _ _ _ _ iht ihv ihb => simp [alphaEqExpr, iht, ihv, ihb]
  | proj _ _ _ ihs => simp [alphaEqExpr, ihs]

private def alphaEqRecRule (r1 r2 : RecursorRule) : Bool :=
  r1.ctor == r2.ctor && r1.nfields == r2.nfields && alphaEqExpr r1.rhs r2.rhs

private theorem alphaEqRecRule_refl (r : RecursorRule) : alphaEqRecRule r r = true := by
  cases r; simp [alphaEqRecRule]

private def alphaEqRecRules : List RecursorRule → List RecursorRule → Bool
  | [],      []      => true
  | x :: xs, y :: ys => alphaEqRecRule x y && alphaEqRecRules xs ys
  | _,       _       => false

private theorem alphaEqRecRules_refl : ∀ rs : List RecursorRule, alphaEqRecRules rs rs = true
  | []      => rfl
  | x :: xs => by simp [alphaEqRecRules, alphaEqRecRule_refl x, alphaEqRecRules_refl xs]

/-- Structural α-equality on kernel `ConstantInfo` records. Compares:
    - level parameters, elaborated `type`, and safety for every constant;
    - elaborated `value` for `.defnInfo` and `.opaqueInfo` (so silent helper-definition
      weakening is always detected even when the surface theorem type is unchanged);
    - inductive arities, constructor lists, recursion/nested flags, and recursor rule RHSs
      for `.inductInfo`, `.ctorInfo`, and `.recInfo`. -/
def constantInfoAlphaEq : ConstantInfo → ConstantInfo → Bool
  | .axiomInfo a, .axiomInfo b =>
    a.levelParams == b.levelParams && alphaEqExpr a.type b.type && a.isUnsafe == b.isUnsafe
  | .defnInfo a, .defnInfo b =>
    a.levelParams == b.levelParams && alphaEqExpr a.type b.type &&
      alphaEqExpr a.value b.value && a.safety == b.safety
  | .thmInfo a, .thmInfo b =>
    a.levelParams == b.levelParams && alphaEqExpr a.type b.type
  | .opaqueInfo a, .opaqueInfo b =>
    a.levelParams == b.levelParams && alphaEqExpr a.type b.type &&
      alphaEqExpr a.value b.value && a.isUnsafe == b.isUnsafe
  | .quotInfo a, .quotInfo b =>
    a.levelParams == b.levelParams && alphaEqExpr a.type b.type && a.kind == b.kind
  | .inductInfo a, .inductInfo b =>
    a.levelParams == b.levelParams && alphaEqExpr a.type b.type &&
      a.numParams == b.numParams && a.numIndices == b.numIndices &&
      a.all == b.all && a.ctors == b.ctors &&
      a.numNested == b.numNested && a.isRec == b.isRec &&
      a.isUnsafe == b.isUnsafe && a.isReflexive == b.isReflexive
  | .ctorInfo a, .ctorInfo b =>
    a.levelParams == b.levelParams && alphaEqExpr a.type b.type &&
      a.induct == b.induct && a.cidx == b.cidx &&
      a.numParams == b.numParams && a.numFields == b.numFields && a.isUnsafe == b.isUnsafe
  | .recInfo a, .recInfo b =>
    a.levelParams == b.levelParams && alphaEqExpr a.type b.type &&
      a.all == b.all && a.numParams == b.numParams && a.numIndices == b.numIndices &&
      a.numMotives == b.numMotives && a.numMinors == b.numMinors &&
      alphaEqRecRules a.rules b.rules && a.k == b.k && a.isUnsafe == b.isUnsafe
  | _, _ => false

@[simp] theorem constantInfoAlphaEq_refl (ci : ConstantInfo) :
    constantInfoAlphaEq ci ci = true := by
  cases ci with
  | axiomInfo a  => simp [constantInfoAlphaEq]
  | defnInfo a   =>
    rcases a with ⟨cv, val, hints, safety, all⟩
    cases safety <;> simp [constantInfoAlphaEq] <;> decide
  | thmInfo a    => simp [constantInfoAlphaEq]
  | opaqueInfo a => simp [constantInfoAlphaEq]
  | quotInfo a   =>
    rcases a with ⟨cv, kind⟩
    cases kind <;> simp [constantInfoAlphaEq] <;> decide
  | inductInfo a => simp [constantInfoAlphaEq]
  | ctorInfo a   => simp [constantInfoAlphaEq]
  | recInfo a    => simp [constantInfoAlphaEq, alphaEqRecRules_refl]

/-- True iff `w` matches the exact root name, universe parameters, `baseType`, and `candType`. -/
def BridgeWitness.matches (w : BridgeWitness) (rootName : Name)
    (baseInfo candInfo : ConstantInfo) : Bool :=
  w.rootName == rootName &&
  w.baseLevelParams == baseInfo.levelParams &&
  w.candLevelParams == candInfo.levelParams &&
  alphaEqExpr w.baseType baseInfo.type &&
  alphaEqExpr w.candType candInfo.type

/-- Mint a `BridgeWitness` strictly after `Lean.Kernel.Environment.replay` succeeds and
    standard-axiom verification passes on the replayed bridge constant. -/
def BridgeWitness.mintAfterReplay (rootName bridgeName : Name)
    (baseLevelParams candLevelParams : List Name) (baseType candType : Expr) : BridgeWitness :=
  { rootName, bridgeName, baseLevelParams, candLevelParams, baseType, candType }

instance : BEq BridgeWitness where
  beq a b :=
    a.rootName == b.rootName &&
    a.bridgeName == b.bridgeName &&
    a.baseLevelParams == b.baseLevelParams &&
    a.candLevelParams == b.candLevelParams &&
    alphaEqExpr a.baseType b.baseType &&
    alphaEqExpr a.candType b.candType

/-! ### Section 3: Transitive Closure & Axiom Cone (Well-Founded, Zero Fuel) -/

private def nameLe (a b : Name) : Bool := a.toString ≤ b.toString

/-- Sort and deduplicate a list of kernel `Name`s deterministically. -/
def sortUniqueNames (xs : List Name) : List Name :=
  (xs.foldl (init := (({} : Std.HashSet Name), ([] : List Name))) fun (seen, acc) n =>
    if seen.contains n then (seen, acc) else (seen.insert n, n :: acc)).2.mergeSort nameLe

/-- Collect all constants transitively reachable from `rootName`'s elaborated `type` in
    `constMap` (expanding both `type` and `value` of every helper constant reachable from the
    type, while excluding `rootName` itself unless it self-references via its type).
    Uses `KernelEnv.collectReachable` (well-founded, zero fuel). -/
def closureOfRoot (constMap : Std.HashMap Name ConstantInfo) (rootName : Name) : List Name :=
  match constMap[rootName]? with
  | none => []
  | some rootCi =>
    let typeSeeds := rootCi.type.getUsedConstantsAsSet.toList
    let reached := collectReachable constMap
      (fun _ ci => ci.getUsedConstantsAsSet.toList)
      typeSeeds
    sortUniqueNames (reached.toList.filter (· != rootName))

/-- Compute the combined `ProtectedClosure` for `roots` in `baseEnv` (zero fuel). -/
def computeProtectedClosure (baseEnv : Environment) (roots : List ProtectedRoot) :
    ProtectedClosure :=
  let baseMap := envConstMap baseEnv
  let sortedRoots := roots.mergeSort fun a b => nameLe a.name b.name
  let membersSet := sortedRoots.foldl (init := ({} : Std.HashSet Name)) fun acc r =>
    (closureOfRoot baseMap r.name).foldl (fun s n => s.insert n) acc
  { roots := sortedRoots, members := sortUniqueNames membersSet.toList }

/-- Collect every local constant transitively reachable from `roots` across both `type` and
    `value` (including `roots` themselves). Used by `temper` so proof shrinking never introduces
    a new axiom (e.g. `Classical.choice`) into a protected theorem's axiom cone. -/
def collectProtectedLocalCone (baseEnv : Environment) (roots : List ProtectedRoot)
    (localModules : List NonEmptyText) : List Name :=
  let baseMap := envConstMap baseEnv
  let localSet : Std.HashSet String := localModules.foldl (fun s m => s.insert m.raw) {}
  let seeds := roots.map (·.name)
  let reached := collectReachable baseMap
    (fun cur ci =>
      if isInModuleSet baseEnv localSet cur then ci.getUsedConstantsAsSet.toList else [])
    seeds
  sortUniqueNames reached.toList

/-- Collect every `.axiomInfo` constant transitively reachable from `rootName` in `constMap`
    (traversing both `type` and `value` of every reachable constant). Returns a sorted,
    deduplicated list. Well-founded via `KernelEnv.walkConstGraph` (zero fuel). -/
def collectReachableAxioms (constMap : Std.HashMap Name ConstantInfo) (rootName : Name) :
    List Name :=
  let axioms :=
    walkConstGraph constMap {} [(rootName, ())] ({} : Std.HashSet Name) fun _ cur info? acc =>
      match info? with
      | none => .cont acc []
      | some (.axiomInfo _) => .cont (acc.insert cur) []
      | some ci => .cont acc ci.getUsedConstantsAsSet.toList
  sortUniqueNames axioms.toList

/-- Fast single-pass reachability check over all newly introduced constants at once: visits each
    shared dependency in `constMap` at most once (instead of repeating a full graph walk per
    declaration). Returns the sorted list of non-standard axioms reachable from any seed. -/
def collectNonStandardAxiomsFromSeeds (constMap : Std.HashMap Name ConstantInfo)
    (seeds : List Name) : List Name :=
  let bad :=
    walkConstGraph constMap {} (seeds.map (·, ())) ({} : Std.HashSet Name) fun _ cur info? acc =>
      match info? with
      | none => .cont acc []
      | some (.axiomInfo _) =>
        if isStandardAxiom cur then .cont acc [] else .cont (acc.insert cur) []
      | some ci => .cont acc ci.getUsedConstantsAsSet.toList
  sortUniqueNames bad.toList

/-- Collect any unresolved constant names transitively reachable from `rootName` in `constMap`. -/
def collectUnresolvedConstants (constMap : Std.HashMap Name ConstantInfo) (rootName : Name) :
    List Name :=
  let missing :=
    walkConstGraph constMap {} [(rootName, ())] ({} : Std.HashSet Name) fun _ cur info? acc =>
      match info? with
      | none => .cont (acc.insert cur) []
      | some (.axiomInfo _) => .cont acc []
      | some ci => .cont acc ci.getUsedConstantsAsSet.toList
  sortUniqueNames missing.toList

/-- True iff every axiom in `candAxioms` is a standard Lean axiom (`propext`, `Classical.choice`,
    `Quot.sound`) AND already present in `baseAxioms`. -/
def axiomSubset (candAxioms baseAxioms : List Name) : Bool :=
  candAxioms.all fun ax => isStandardAxiom ax && baseAxioms.contains ax

/-- Collect `ProtectedRoot`s from `enforcesDeclNames` (anchored in `docs/invariants.md`) and
    optionally from exported theorems in `specModules`. -/
def collectProtectedRoots (env : Environment) (enforcesDeclNames : List Name)
    (specModules : List NonEmptyText := []) : List ProtectedRoot :=
  let constMap := envConstMap env
  let specModSet : Std.HashSet String := specModules.foldl (fun s m => s.insert m.raw) {}
  let (_, revLedger) := enforcesDeclNames.foldl
    (init := (({} : Std.HashSet Name), ([] : List ProtectedRoot))) fun (seen, acc) nm =>
      if seen.contains nm || !constMap.contains nm then (seen, acc)
      else (seen.insert nm, { name := nm, reason := .enforcesLedger } :: acc)
  let seenAfterLedger := revLedger.foldl (fun s r => s.insert r.name) ({} : Std.HashSet Name)
  let revSpec :=
    if specModSet.isEmpty then revLedger
    else
      foldConstants env revLedger fun acc nm ci =>
        match ci with
        | .thmInfo _ =>
          if !isPrivateName nm && !seenAfterLedger.contains nm && isInModuleSet env specModSet nm then
            { name := nm, reason := .specModule } :: acc
          else acc
        | _ => acc
  revSpec.mergeSort fun a b => nameLe a.name b.name

/-! ### Section 4: Tier-1 Verification (`verifyProtectedClosure`) -/

private def checkRootAxioms (baseMap candMap : Std.HashMap Name ConstantInfo) (rootName : Name) :
    List CertFailure :=
  let baseAxioms := collectReachableAxioms baseMap rootName
  let candAxioms := collectReachableAxioms candMap rootName
  let axFailures := candAxioms.filterMap fun ax =>
    if !isStandardAxiom ax then
      some (.axiomWeakened rootName ax
        (NonEmptyText.ofOr "axiom: "
          s!"protected theorem '{rootName}' depends on non-standard axiom '{ax}'"))
    else if !baseAxioms.contains ax then
      some (.axiomWeakened rootName ax
        (NonEmptyText.ofOr "axiom: "
          s!"protected theorem '{rootName}' introduced new axiom '{ax}' absent from base environment"))
    else none
  let unresolved := collectUnresolvedConstants candMap rootName
  let unresolvedFailures := unresolved.map fun u =>
    .replayFailed rootName
      (NonEmptyText.ofOr "unresolved: "
        s!"protected theorem '{rootName}' references unresolved constant '{u}' in candidate environment")
  axFailures ++ unresolvedFailures

private def checkRootClosureDefs (baseMap candMap : Std.HashMap Name ConstantInfo)
    (rootName : Name) : List CertFailure :=
  (closureOfRoot baseMap rootName).filterMap fun dep =>
    match baseMap[dep]?, candMap[dep]? with
    | some _, none =>
      some (.alteredReachableDef rootName dep
        (NonEmptyText.ofOr "closure: "
          s!"constant '{dep}' reachable from protected theorem '{rootName}' is missing in candidate environment"))
    | none, _ =>
      some (.alteredReachableDef rootName dep
        (NonEmptyText.ofOr "closure: "
          s!"constant '{dep}' reachable from protected theorem '{rootName}' is missing in base environment"))
    | some bCi, some cCi =>
      if constantInfoAlphaEq bCi cCi then none
      else
        some (.alteredReachableDef rootName dep
          (NonEmptyText.ofOr "closure: "
            s!"constant '{dep}' reachable from protected theorem '{rootName}' changed in type or value"))

/-- Verify one protected root, returning all `CertFailure`s and any matched `BridgeWitness`. -/
private def checkSingleRoot (baseMap candMap : Std.HashMap Name ConstantInfo)
    (bridges : List BridgeWitness) (root : ProtectedRoot) :
    List CertFailure × Option BridgeWitness :=
  match baseMap[root.name]?, candMap[root.name]? with
  | none, _ =>
    ([.missingProtectedDecl root.name
        (NonEmptyText.ofOr "missing: "
          s!"protected declaration '{root.name}' is absent from base environment")], none)
  | some _, none =>
    ([.missingProtectedDecl root.name
        (NonEmptyText.ofOr "missing: "
          s!"protected declaration '{root.name}' is absent from candidate environment")], none)
  | some bCi, some cCi =>
    let axFails := checkRootAxioms baseMap candMap root.name
    let defFails := checkRootClosureDefs baseMap candMap root.name
    let (stmtFails, usedBridge) :=
      if bCi.levelParams == cCi.levelParams && alphaEqExpr bCi.type cCi.type then
        ([], none)
      else
        match bridges.find? fun w => w.matches root.name bCi cCi with
        | some w => ([], some w)
        | none =>
          ([.unentailedStatement root.name
              (NonEmptyText.ofOr "statement: "
                s!"protected theorem '{root.name}' changed statement without a verified entailment bridge")],
            none)
    (axFails ++ defFails ++ stmtFails, usedBridge)

/-- Collect all `CertFailure`s and matched `BridgeWitness`es across `closure.roots`. -/
def evaluateProtectedClosure (baseEnv candEnv : Environment) (closure : ProtectedClosure)
    (bridges : List BridgeWitness := []) : List CertFailure × List BridgeWitness :=
  let baseMap := envConstMap baseEnv
  let candMap := envConstMap candEnv
  let (failsRev, witnessesRev) :=
    closure.roots.foldl (init := (([] : List CertFailure), ([] : List BridgeWitness)))
      fun (fs, ws) root =>
        let (rfs, rw?) := checkSingleRoot baseMap candMap bridges root
        let ws' := match rw? with | some w => w :: ws | none => ws
        (rfs.reverse ++ fs, ws')
  (failsRev.reverse, witnessesRev.reverse)

/-- All `CertFailure`s produced by `verifyProtectedClosure`. -/
def collectCertFailures (baseEnv candEnv : Environment) (closure : ProtectedClosure)
    (bridges : List BridgeWitness := []) : List CertFailure :=
  (evaluateProtectedClosure baseEnv candEnv closure bridges).1

/-- Classify raw failure and bridge-witness lists into a closed `CertVerdict`. -/
def classifyCertOutcome : List CertFailure → List BridgeWitness → CertVerdict
  | f :: fs, _       => .refused ⟨f, fs⟩
  | [],      w :: ws => .entailedByBridge ⟨w, ws⟩
  | [],      []      => .unchangedExact

/-- Tier-1 deterministic transitive certificate verifier.
    Enforces: INV-CERT-01 -/
def verifyProtectedClosure (baseEnv candEnv : Environment) (closure : ProtectedClosure)
    (bridges : List BridgeWitness := []) : CertVerdict :=
  let (fails, witnesses) := evaluateProtectedClosure baseEnv candEnv closure bridges
  classifyCertOutcome fails witnesses

/-! ### Section 5: Pure Base-Snapshot Constant Renaming (for Tier-2 Bridges) -/

/-- Prefix applied to snapshotted base constants when elaborating a Tier-2 bridge against a
    candidate environment whose reachable definitions diverged. -/
def baseSnapPrefix : Name := `_BaseSnap

/-- Rename every constant `nm` in `renameSet` to `baseSnapPrefix ++ nm` inside `e`. -/
def renameExprConsts (renameSet : Std.HashSet Name) : Expr → Expr
  | .const nm us =>
    let nm' := if renameSet.contains nm then baseSnapPrefix ++ nm else nm
    .const nm' us
  | .app f a => .app (renameExprConsts renameSet f) (renameExprConsts renameSet a)
  | .lam n d b bi => .lam n (renameExprConsts renameSet d) (renameExprConsts renameSet b) bi
  | .forallE n d b bi => .forallE n (renameExprConsts renameSet d) (renameExprConsts renameSet b) bi
  | .letE n t v b nd =>
    .letE n (renameExprConsts renameSet t) (renameExprConsts renameSet v)
      (renameExprConsts renameSet b) nd
  | .mdata d b => .mdata d (renameExprConsts renameSet b)
  | .proj sn idx s =>
    let sn' := if renameSet.contains sn then baseSnapPrefix ++ sn else sn
    .proj sn' idx (renameExprConsts renameSet s)
  | e => e

/-- Rename constant occurrences inside a `ConstantInfo` using `renameSet`. -/
def renameConstantInfo (renameSet : Std.HashSet Name) (ci : ConstantInfo) : ConstantInfo :=
  let rn (n : Name) : Name := if renameSet.contains n then baseSnapPrefix ++ n else n
  let re := renameExprConsts renameSet
  match ci with
  | .axiomInfo v =>
    .axiomInfo { v with name := rn v.name, type := re v.type }
  | .defnInfo v =>
    .defnInfo { v with name := rn v.name, type := re v.type, value := re v.value, all := v.all.map rn }
  | .thmInfo v =>
    .thmInfo { v with name := rn v.name, type := re v.type, value := re v.value, all := v.all.map rn }
  | .opaqueInfo v =>
    .opaqueInfo { v with name := rn v.name, type := re v.type, value := re v.value, all := v.all.map rn }
  | .quotInfo v =>
    .quotInfo { v with name := rn v.name, type := re v.type }
  | .inductInfo v =>
    .inductInfo { v with name := rn v.name, type := re v.type, all := v.all.map rn, ctors := v.ctors.map rn }
  | .ctorInfo v =>
    .ctorInfo { v with name := rn v.name, type := re v.type, induct := rn v.induct }
  | .recInfo v =>
    .recInfo { v with
      name := rn v.name
      type := re v.type
      all := v.all.map rn
      rules := v.rules.map fun r => { r with ctor := rn r.ctor, rhs := re r.rhs } }

/-- Construct a closed `CertFailure.replayFailed` diagnostic. -/
def mkReplayFailed (rootName : Name) (msg : String) : CertFailure :=
  .replayFailed rootName (NonEmptyText.ofOr "replay: " msg)

/-- Compute the set of base-closure constants that differ from `candMap` together with their
    `_BaseSnap`-prefixed snapshot `ConstantInfo` map for Tier-2 bridge replay. -/
def collectSnapshotMap
    (baseMap candMap : Std.HashMap Name ConstantInfo)
    (rootName : Name) : Std.HashSet Name × Std.HashMap Name ConstantInfo :=
  let deps := closureOfRoot baseMap rootName
  let alteredSet : Std.HashSet Name :=
    deps.foldl (init := {}) fun s dep =>
      match baseMap[dep]?, candMap[dep]? with
      | some bCi, some cCi =>
        if constantInfoAlphaEq bCi cCi then s else s.insert dep
      | some _, none => s.insert dep
      | none, _      => s
  let snapMap : Std.HashMap Name ConstantInfo :=
    alteredSet.fold (init := {}) fun acc dep =>
      match baseMap[dep]? with
      | some bCi =>
        let renamed := renameConstantInfo alteredSet bCi
        acc.insert renamed.name renamed
      | none => acc
  (alteredSet, snapMap)

/-- Verify that a replayed Tier-2 bridge introduced zero non-standard axioms, depends solely on
    standard axioms, and contains zero unresolved constant references. -/
def checkReplayedAxioms
    (postMap replayMap : Std.HashMap Name ConstantInfo)
    (rootName bridgeName : Name) : Option CertFailure :=
  let introducedBadAxiom : Option Name :=
    replayMap.toList.findSome? fun (nm, ci) =>
      match ci with
      | .axiomInfo _ => if isStandardAxiom nm then none else some nm
      | _            => none
  match introducedBadAxiom with
  | some ax =>
    some (.axiomWeakened rootName ax
      (NonEmptyText.ofOr "axiom: "
        s!"bridge '{bridgeName}' for '{rootName}' declares non-standard axiom '{ax}'"))
  | none =>
    let reachableAxioms := collectReachableAxioms postMap bridgeName
    match reachableAxioms.find? (fun ax => !isStandardAxiom ax) with
    | some ax =>
      some (.axiomWeakened rootName ax
        (NonEmptyText.ofOr "axiom: "
          s!"bridge '{bridgeName}' for '{rootName}' depends on non-standard axiom '{ax}'"))
    | none =>
      let unresolved := collectUnresolvedConstants postMap bridgeName
      match unresolved with
      | u :: _ =>
        some (mkReplayFailed rootName
          s!"bridge '{bridgeName}' references unresolved constant '{u}' after replay")
      | [] => none

/-- Collect constants present in `elabMap` that were absent from `baseMap`. -/
def collectNewConstants
    (baseMap elabMap : Std.HashMap Name ConstantInfo) : Std.HashMap Name ConstantInfo :=
  elabMap.fold (init := {}) fun acc nm ci =>
    if baseMap.contains nm then acc else acc.insert nm ci

/-! ### Section 6: Kernel Theorems (`INV-CERT-01`, Standard Axioms Only) -/

@[simp] theorem classifyCertOutcome_isAccepted_iff (fails : List CertFailure)
    (witnesses : List BridgeWitness) :
    (classifyCertOutcome fails witnesses).isAccepted = true ↔ fails = [] := by
  cases fails <;> cases witnesses <;> simp [classifyCertOutcome, CertVerdict.isAccepted]

/-- Exact acceptance characterization: `verifyProtectedClosure` accepts iff it produces zero
    `CertFailure`s across missing declarations, weakened axioms, unresolved references,
    altered reachable closure constants, and unentailed statements.
    Enforces: INV-CERT-01 -/
theorem verifyProtectedClosure_eq_ok_iff
    (baseEnv candEnv : Environment)
    (closure : ProtectedClosure)
    (bridges : List BridgeWitness) :
    (verifyProtectedClosure baseEnv candEnv closure bridges).isAccepted = true ↔
      collectCertFailures baseEnv candEnv closure bridges = [] := by
  simp [verifyProtectedClosure, collectCertFailures]

/-- Transitivity of the standard-axiom subset relation: composing two axiom-preserving refactors
    preserves standard axioms and never introduces a new axiom. -/
theorem axiomSubset_trans {a b c : List Name}
    (hab : axiomSubset a b = true) (hbc : axiomSubset b c = true) :
    axiomSubset a c = true := by
  simp only [axiomSubset, List.all_eq_true, Bool.and_eq_true, List.contains_eq_mem,
    decide_eq_true_eq] at hab hbc ⊢
  intro ax hax
  obtain ⟨hstd, hmemB⟩ := hab ax hax
  exact ⟨hstd, (hbc ax hmemB).2⟩

private theorem checkRootAxioms_self_eq_nil (m : Std.HashMap Name ConstantInfo) (rootName : Name)
    (hStd : ∀ ax ∈ collectReachableAxioms m rootName, isStandardAxiom ax = true)
    (hClosed : collectUnresolvedConstants m rootName = []) :
    checkRootAxioms m m rootName = [] := by
  unfold checkRootAxioms
  rw [hClosed]
  simp only [List.map_nil, List.append_nil, List.filterMap_eq_nil_iff]
  intro ax hax
  simp [hStd ax hax, List.contains_eq_mem, hax]

private theorem checkRootClosureDefs_self_eq_nil (m : Std.HashMap Name ConstantInfo)
    (rootName : Name)
    (hDefsClosed : ∀ dep ∈ closureOfRoot m rootName, dep ∈ m) :
    checkRootClosureDefs m m rootName = [] := by
  unfold checkRootClosureDefs
  rw [List.filterMap_eq_nil_iff]
  intro dep hdep
  have hmem : dep ∈ m := hDefsClosed dep hdep
  have hsome : (m[dep]?).isSome = true := Std.HashMap.mem_iff_isSome_getElem?.mp hmem
  cases hfind : m[dep]? with
  | none => simp [hfind] at hsome
  | some ci => simp

private theorem foldl_checkSingleRoot_self
    (m : Std.HashMap Name ConstantInfo)
    (roots : List ProtectedRoot)
    (accF : List CertFailure) (accW : List BridgeWitness)
    (hRoots : ∀ r ∈ roots, r.name ∈ m)
    (hStd : ∀ r ∈ roots, ∀ ax ∈ collectReachableAxioms m r.name, isStandardAxiom ax = true)
    (hUnres : ∀ r ∈ roots, collectUnresolvedConstants m r.name = [])
    (hDefsClosed : ∀ r ∈ roots, ∀ dep ∈ closureOfRoot m r.name, dep ∈ m) :
    roots.foldl (init := (accF, accW))
      (fun (fs, ws) root =>
        let (rfs, rw?) := checkSingleRoot m m [] root
        let ws' := match rw? with | some w => w :: ws | none => ws
        (rfs.reverse ++ fs, ws')) = (accF, accW) := by
  induction roots generalizing accF accW with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.foldl_cons]
    have hrm : r.name ∈ m := hRoots r List.mem_cons_self
    have hsome : (m[r.name]?).isSome = true := Std.HashMap.mem_iff_isSome_getElem?.mp hrm
    cases hfind : m[r.name]? with
    | none => simp [hfind] at hsome
    | some ci =>
      have hax := checkRootAxioms_self_eq_nil m r.name
        (hStd r List.mem_cons_self) (hUnres r List.mem_cons_self)
      have hdef := checkRootClosureDefs_self_eq_nil m r.name
        (hDefsClosed r List.mem_cons_self)
      have hstep : checkSingleRoot m m [] r = ([], none) := by
        simp [checkSingleRoot, hfind, hax, hdef]
      rw [hstep]
      exact ih accF accW
        (fun x hx => hRoots x (List.mem_cons_of_mem _ hx))
        (fun x hx => hStd x (List.mem_cons_of_mem _ hx))
        (fun x hx => hUnres x (List.mem_cons_of_mem _ hx))
        (fun x hx => hDefsClosed x (List.mem_cons_of_mem _ hx))

/-- Reflexivity: comparing an environment to itself with all protected roots present, resolved,
    and using standard axioms only always yields `.unchangedExact`. -/
theorem verifyProtectedClosure_refl
    (env : Environment)
    (closure : ProtectedClosure)
    (hRoots : ∀ r ∈ closure.roots, r.name ∈ envConstMap env)
    (hStd : ∀ r ∈ closure.roots, ∀ ax ∈ collectReachableAxioms (envConstMap env) r.name,
      isStandardAxiom ax = true)
    (hUnres : ∀ r ∈ closure.roots, collectUnresolvedConstants (envConstMap env) r.name = [])
    (hDefsClosed : ∀ r ∈ closure.roots, ∀ dep ∈ closureOfRoot (envConstMap env) r.name,
      dep ∈ envConstMap env) :
    verifyProtectedClosure env env closure [] = .unchangedExact := by
  unfold verifyProtectedClosure evaluateProtectedClosure
  dsimp only
  rw [foldl_checkSingleRoot_self (envConstMap env) closure.roots [] [] hRoots hStd hUnres hDefsClosed]
  rfl

end AspergillusV2.Certificate
