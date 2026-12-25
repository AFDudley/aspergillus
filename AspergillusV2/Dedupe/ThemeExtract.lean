import Lean
import AspergillusV2.Types.Values
import AspergillusV2.Types.Values.Count
import AspergillusV2.KernelEnv
import AspergillusV2.Dedupe

/-!
  Pure whole-codebase coupled `(def + theorem)` Theme Extractor
  (`AspergillusV2.Dedupe.ThemeExtract`).

  Reuses the single authoritative `DedupeIR` lowering (`AspergillusV2.Dedupe`) and bounded
  top-down `Stitch` abstraction engine (`AspergillusV2.Dedupe.Stitch`) to extract:
  1. Per-module and cross-module coupled `(def + companion theorem)` motifs:
     - Runs `Stitch.analyzeStitchAbstractions` over Channel A `parametric` `DedupeIR` bodies.
     - Enforces a proof-carrying semantic-head witness (`skeletonHasSemanticHead = true`) so
       bare grammar/wrapper noise is unrepresentable by construction.
     - Enforces `≥ 2` distinct `def` members (`membersGeTwo`) so single-def self-repetitions
       are excluded by construction.
     - Joins each `def` cluster against the `Lean.Environment` declaration dependency graph to
       attach every companion theorem referencing those `def`s and rank by coupled DAG size.
  2. Closed repeated `have`/`let` proposition fragments (`RepeatedHaveTheme`) mined purely from
     elaborated `thmInfo.value` `Expr.letE` nodes (zero `IO`, zero `InfoTree`, zero external
     tools).

  Invariants:
  - Zero `IO`, zero `Lean.Json`, zero `partial`, zero `unsafe`, zero `sorry`, zero fuel,
    zero `!`/`getD`/`headD`/`getLastD`/`getDM`/`panic*`/`outOfBounds`, zero raw primitives in
    any `structure` or `inductive` field, standard axioms only.
-/

namespace AspergillusV2.Dedupe.ThemeExtract

open Lean
open AspergillusV2.Types.Values
open AspergillusV2.KernelEnv
open AspergillusV2.Dedupe
open AspergillusV2.Dedupe.AntiUnify
open AspergillusV2.Dedupe.Stitch

/-! ### Section 1: Closed Domain Types (Zero Raw Primitives) -/

/-- Default minimum DAG node count for a computational `def` to enter Theme Extraction. -/
def defaultMinThemeDefNodes : Nat := 12

/-- Default minimum concrete subtree DAG nodes for Stitch theme seeding (filters 4-node
    trivial type/application fragments). -/
def defaultMinThemeSubtreeNodes : Nat := 8

/-- Default minimum proposition DAG node count for a closed `have`/`let` proof fragment. -/
def defaultMinHavePropNodes : Nat := 6

/-- Default maximum Stitch extraction rounds per module. -/
def defaultPerModuleRounds : Nat := 8

/-- Default maximum Stitch extraction rounds for the global cross-module pass. -/
def defaultCrossModuleRounds : Nat := 12

/-- Scope of an extracted coupled `(def + theorem)` motif. -/
inductive ThemeScope where
  | intraModule (moduleName : NonEmptyText)
  | crossModule (moduleCount : PosNat)
  deriving Repr, BEq, DecidableEq

/-- Structural witness that an extracted `LggSkeleton` carries at least one non-trivial
    semantic head (eliminating bare grammar/wrapper noise by construction). -/
inductive ThemeSemanticWitness where
  | constHead (constName : Name)
  | projHead (structName : Name)
  | matchHead
  | selfRecHead
  deriving Repr, BEq, DecidableEq

namespace ThemeSemanticWitness

/-- Deterministic string tag for JSON/text rendering. -/
def code : ThemeSemanticWitness → String
  | .constHead nm => s!"const:{nm}"
  | .projHead nm  => s!"proj:{nm}"
  | .matchHead    => "match"
  | .selfRecHead  => "selfRec"

end ThemeSemanticWitness

/-- One companion theorem coupled to a `def` motif via the `Lean.Environment` dependency graph. -/
structure CoupledTheoremRef where
  thmMember       : CloneMember
  thmDagNodes     : PosNat
  matchedDefCount : PosNat
  deriving Repr, BEq, DecidableEq

/-- Check whether a constant name is a substantive semantic head (excluding bare structural
    or monadic/type-name plumbing that matches unrelated functions). -/
def isSemanticConstName (nm : Name) : Bool :=
  nm != ``id &&
  nm != ``Eq.refl &&
  nm != ``OfNat.ofNat &&
  nm != ``Pure.pure &&
  nm != ``Bind.bind &&
  nm != ``Seq.seq &&
  nm != ``PUnit &&
  nm != ``Unit &&
  nm != ``PUnit.unit &&
  nm != ``Unit.unit &&
  nm != ``BEq &&
  nm != ``BEq.beq &&
  nm != ``HAppend.hAppend &&
  nm != ``Prod.mk &&
  nm != ``List.cons &&
  nm != ``List.nil &&
  nm != ``Bool.true &&
  nm != ``Bool.false &&
  nm != ``Nat &&
  nm != ``String &&
  nm != ``Bool &&
  nm != ``Char

/-- Extract a structural `ThemeSemanticWitness` from one `SkeletonNodeKind` if present. -/
def nodeKindSemanticWitness? : SkeletonNodeKind → Option ThemeSemanticWitness
  | .ir (.constRef nm) =>
    if isSemanticConstName nm then some (.constHead nm) else none
  | .ir (.proj s _ _) => some (.projHead s)
  | .ir (.matchCases _ _ _) => some .matchHead
  | .ir (.selfRec _) => some .selfRecHead
  | _ => none

/-- Find the first semantic-head witness inside an `LggSkeleton`. -/
def findSemanticWitness? (skel : LggSkeleton) : Option ThemeSemanticWitness :=
  skel.nodes.toList.findSome? fun n => nodeKindSemanticWitness? n.kind

/-- Boolean predicate asserting that `skel` contains at least one substantive semantic head. -/
def skeletonHasSemanticHead (skel : LggSkeleton) : Bool :=
  (findSemanticWitness? skel).isSome

/-- Proof-carrying coupled `(def + companion theorem)` motif extracted by `ThemeExtract`:
    - `membersGeTwo` guarantees ≥ 2 distinct `def` declarations share the motif.
    - `semanticWitnessOk` guarantees the skeleton carries a non-trivial semantic head.
    - `coupledTheorems` lists every theorem in `targetModules` depending on those `def`s. -/
structure CoupledMotifTheme where
  scope                : ThemeScope
  abstraction          : StitchAbstraction
  semanticWitness      : ThemeSemanticWitness
  semanticWitnessOk    : skeletonHasSemanticHead abstraction.skeleton = true
  distinctMembers      : List CloneMember
  membersGeTwo         : 2 ≤ distinctMembers.length
  defDagNodes          : PosNat
  coupledTheorems      : List CoupledTheoremRef
  coupledThmDagNodes   : FiniteCount
  totalCoupledDagNodes : PosNat

/-- One concrete closed `have`/`let` proposition occurrence inside an elaborated theorem proof. -/
structure HaveFragmentSite where
  owner        : CloneMember
  binderName   : NonEmptyText
  propDagNodes : PosNat
  deriving Repr, BEq, DecidableEq

/-- Proof-carrying closed repeated `have`/`let` proposition fragment (`≥ 2` occurrences by
    construction via `first`, `second`, `rest`). -/
structure RepeatedHaveTheme where
  propKey      : NonEmptyText
  propDagNodes : PosNat
  first        : HaveFragmentSite
  second       : HaveFragmentSite
  rest         : List HaveFragmentSite
  deriving Repr, BEq, DecidableEq

namespace RepeatedHaveTheme

/-- All occurrences belonging to `h` (always length ≥ 2 by construction). -/
def sites (h : RepeatedHaveTheme) : List HaveFragmentSite :=
  h.first :: h.second :: h.rest

@[simp] theorem sites_eq (h : RepeatedHaveTheme) :
    h.sites = h.first :: h.second :: h.rest := rfl

@[simp] theorem sites_length_eq (h : RepeatedHaveTheme) :
    h.sites.length = 2 + h.rest.length := by
  simp [sites]
  omega

/-- Number of distinct declarations containing this repeated closed `have` fragment. -/
def distinctOwnerCount (h : RepeatedHaveTheme) : Nat :=
  let seen : Std.HashSet String :=
    h.sites.foldl (init := {}) fun acc s =>
      acc.insert (s.owner.moduleName.raw ++ "." ++ s.owner.declName.raw)
  seen.size

end RepeatedHaveTheme

/-- Summary output of pure whole-codebase Theme Extraction over `Lean.Environment`. -/
structure ThemeExtractReport where
  scannedModules     : FiniteCount
  scannedCompDefs    : FiniteCount
  scannedTheorems    : FiniteCount
  intraModuleThemes  : List CoupledMotifTheme
  crossModuleThemes  : List CoupledMotifTheme
  repeatedHaveThemes : List RepeatedHaveTheme

namespace ThemeExtractReport

/-- Empty report (e.g. for repositories without Lean libraries). -/
def empty : ThemeExtractReport :=
  { scannedModules     := FiniteCount.zero
    scannedCompDefs    := FiniteCount.zero
    scannedTheorems    := FiniteCount.zero
    intraModuleThemes  := []
    crossModuleThemes  := []
    repeatedHaveThemes := [] }

end ThemeExtractReport

instance : Repr CoupledMotifTheme where
  reprPrec t _ :=
    f!"CoupledMotifTheme(scope={repr t.scope}, members={t.distinctMembers.length}, " ++
      f!"coupledThms={t.coupledTheorems.length}, totalDag={t.totalCoupledDagNodes.val})"

instance : Repr ThemeExtractReport where
  reprPrec r _ :=
    f!"ThemeExtractReport(mods={r.scannedModules.val}, defs={r.scannedCompDefs.val}, " ++
      f!"thms={r.scannedTheorems.val}, intra={r.intraModuleThemes.length}, " ++
      f!"cross={r.crossModuleThemes.length}, haves={r.repeatedHaveThemes.length})"

/-! ### Section 2: Pure Helper Functions (Structural Recursion, Zero Fuel) -/

private def memberKey (m : CloneMember) : String :=
  m.moduleName.raw ++ "::" ++ m.declName.raw

private def dedupMembers (ms : List CloneMember) : List CloneMember :=
  let (_, outRev) :=
    ms.foldl (init := (({} : Std.HashSet String), ([] : List CloneMember))) fun (seen, acc) m =>
      let k := memberKey m
      if seen.contains k then (seen, acc)
      else (seen.insert k, m :: acc)
  outRev.reverse.mergeSort cloneMemberLe

private def distinctModuleCount (ms : List CloneMember) : Nat :=
  let mods : Std.HashSet String :=
    ms.foldl (init := {}) fun s m => s.insert m.moduleName.raw
  mods.size

private def isPropHeadName (nm : Name) : Bool :=
  nm == ``Eq || nm == ``Ne || nm == ``Iff || nm == ``And || nm == ``Or ||
  nm == ``Not || nm == ``Exists || nm == ``LE.le || nm == ``LT.lt ||
  nm == ``Membership.mem

/-- Conservative syntactic check for whether a closed `letE` type expression denotes a
    proposition (`Prop`-headed arrow/forall or logical connective). Total by structural
    recursion on `e`. -/
private def isPropLikeExpr : Expr → Bool
  | .mdata _ inner => isPropLikeExpr inner
  | .forallE _ _ body _ => isPropLikeExpr body
  | .sort .zero => true
  | e =>
    match e.getAppFn with
    | .const nm _ => isPropHeadName nm
    | _ => false

/-- Alpha-normalize binder names and strip `.mdata`/universe levels to canonicalize closed
    `Prop` expressions. Total by structural recursion on `e`. -/
def alphaCanonExpr : Expr → Expr
  | .mdata _ inner => alphaCanonExpr inner
  | .const nm _ => .const nm []
  | .sort .zero => .sort .zero
  | .sort _ => .sort (.succ .zero)
  | .app f a => .app (alphaCanonExpr f) (alphaCanonExpr a)
  | .lam _ d b bi => .lam `_ (alphaCanonExpr d) (alphaCanonExpr b) bi
  | .forallE _ d b bi => .forallE `_ (alphaCanonExpr d) (alphaCanonExpr b) bi
  | .letE _ t v b nd =>
    .letE `_ (alphaCanonExpr t) (alphaCanonExpr v) (alphaCanonExpr b) nd
  | .proj s i x => .proj s i (alphaCanonExpr x)
  | e => e

/-- Collect closed `Prop`-valued `Expr.letE` nodes from an elaborated proof term in a single
    DAG-memoized structural walk (zero fuel, zero `partial`). -/
private def collectClosedPropLetsAux (minPropNodes : Nat) :
    Expr → Std.HashSet Expr × List (Name × String × Nat) →
      Std.HashSet Expr × List (Name × String × Nat)
  | e, (seen, acc) =>
    if seen.contains e then (seen, acc)
    else
      let seen1 := seen.insert e
      match e with
      | .letE nm ty val body _ =>
        let acc1 :=
          if !ty.hasLooseBVars && !ty.hasFVar && isPropLikeExpr ty then
            let sz := exprDagNodeCount ty
            if sz ≥ minPropNodes then
              let key := toString (alphaCanonExpr ty)
              (nm, key, sz) :: acc
            else acc
          else acc
        let st1 := collectClosedPropLetsAux minPropNodes val (seen1, acc1)
        collectClosedPropLetsAux minPropNodes body st1
      | .app f a =>
        let st1 := collectClosedPropLetsAux minPropNodes f (seen1, acc)
        collectClosedPropLetsAux minPropNodes a st1
      | .lam _ d b _ =>
        let st1 := collectClosedPropLetsAux minPropNodes d (seen1, acc)
        collectClosedPropLetsAux minPropNodes b st1
      | .forallE _ d b _ =>
        let st1 := collectClosedPropLetsAux minPropNodes d (seen1, acc)
        collectClosedPropLetsAux minPropNodes b st1
      | .mdata _ x => collectClosedPropLetsAux minPropNodes x (seen1, acc)
      | .proj _ _ x => collectClosedPropLetsAux minPropNodes x (seen1, acc)
      | _ => (seen1, acc)

private def isDerivedOrElimName (nm : Name) : Bool :=
  let leaf := lastNameComponent nm
  leaf == "elim" || leaf == "ctorElim" || leaf == "ctorElimType" ||
  leaf == "ctorIdx" || leaf == "recOn" || leaf == "casesOn" ||
  leaf == "brecOn" || leaf == "below" || leaf == "noConfusion" ||
  leaf == "noConfusionType" || leaf == "repr" || leaf == "decEq" ||
  leaf == "toCtorIdx"

private def isCandidateCompDef (env : Environment) (constMap : Std.HashMap Name ConstantInfo)
    (matchAuxSet instSet instUserSet : Std.HashSet Name)
    (nm : Name) (dv : DefinitionVal) : Bool :=
  let u := userName nm
  !Lean.isRecCore env nm &&
  !Lean.isAuxRecursor env nm &&
  !isDerivedOrElimName nm &&
  !u.hasMacroScopes &&
  !hasAuxComponent u &&
  !isCompilerParentInternalAux constMap nm &&
  !isCompilerSafeRecAux env nm &&
  !matchAuxSet.contains nm &&
  !hasNamePrefixIn instSet nm &&
  !hasNamePrefixIn instUserSet u &&
  !hasTypeclassReturnHead (returnTypeOf dv.type) &&
  !isPropOrTypeFormer constMap dv.type

private def isCandidateTheorem (env : Environment) (constMap : Std.HashMap Name ConstantInfo)
    (matchAuxSet : Std.HashSet Name) (nm : Name) : Bool :=
  let u := userName nm
  !u.hasMacroScopes &&
  !hasAuxComponent u &&
  !isCompilerParentInternalAux constMap nm &&
  !isCompilerSafeRecAux env nm &&
  !matchAuxSet.contains nm

private def coupledThmRefLe (a b : CoupledTheoremRef) : Bool :=
  a.thmDagNodes.val > b.thmDagNodes.val ||
  (a.thmDagNodes.val == b.thmDagNodes.val && cloneMemberLe a.thmMember b.thmMember)

private def coupledThemeLe (a b : CoupledMotifTheme) : Bool :=
  a.totalCoupledDagNodes.val > b.totalCoupledDagNodes.val ||
  (a.totalCoupledDagNodes.val == b.totalCoupledDagNodes.val &&
    a.abstraction.netSavings.val ≥ b.abstraction.netSavings.val)

private def repeatedHaveLe (a b : RepeatedHaveTheme) : Bool :=
  let scoreA := a.sites.length * a.propDagNodes.val
  let scoreB := b.sites.length * b.propDagNodes.val
  scoreA > scoreB || (scoreA == scoreB && a.propKey.raw ≤ b.propKey.raw)

/-- Total conversion from `Nat` to `PosNat` (clamping `0` to `1`). -/
def clampPosNat (n : Nat) : PosNat :=
  if h : 0 < n then PosNat.ofProof n h else PosNat.one

/-- Build one proof-carrying `CoupledMotifTheme` from a `StitchAbstraction` by verifying its
    semantic head, verifying `≥ 2` distinct `def` members, and joining against `thmByDef`. -/
private def buildCoupledTheme?
    (scope : ThemeScope)
    (abs : StitchAbstraction)
    (defDagByMember : Std.HashMap String Nat)
    (defNameByMember : Std.HashMap String Name)
    (thmByDef : Std.HashMap Name (List (CloneMember × Nat))) : Option CoupledMotifTheme :=
  match hWit : findSemanticWitness? abs.skeleton with
  | none => none
  | some wit =>
    let members := dedupMembers (abs.sites.map (·.member))
    if hLen : 2 ≤ members.length then
      let defDagSum :=
        members.foldl (init := 0) fun acc m =>
          match defDagByMember[memberKey m]? with
          | some n => acc + n
          | none   => acc
      -- Join all companion theorems referencing any member `def` of this motif.
      let thmCounts : Std.HashMap String (CloneMember × Nat × Nat) :=
        members.foldl (init := {}) fun acc m =>
          match defNameByMember[memberKey m]? with
          | none => acc
          | some dNm =>
            match thmByDef[dNm]? with
            | none => acc
            | some ts =>
              ts.foldl (init := acc) fun acc2 (tMem, tDag) =>
                let tk := memberKey tMem
                match acc2[tk]? with
                | none => acc2.insert tk (tMem, tDag, 1)
                | some (_, oldDag, cnt) => acc2.insert tk (tMem, oldDag, cnt + 1)
      let coupledThms : List CoupledTheoremRef :=
        (thmCounts.toList.map fun (_, (tMem, tDag, cnt)) =>
          { thmMember       := tMem
            thmDagNodes     := clampPosNat tDag
            matchedDefCount := clampPosNat cnt }).mergeSort coupledThmRefLe
      let thmDagSum := coupledThms.foldl (fun acc r => acc + r.thmDagNodes.val) 0
      have hSem : skeletonHasSemanticHead abs.skeleton = true := by
        unfold skeletonHasSemanticHead
        rw [hWit]
        rfl
      some {
        scope                := scope
        abstraction          := abs
        semanticWitness      := wit
        semanticWitnessOk    := hSem
        distinctMembers      := members
        membersGeTwo         := hLen
        defDagNodes          := clampPosNat defDagSum
        coupledTheorems      := coupledThms
        coupledThmDagNodes   := FiniteCount.saturate thmDagSum
        totalCoupledDagNodes := clampPosNat (defDagSum + thmDagSum)
      }
    else none

private def groupRepeatedHaves
    (rawSites : List (String × HaveFragmentSite)) : List RepeatedHaveTheme :=
  let buckets : Std.HashMap String (List HaveFragmentSite) :=
    rawSites.foldl (init := {}) fun acc (key, site) =>
      match acc[key]? with
      | none    => acc.insert key [site]
      | some xs => acc.insert key (site :: xs)
  let themes :=
    buckets.toList.filterMap fun (key, revSites) =>
      let sorted := revSites.mergeSort fun a b => cloneMemberLe a.owner b.owner
      match sorted with
      | s1 :: s2 :: rest =>
        some {
          propKey      := NonEmptyText.ofOr "<prop>" key
          propDagNodes := s1.propDagNodes
          first        := s1
          second       := s2
          rest         := rest
        }
      | _ => none
  themes.mergeSort repeatedHaveLe

/-! ### Section 3: Public Pure Entry Point (`extractThemes`) -/

/-- Run pure whole-codebase Theme Extraction over `env` for `targetModules`:
    - Lowers Channel A computational `def`s via `Dedupe.lowerCompDefParametric`.
    - Runs bounded `Stitch` per module (`intraModuleThemes`) and across all modules
      (`crossModuleThemes`, strictly `≥ 2` distinct modules).
    - Joins every motif with its coupled companion theorems from `env` and ranks by total
      coupled DAG nodes.
    - Extracts closed repeated `have`/`let` proposition fragments across all scanned theorems. -/
def extractThemes
    (env : Environment)
    (targetModules : List NonEmptyText)
    (minDefNodes : Nat := defaultMinThemeDefNodes)
    (minHavePropNodes : Nat := defaultMinHavePropNodes)
    (perModuleRounds : Nat := defaultPerModuleRounds)
    (crossModuleRounds : Nat := defaultCrossModuleRounds) : ThemeExtractReport :=
  if targetModules.isEmpty then
    { scannedModules     := FiniteCount.zero
      scannedCompDefs    := FiniteCount.zero
      scannedTheorems    := FiniteCount.zero
      intraModuleThemes  := []
      crossModuleThemes  := []
      repeatedHaveThemes := [] }
  else
    let constMap := envConstMap env
    let modSet : Std.HashSet String := targetModules.foldl (fun s m => s.insert m.raw) {}
    let matcherMap := collectMatcherInfoMap env modSet
    let matchAuxSet := collectMatchAuxSet env modSet
    let instSet := collectInstanceSet env modSet
    let instUserSet := userNameSet instSet
    let modDataMap : Std.HashMap String ModuleData :=
      (env.header.moduleNames.zip env.header.moduleData).foldl (init := {}) fun m (mn, md) =>
        m.insert mn.toString md
    let sortedMods := (targetModules.mergeSort fun a b => a.raw ≤ b.raw).eraseDups
    -- Pass 1: lower target-module computational `def`s in O(|targetDecls|) with shared maps.
    let (defCount, defItems, byMod, defDagMap, defNameMap, scannedDefNames) :=
      sortedMods.foldl
        (init := (
          0,
          ([] : List (CloneMember × DedupeIR)),
          ({} : Std.HashMap String (List (CloneMember × DedupeIR))),
          ({} : Std.HashMap String Nat),
          ({} : Std.HashMap String Name),
          ({} : Std.HashSet Name)))
        fun acc modNE =>
          match modDataMap[modNE.raw]? with
          | none => acc
          | some md =>
            md.constNames.foldl (init := acc) fun (dc, allItems, perMod, dagM, nmM, nmSet) nm =>
              match constMap[nm]? with
              | some (.defnInfo dv) =>
                if !isCandidateCompDef env constMap matchAuxSet instSet instUserSet nm dv then
                  (dc, allItems, perMod, dagM, nmM, nmSet)
                else
                  let ir := lowerCompDefParametricPrepared constMap matcherMap nm dv
                  let dagSz := (irRootDagNodes ir).val
                  if dagSz < minDefNodes then
                    (dc, allItems, perMod, dagM, nmM, nmSet)
                  else
                    let mem : CloneMember := {
                      declName   := NonEmptyText.ofOr "<def>" (userName nm).toString
                      moduleName := modNE
                    }
                    let mk := memberKey mem
                    let prevMod := match perMod[modNE.raw]? with | some xs => xs | none => []
                    (dc + 1,
                     (mem, ir) :: allItems,
                     perMod.insert modNE.raw ((mem, ir) :: prevMod),
                     dagM.insert mk dagSz,
                     nmM.insert mk nm,
                     nmSet.insert nm)
              | _ => (dc, allItems, perMod, dagM, nmM, nmSet)
    -- Pass 2: index theorem → def dependency edges and closed `have`/`let` `Prop` fragments.
    let (thmCount, thmByDef, rawHaveSites) :=
      sortedMods.foldl
        (init := (
          0,
          ({} : Std.HashMap Name (List (CloneMember × Nat))),
          ([] : List (String × HaveFragmentSite))))
        fun acc modNE =>
          match modDataMap[modNE.raw]? with
          | none => acc
          | some md =>
            md.constNames.foldl (init := acc) fun (tc, tMap, hAcc) nm =>
              match constMap[nm]? with
              | some ci@(.thmInfo tv) =>
                if !isCandidateTheorem env constMap matchAuxSet nm then
                  (tc, tMap, hAcc)
                else
                  let tMem : CloneMember := {
                    declName   := NonEmptyText.ofOr "<thm>" (userName nm).toString
                    moduleName := modNE
                  }
                  let tDag := exprDagNodeCount tv.value
                  let used := usedConstants ci
                  let tMap' :=
                    used.foldl (init := tMap) fun mAcc u =>
                      if scannedDefNames.contains u then
                        let prev := match mAcc[u]? with | some xs => xs | none => []
                        mAcc.insert u ((tMem, tDag) :: prev)
                      else mAcc
                  let (_, foundLets) := collectClosedPropLetsAux minHavePropNodes tv.value ({}, [])
                  let hAcc' :=
                    foundLets.foldl (init := hAcc) fun lAcc (bNm, key, pSz) =>
                      let site : HaveFragmentSite := {
                        owner        := tMem
                        binderName   := NonEmptyText.ofOr "have" bNm.toString
                        propDagNodes := clampPosNat pSz
                      }
                      (key, site) :: lAcc
                  (tc + 1, tMap', hAcc')
              | _ => (tc, tMap, hAcc)
    -- Pass 3a: Per-module Stitch extraction + theorem coupling.
    let intraRaw : List CoupledMotifTheme :=
      targetModules.flatMap fun modNe =>
        match byMod[modNe.raw]? with
        | none => []
        | some modItems =>
          if modItems.length < 2 then []
          else
            let sRep :=
              Stitch.analyzeStitchAbstractions modItems perModuleRounds defaultMinThemeSubtreeNodes
            sRep.abstractions.filterMap fun abs =>
              buildCoupledTheme? (.intraModule modNe) abs defDagMap defNameMap thmByDef
    -- Pass 3b: Cross-module Stitch extraction (strictly `≥ 2` distinct modules).
    let crossRaw : List CoupledMotifTheme :=
      if defItems.length < 2 || targetModules.length < 2 then []
      else
        let gRep :=
          Stitch.analyzeStitchAbstractions defItems crossModuleRounds defaultMinThemeSubtreeNodes
        gRep.abstractions.filterMap fun abs =>
          let modCnt := distinctModuleCount (abs.sites.map (·.member))
          if modCnt < 2 then none
          else
            buildCoupledTheme? (.crossModule (clampPosNat modCnt)) abs
              defDagMap defNameMap thmByDef
    { scannedModules     := FiniteCount.saturate targetModules.length
      scannedCompDefs    := FiniteCount.saturate defCount
      scannedTheorems    := FiniteCount.saturate thmCount
      intraModuleThemes  := intraRaw.mergeSort coupledThemeLe
      crossModuleThemes  := crossRaw.mergeSort coupledThemeLe
      repeatedHaveThemes := groupRepeatedHaves rawHaveSites }

/-! ### Section 4: Kernel Theorems (Standard Axioms Only, Zero `sorry`) -/

/-- Every extracted `CoupledMotifTheme` spans at least two distinct computational definitions
    by construction. -/
theorem coupledMotifTheme_members_ge_two (t : CoupledMotifTheme) :
    2 ≤ t.distinctMembers.length :=
  t.membersGeTwo

/-- Every extracted `CoupledMotifTheme` carries a verified semantic-head witness
    (bare grammar/wrapper noise is unrepresentable by construction). -/
theorem coupledMotifTheme_has_semantic_head (t : CoupledMotifTheme) :
    skeletonHasSemanticHead t.abstraction.skeleton = true :=
  t.semanticWitnessOk

/-- Every extracted `CoupledMotifTheme` satisfies positive shared nodes, positive MDL gain,
    and positive coupled DAG footprint by construction. -/
theorem coupledMotifTheme_positive_bounds (t : CoupledMotifTheme) :
    0 < t.abstraction.sharedNodes.val ∧
    0 < t.abstraction.netSavings.val ∧
    0 < t.totalCoupledDagNodes.val :=
  ⟨t.abstraction.sharedNodes.valid, t.abstraction.netSavings.valid, t.totalCoupledDagNodes.valid⟩

/-- Every extracted `RepeatedHaveTheme` has at least two occurrences by construction. -/
theorem repeatedHaveTheme_sites_ge_two (h : RepeatedHaveTheme) :
    2 ≤ h.sites.length := by
  simp

/-- Calling `extractThemes` with an empty module list returns an empty report immediately. -/
theorem extractThemes_empty_modules (env : Environment)
    (minDef minHave perR crossR : Nat) :
    let rep := extractThemes env [] minDef minHave perR crossR
    rep.intraModuleThemes = [] ∧
    rep.crossModuleThemes = [] ∧
    rep.repeatedHaveThemes = [] := by
  simp [extractThemes]

end AspergillusV2.Dedupe.ThemeExtract
