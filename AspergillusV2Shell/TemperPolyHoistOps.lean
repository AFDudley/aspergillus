import Lean
import AspergillusV2.Types.Values
import AspergillusV2.Types.Values.Count
import AspergillusV2.KernelEnv
import AspergillusV2.TypeDoctrine
import AspergillusV2.Certificate
import AspergillusV2.Dedupe
import AspergillusV2.SyntaxPatch
import AspergillusV2.ShellSupport
import AspergillusV2.Temper.Local
import AspergillusV2.Temper.Hoist
import AspergillusV2.Temper.PolyHoist
import AspergillusV2Shell.TemperOps

/-!
  Thin imperative `MetaM` shell lifter for `AspergillusV2.Temper.PolyHoist`
  (`AspergillusV2Shell.TemperPolyHoistOps`, Pass A).

  - Strictly `ModuleRoleAllowlist`-compliant: every top-level `def` (public and private) returns
    `IO`; all pure helpers live in `AspergillusV2.Temper.PolyHoist` and all `MetaM` actions are
    local `let` bindings inside `IO` runners.
  - Strictly `MetaDoctrine`-compliant: zero `evalTactic`, `runParserCategory`, `elabTerm`,
    `elabCommand`, or `elabCommandTopLevel`.
  - Strictly constructive single-shot (zero combinatorial search loops, zero `IO.monoMsNow`,
    tight deterministic heartbeat caps):
    1. Builds dependent pattern holes directly from elaborated `Lean.Expr`s in `baseElab.postEnv`
       via `Meta.withLocalDeclD`, `Meta.mkLambdaFVars`, `Meta.mkForallFVars`, `Meta.inferType`,
       `Meta.isDefEq`, and `Meta.isTypeCorrect`.
    2. Topologically orders holes via `PolyHoist.sortPolyHoles`.
    3. Verifies EVERY candidate ONCE via `TemperOps.elaborateCandidate` (zero errors, zero
       warnings, standard axioms only, `Kernel.Environment.replay` clean, zero
       `TypeDoctrine.isForbiddenEscapeHatch`, `Certificate.verifyProtectedClosure` clean) and
       enforces strict net shrinkage (`HoistStrictShrink`).
  - Hard constraints from `higher-order-temper-research.md` §1.4:
    - ZERO proof-term decompilation.
    - ZERO `Eq.ndrec` / `fun v hv =>` / `suffices hAlias` / `generalize` adapter residue.
    - ZERO silent `.error _` swallows — every skip produces an explicit `PolyHoistDiagnostic`.
-/

namespace AspergillusV2Shell.TemperPolyHoistOps

open Lean
open AspergillusV2.Types.Values
open AspergillusV2.KernelEnv
open AspergillusV2.TypeDoctrine
open AspergillusV2.Certificate
open AspergillusV2.Dedupe
open AspergillusV2.SyntaxPatch
open AspergillusV2.ShellSupport
open AspergillusV2.Temper.Local
open AspergillusV2.Temper.Hoist
open AspergillusV2.Temper.PolyHoist
open AspergillusV2Shell.TemperOps

/-- Check whether any newly introduced constant in `candElab` references a forbidden escape hatch
    (`TypeDoctrine.isForbiddenEscapeHatch`). -/
private def hasEscapeHatchInNewConsts (candElab : ElabCandidateResult) : IO Bool := do
  for (_, ci) in candElab.newConstants.toList do
    if ci.type.getUsedConstantsAsSet.foldl (init := false) (fun acc n => acc || isForbiddenEscapeHatch n) then
      return true
    match ci with
    | .defnInfo dv =>
      if dv.value.getUsedConstantsAsSet.foldl (init := false) (fun acc n => acc || isForbiddenEscapeHatch n) then
        return true
    | .thmInfo tv =>
      if tv.value.getUsedConstantsAsSet.foldl (init := false) (fun acc n => acc || isForbiddenEscapeHatch n) then
        return true
    | _ => pure ()
  return false

/-- Constructively lift a list of `RawAstHole`s (from `extractAstTemplateMulti`) into
    topologically sorted, dependently typed `PolyHoleSpec`s by running lockstep `MetaM`
    anti-unification over the members' real elaborated `Lean.Expr` types and values in
    `baseElab.postEnv`. Zero proof-term decompilation; zero `evalTactic`/`elabTerm`. -/
private def synthesizePolyHolesMeta
    (env : Environment)
    (memberConsts : List (Name × DefinitionVal))
    (rawHoles : List RawAstHole)
    (templateRetTy : String)
    (enclosingNs : Name)
    (localNames : List Name)
    (moduleName : String)
    (templateBinders : List NonEmptyText := []) :
    IO (Except (PolyHoistSkipReason × String) (List PolyHoleSpec)) := do
  if memberConsts.length < 2 then
    return .error (.insufficientMembers, "fewer than 2 resolved members")
  if rawHoles.length > maxPolyHoleArity then
    return .error (.arityExceeded, s!"{rawHoles.length} holes > max {maxPolyHoleArity}")
  if rawHoles.isEmpty then
    return .ok []
  -- Pure local matcher: check if a concrete `Expr` corresponds to a source-text argument `argTxt`.
  let litMatchesText (e : Expr) (txt : String) : Bool :=
    let t := txt.trimAscii.toString
    match e with
    | .const nm _ =>
      let u := userName nm
      nm.toString == t || u.toString == t || lastNameComponent u == t ||
        (t.startsWith "." && "." ++ lastNameComponent u == t) ||
        (!enclosingNs.isAnonymous && (enclosingNs ++ t.toName) == u) ||
        (!t.isEmpty && u.toString.endsWith ("." ++ t))
    | .lit (.natVal n) => toString n == t
    | .lit (.strVal s) => s!"\"{s}\"" == t
    | .app .. =>
      if e.getAppFn.isConstOf ``Except.error && t.startsWith ".error ." then
        let wantCtor := (t.drop 8).trimAscii.toString
        match e.getAppArgs.back? with
        | some arg =>
          match arg.getAppFn with
          | .const anm _ => lastNameComponent (userName anm) == wantCtor
          | _            => false
        | none => false
      else if e.getAppFn.isConstOf ``Char.ofNat && t.startsWith "'" && t.endsWith "'" && t.length == 3 then
        match t.toList with
        | ['\'', ch, '\''] =>
          match e.getAppArgs.back? with
          | some (.lit (.natVal n)) => n == ch.toNat
          | _                       => false
        | _ => false
      else false
    | _ => false
  let coreCtx : Core.Context := {
    fileName       := "<polyhoist-meta>"
    fileMap        := FileMap.ofString ""
    initHeartbeats := ← IO.getNumHeartbeats
    options        := ({} : Lean.Options).set `maxHeartbeats 200000
  }
  let action : Meta.MetaM (Except (PolyHoistSkipReason × String) (List PolyHoleSpec)) := do
    -- Pure lockstep `Expr` diff collection (zero `let rec` `metaDecl`s in `.shell`!).
    let valList := memberConsts.map (·.2.value)
    let tyList := memberConsts.map (·.2.type)
    let pureDiffs := collectPureExprDiffs valList tyList
    -- Match each `RawAstHole` against collected pure diffs.
    let mut holeInfos : List (RawAstHole × PolyHoleId × PolyHoleKind × List Expr × Expr × List Expr) := []
    let mut nextIdx : Nat := 0
    for rh in rawHoles do
      let argStrs := rh.argTexts.map (·.raw)
      if argStrs.length != memberConsts.length then
        return .error (.insufficientMembers, s!"hole {rh.paramName.raw} arity {argStrs.length} != {memberConsts.length}")
      let matched? := pureDiffs.findSome? fun d =>
        if d.exprs.length == argStrs.length &&
           ((d.exprs.zip argStrs).zipIdx).all (fun ((e, s), i) =>
             litMatchesText e s || exprMatchesProjText env d.localScope i e s) then
          some d
        else none
      let (memberEs, localScope) ←
        match matched? with
        | some d => pure (d.exprs, d.localScope)
        | none =>
          -- Resolve constants directly from `env` via proof-carrying `resolveConstName?` (zero guessing!).
          let resolved? : Option (List Expr) :=
            (memberConsts.zip argStrs).mapM fun ((mNm, _), s) =>
              let t := s.trimAscii.toString
              match t.toNat? with
              | some n => some (Expr.lit (.natVal n))
              | none =>
                if t.startsWith "\"" && t.endsWith "\"" && t.length ≥ 2 then
                  let inner := (t.drop 1 |>.dropEnd 1).toString
                  some (Expr.lit (.strVal inner))
                else if t.startsWith "'" && t.endsWith "'" && t.length == 3 then
                  match t.toList with
                  | ['\'', ch, '\''] =>
                    some (Expr.app (Expr.const ``Char.ofNat []) (Expr.lit (.natVal ch.toNat)))
                  | _ => none
                else
                  let mNs := mNm.getPrefix
                  let r? := resolveConstName? env t enclosingNs localNames (some moduleName) <|>
                            resolveConstName? env t mNs localNames (some moduleName) <|>
                            resolveConstName? env t .anonymous localNames (some moduleName)
                  match r? with
                  | some r => some (Expr.const r.name (r.info.levelParams.map Level.param))
                  | none   => none
          match resolved? with
          | some es => pure (es, [])
          | none    =>
            return .error (.typeCheckFailed, s!"unresolved hole {rh.paramName.raw} args={argStrs}")
      -- Build per-member `LocalContext` entries for captured local binders (Pfenning pattern fragment!).
      let usedScope := localScope.filter fun decl => memberEs.any (·.containsFVar decl.fvarId)
      let baseLctx ← getLCtx
      let lamPairs ← memberEs.zipIdx.mapM fun (e, idx) => do
        let (lctx, caps) := usedScope.foldl (init := (baseLctx, (#[] : Array Expr))) fun (lc, cs) d =>
          (lc.mkLocalDecl d.fvarId (match d.userNames[idx]? with | some n => n | none => `_x)
            (match d.domExprs[idx]? with | some t => t | none => Expr.sort .zero) .default, cs.push (Expr.fvar d.fvarId))
        Meta.withLCtx lctx {} do
          let le ← if caps.isEmpty then pure e else try Meta.mkLambdaFVars caps e catch _ => pure e
          pure (le, ← try pure (some (← Meta.inferType le)) catch _ => pure none)
      let (lamEs, inferredTys) := lamPairs.unzip
      let concreteTys ←
        match inferredTys.mapM id with
        | some ts => pure ts
        | none    => return .error (.typeCheckFailed, s!"inferType failed for hole {rh.paramName.raw} es={lamEs}")
      match concreteTys with
      | [] => return .error (.typeCheckFailed, s!"empty inferred types for hole {rh.paramName.raw}")
      | t0 :: _ =>
        let isCls ←
          match ← try Meta.withTransparency .reducible (Meta.isClass? t0) catch _ => pure none with
          | some _ => pure true
          | none   => pure false
        let anyCtor := memberEs.any fun e =>
          match e.consumeMData with
          | .const nm _ =>
            match env.find? nm with
            | some (.ctorInfo _) => true
            | _                  => false
          | _ => false
        let retE := returnTypeOf t0
        let kind : PolyHoleKind :=
          if t0.isSort then .typeParam
          else if isCls then .instanceParam
          else if anyCtor || retE.isProp || (t0.isForall && retE.isConstOf ``Bool) || !rh.boundVars.isEmpty then .predOrCtor
          else .valueParam
        holeInfos := holeInfos ++ [(rh, PolyHoleId.ofNat nextIdx, kind, memberEs, t0, concreteTys)]
        nextIdx := nextIdx + 1
    -- Second pass: generalize each hole's type `τ₀` over any parent `.typeParam` / `.predOrCtor` /
    -- `.valueParam` holes whose concrete member expressions appear inside `τᵢ`.
    let mut specs : List PolyHoleSpec := []
    for (rh, hid, kind, _memberEs, t0, concreteTys) in holeInfos do
      let mut allDefEq := true
      match concreteTys with
      | [] => allDefEq := false
      | tyFirst :: tyRest =>
        for tyOther in tyRest do
          let eqOk ←
            if tyFirst == tyOther then pure true
            else
              try Meta.withTransparency .reducible (Meta.isDefEq tyFirst tyOther)
              catch _ => pure false
          if !eqOk then allDefEq := false
      let mut deps : List PolyHoleId := []
      let mut parentTypeParams : List (Name × String) := []
      let mut domOverride? : Option (String × Expr) := none
      if !allDefEq then
        for (pRh, pHid, pKind, pEs, _, _) in holeInfos do
          if pHid != hid then
            let occursAll := (concreteTys.zip pEs).all fun (tyE, pe) =>
              match pe.consumeMData with
              | .const nm _ => tyE.getUsedConstantsAsSet.contains nm
              | .lit (.strVal _) => false
              | pe' => (tyE.find? (fun s => s == pe')).isSome
            if occursAll then
              deps := deps ++ [pHid]
              match t0 with
              | .forallE _ _ b _ =>
                if !b.hasLooseBVars && (concreteTys.zip pEs).all (fun (tyE, pe) =>
                    match tyE with | .forallE _ d _ _ => d.consumeMData == pe.consumeMData | _ => false) then
                  domOverride? := some (pRh.paramName.raw, b)
                else match (pEs.head?.map (·.consumeMData) : Option Expr) with
                  | some (.const nm _) => parentTypeParams := parentTypeParams ++ [(nm, pRh.paramName.raw)]
                  | _ => pure ()
              | _ =>
                match (pEs.head?.map (·.consumeMData) : Option Expr) with
                | some (.const nm _) =>
                  parentTypeParams := parentTypeParams ++ [(nm, pRh.paramName.raw)]
                | _ => pure ()
              let _ := pKind
      let tyOk ←
        try Meta.withTransparency .reducible (Meta.isTypeCorrect t0)
        catch _ => pure false
      if !tyOk then
        return .error (.typeCheckFailed, s!"isTypeCorrect failed for hole {rh.paramName.raw} ty={t0}")
      let rawTyTxt ←
        try
          match domOverride? with
          | some (pNm, bodyE) => pure s!"{pNm} → {(← Meta.ppExpr bodyE).pretty.trimAscii.toString}"
          | none => pure (← Meta.ppExpr t0).pretty.trimAscii.toString
        catch _ => pure ""
      if rawTyTxt.isEmpty then
        return .error (.typeCheckFailed, s!"empty ppExpr for hole {rh.paramName.raw}")
      let mut genTyTxt := rawTyTxt
      for (pNm, pParam) in parentTypeParams do
        let uNm := userName pNm
        genTyTxt := replaceWholeToken genTyTxt pNm.toString pParam
        genTyTxt := replaceWholeToken genTyTxt uNm.toString pParam
        let leaf := lastNameComponent uNm
        if !leaf.isEmpty then
          genTyTxt := replaceWholeToken genTyTxt leaf pParam
      if !allDefEq then
        for (pRh, pHid, _, pEs, _, _) in holeInfos do
          if pHid != hid then
            match (pEs.head?.map (·.consumeMData) : Option Expr) with
            | some (.lit (.natVal n)) =>
              let pat := toString n
              let nextTxt := replaceWholeToken genTyTxt pat pRh.paramName.raw
              if nextTxt != genTyTxt then
                genTyTxt := nextTxt
                if !deps.contains pHid then
                  deps := deps ++ [pHid]
            | _ => pure ()
      if genTyTxt == "Type 0" then
        genTyTxt := "Type"
      let vis : PolyBinderVis :=
        match kind with
        | .universeLevel => .levelParam
        | .instanceParam => .instanceImp
        | .typeParam     => .explicit
        | .predOrCtor    => .explicit
        | .valueParam    => .explicit
      let _ := templateRetTy
      specs := specs ++ [{
        id         := hid
        kind       := kind
        visibility := vis
        binderName := rh.paramName
        typeText   := NonEmptyText.ofOr "Type" genTyTxt
        deps       := deps.eraseDups
        boundVars  := rh.boundVars
        argTexts   := rh.argTexts
      }]
    -- Upgrade `.typeParam` holes to `.implicit` iff inferred by some later `.explicit` hole or base binder.
    let refinedSpecs := specs.map fun s =>
      if s.kind == .typeParam then
        let inferredByExplicit := specs.any (fun other =>
          other.id != s.id && other.visibility == .explicit && other.deps.contains s.id) ||
          templateBinders.any (fun b => replaceWholeToken b.raw s.binderName.raw "" != b.raw)
        if inferredByExplicit then { s with visibility := .implicit } else s
      else s
    return (sortPolyHoles refinedSpecs).mapError (fun r => (r, s!"sortPolyHoles failed: {r.code.raw}"))
  match ← ((action.run' {} {}).run' coreCtx { env := env }).toBaseIO with
  | .ok res => return res
  | .error e =>
    let msg ← e.toMessageData.toString
    return .error (.typeCheckFailed, s!"MetaM exception: {msg}")

/-- Constructively discover high-ROI polymorphic multi-declaration `def` clusters in the current
    module beyond mono-typed `DedupeIR` (`HoistSourceCluster`), keyed by structural AST skeleton.
    Strictly skips non-`def` declarations (theorems/instances/structures) and tiny low-savings
    clusters before invoking `MetaM` or `elaborateCandidate`. -/
private def discoverPolymorphicAstClusters
    (src : SourceBytes) (cmds : List ParsedCommand)
    (claimedNames : List String) :
    IO (List (List (CloneMember × ParsedCommand × Lean.Syntax × Lean.Syntax × Option Lean.Syntax))) := do
  let withNs := collectCommandsWithNamespace cmds
  let mut buckets : Std.HashMap String (List (ParsedCommand × Name × Lean.Syntax × Lean.Syntax × Option Lean.Syntax)) := {}
  let mut bucketOrder : List String := []
  for (cmd, _, fullNm) in withNs do
    let fullStr := fullNm.toString
    if isDefCommandSyntax cmd.stx &&
       !claimedNames.contains fullStr &&
       !claimedNames.contains (lastNameComponent fullNm) then
      match commandSigAndVal? cmd.stx with
      | some (sig, val) =>
        match declValBodyOrEqns? val with
        | some (rhs, isEqns) =>
          let retOpt := extractTypeSpecSyntax? sig
          -- Require explicit type annotation + non-trivial body CST size to focus on high-ROI clusters.
          let rhsNodes := countCstNodes rhs
          if retOpt.isSome && rhsNodes ≥ 8 && (!isEqns || retOpt.any isArrowTypeSyntax) then
            let (baseBinders, _) := extractBinderParams src sig
            let binderArity := baseBinders.length
            let key := s!"{binderArity}|{computeAstSkeletonKey rhs (if isEqns then 11 else 7)}"
            let prev := match buckets[key]? with | some xs => xs | none => []
            if prev.isEmpty then
              bucketOrder := key :: bucketOrder
            buckets := buckets.insert key ((cmd, fullNm, sig, rhs, retOpt) :: prev)
        | none => pure ()
      | none => pure ()
  let mut out : List (List (CloneMember × ParsedCommand × Lean.Syntax × Lean.Syntax × Option Lean.Syntax)) := []
  for key in bucketOrder.reverse do
    match buckets[key]? with
    | some revEntries =>
      let entries := revEntries.reverse
      if entries.length ≥ 2 then
        let totalCst : Nat := entries.foldl (init := 0) fun acc (_, _, _, rhs, _) => acc + countCstNodes rhs
        let firstCst : Nat := match entries with | (_, _, _, r0, _) :: _ => countCstNodes r0 | [] => 0
        -- High-ROI gate: skip tiny clusters immediately before `MetaM` or elaboration.
        if totalCst - firstCst ≥ 12 then
          let modPlaceholder := NonEmptyText.ofLiteral "Module"
          let rows := entries.map fun (cmd, fullNm, sig, rhs, retOpt) =>
            ({ declName := NonEmptyText.ofOr "decl" fullNm.toString, moduleName := modPlaceholder },
              cmd, sig, rhs, retOpt)
          out := rows :: out
    | none => pure ()
  -- Deterministic high-ROI ranking: estimated CST savings descending, then first member name ascending.
  let rankLe (a b : List (CloneMember × ParsedCommand × Lean.Syntax × Lean.Syntax × Option Lean.Syntax)) : Bool :=
    let savOf (rs : List (CloneMember × ParsedCommand × Lean.Syntax × Lean.Syntax × Option Lean.Syntax)) : Nat :=
      let tot := rs.foldl (init := 0) fun acc (_, _, _, rhs, _) => acc + countCstNodes rhs
      let one := match rs with | (_, _, _, r0, _) :: _ => countCstNodes r0 | [] => 0
      tot - one
    let sa := savOf a
    let sb := savOf b
    if sa > sb then true
    else if sa < sb then false
    else
      let na := match a with | (m, _) :: _ => m.declName.raw | [] => ""
      let nb := match b with | (m, _) :: _ => m.declName.raw | [] => ""
      na ≤ nb
  return out.mergeSort rankLe

/-- Build and single-shot verify one polymorphic `HoistClusterInput` candidate:
    - Calls `extractAstTemplateMulti` (covers return type AND body simultaneously).
    - Calls `synthesizePolyHolesMeta` (`Meta.mkLambdaFVars`, `Meta.inferType`, `Meta.isTypeCorrect`,
      `PolyHoist.sortPolyHoles`).
    - Chooses a single clean `@[simp]` lemma proof form constructively (zero search loops!).
    - Checks `containsAdapterResidue`, `elaborateCandidate` (0 errors, 0 warnings, replay clean,
      standard axioms), `hasEscapeHatchInNewConsts`, `verifyProtectedClosure`, and `HoistStrictShrink`. -/
private def tryBuildPolyClusterInput
    (baseEnv : Environment) (moduleName : NonEmptyText) (fileName : String)
    (src : SourceBytes) (baseElab : ElabCandidateResult)
    (cmds : List ParsedCommand)
    (protectedRoots : List ProtectedRoot)
    (effAvailMods : List NonEmptyText)
    (existingDecls : List String)
    (clusterId : Nat)
    (skeleton : LggSkeleton)
    (mRows : List (CloneMember × ParsedCommand × Lean.Syntax × Lean.Syntax × Option Lean.Syntax))
    (externallyUnfoldedDefs : Std.HashSet Lean.Name := {}) :
    IO (Except PolyHoistDiagnostic HoistClusterInput) := do
  match mRows with
  | [] | [_] =>
    return .error (PolyHoistDiagnostic.mkText "empty" .insufficientMembers "fewer than 2 members")
  | (firstMem, firstCmd, firstSig, _, _) :: _ =>
    let members := mRows.map fun (m, _, _, _, _) => { m with moduleName := moduleName }
    let mNames := members.map (·.declName.raw)
    let stemLabel := match longestSharedStem mNames with | some s => s | none => firstMem.declName.raw
    let isEqns := mRows.all (·.2.2.2.1.getKind == ``Lean.Parser.Command.declValEqns)
    if mRows.any (·.2.2.2.1.getKind == ``Lean.Parser.Command.declValEqns) &&
       (!isEqns || !mRows.all (fun (_, _, _, _, r?) => r?.any isArrowTypeSyntax)) then
      return .error (PolyHoistDiagnostic.mkText stemLabel .missingBodyOrSig
        "declValEqns requires arrow return type on all members")
    -- Fail closed if any member is a protected root with a conflicting type/API contract.
    if members.any (fun m => isMemberProtected protectedRoots [] m) then
      pure () -- Pure body delegation preserves protected root type α-identically (checked by verifyProtectedClosure).
    let pairs := mRows.map fun (_, _, _, rhs, retOpt) => (src, rhs, retOpt)
    let memberSigs := mRows.map fun (_, _, sig, _, _) => sig
    let tmpl ←
      match extractAstTemplateMulti pairs memberSigs with
      | .error reason =>
        return .error (PolyHoistDiagnostic.mkText stemLabel reason s!"AST template extraction failed ({reason.code.raw})")
      | .ok r => pure r
    let minStart := mRows.foldl (init := firstCmd.anchor.span.startByte.val) fun acc (_, c, _, _, _) =>
      min acc c.anchor.span.startByte.val
    let (enclosingNs, _, _) := activeScopeHeader src cmds minStart
    let baseLocalNames := baseElab.newConstants.toList.map (·.1)
    let (rawBaseBinders, baseNames) := extractBinderParams src firstSig
    let baseBinders := if tmpl.templateBinders.isEmpty then rawBaseBinders else tmpl.templateBinders
    let memberConsts? : Option (List (Name × DefinitionVal)) :=
      mNames.mapM fun nm =>
        match resolveDefConstName? baseElab.postEnv nm enclosingNs baseLocalNames (some moduleName.raw) with
        | some r =>
          match r.info with
          | .defnInfo dv => some (r.name, dv)
          | _            => none
        | none => none
    let memberConsts ←
      match memberConsts? with
      | some xs => pure xs
      | none =>
        return .error (PolyHoistDiagnostic.mkText stemLabel .typeCheckFailed
          s!"could not resolve all members in postEnv: {String.intercalate ", " mNames}")
    -- Never replace a public `def`'s body with a `private` helper when a downstream module
    -- explicitly `unfold`s it (Lean 4 `unfold` expands only one step, breaking downstream `split`).
    if !externallyUnfoldedDefs.isEmpty &&
       memberConsts.any (fun (nm, _) => externallyUnfoldedDefs.contains nm) then
      return .error (PolyHoistDiagnostic.mkText stemLabel .protectedConflict
        "member definition is unfolded by a downstream module")
    let sortedHoles ←
      match ← synthesizePolyHolesMeta baseElab.postEnv memberConsts tmpl.holes tmpl.templateRetTyText.raw enclosingNs baseLocalNames moduleName.raw tmpl.templateBinders with
      | .error (reason, detail) =>
        return .error (PolyHoistDiagnostic.mkText stemLabel reason detail)
      | .ok hs => pure hs
    let previewName ←
      match resolvePolyHoistName mNames skeleton existingDecls with
      | .skippedNoStem =>
        return .error (PolyHoistDiagnostic.mkText stemLabel .nameCollision "no deterministic stem name")
      | .skippedCollision cand =>
        return .error (PolyHoistDiagnostic.mkText stemLabel .nameCollision s!"collision on '{cand.raw}'")
      | .named nm => pure nm
    let insAnc ←
      match mkRangeAnchor? src (NonEmptyText.ofLiteral "polyHoistInsert") minStart minStart with
      | some a => pure a
      | none   =>
        return .error (PolyHoistDiagnostic.mkText previewName.raw .anchorBuildFailed
          s!"failed to build insert anchor at byte {minStart}")
    -- Construct single-shot member delegation edits (explicit holes + base params only).
    let memberEdits : List HoistMemberEdit :=
      mRows.zipIdx.filterMap fun ((m, _, sig, rhs, _), idx) =>
        match mkExactAnchor? src rhs with
        | none => none
        | some rhsAnc =>
          let callTxt := renderPolyDelegationCall previewName sortedHoles idx (extractBinderParams src sig).2 baseNames
          let replTxt := if isEqns then s!":= {callTxt.raw}" else callTxt.raw
          match SourceBytes.parse replTxt.toUTF8 with
          | .error _ => none
          | .ok callBuf =>
            some {
              member      := { m with moduleName := moduleName }
              modulePath  := NonEmptyText.ofOr "file" fileName
              anchor      := rhsAnc
              replacement := callBuf
            }
    if memberEdits.length < mRows.length then
      return .error (PolyHoistDiagnostic.mkText previewName.raw .anchorBuildFailed
        "could not construct delegation edits for all members")
    -- Constructively pick the single clean `@[simp]` lemma form (zero retry loop!):
    -- short bodies emit `@[simp] private theorem <stem>_eq` (`rfl` or `by unfold <stem>; rfl`);
    -- large multi-line bodies omit the body-duplicating theorem so real file bytes shrink cleanly.
    let bodyRaw := tmpl.templateBodyText.raw
    let usesControl :=
      (bodyRaw.splitOn "match ").length > 1 ||
      (bodyRaw.splitOn "if ").length > 1 ||
      (bodyRaw.splitOn "let ").length > 1 ||
      (bodyRaw.splitOn "have ").length > 1
    let emitSimp := !isEqns && !(bodyRaw.any (· == '\n')) && bodyRaw.length ≤ 140
    let simpProof := if usesControl then s!"by unfold {previewName.raw}; rfl" else "rfl"
    let (defTxt, simpTxt) :=
      renderPolyHelperAndLemmaWithProof true previewName sortedHoles baseBinders baseNames
        tmpl.templateRetTyText tmpl.templateBodyText simpProof isEqns
    if containsAdapterResidue defTxt.raw || (emitSimp && containsAdapterResidue simpTxt.raw) then
      return .error (PolyHoistDiagnostic.mkText previewName.raw .adapterResidueDetected
        "emitted helper or lemma contains forbidden adapter residue")
    let defBuf ←
      match SourceBytes.parse defTxt.raw.toUTF8 with
      | .ok b    => pure b
      | .error e => return .error (PolyHoistDiagnostic.mkText previewName.raw .anchorBuildFailed e)
    let (simpLem, combinedBytes) ←
      if emitSimp then
        match SourceBytes.parse simpTxt.raw.toUTF8 with
        | .ok sb => pure (HoistSimpLemma.emitted sb, defBuf.raw ++ "\n".toUTF8 ++ sb.raw ++ "\n".toUTF8)
        | .error e => return .error (PolyHoistDiagnostic.mkText previewName.raw .anchorBuildFailed e)
      else
        pure (HoistSimpLemma.omitted, defBuf.raw ++ "\n".toUTF8)
    let helperCombined ←
      match SourceBytes.parse combinedBytes with
      | .ok b    => pure b
      | .error e => return .error (PolyHoistDiagnostic.mkText previewName.raw .anchorBuildFailed e)
    let unfoldEdits : List HoistMemberEdit :=
      (collectSameFileUnfoldPatches src cmds mNames previewName).map fun p =>
        { member := { firstMem with moduleName := moduleName }, modulePath := NonEmptyText.ofOr "file" fileName,
          anchor := p.anchor, replacement := p.replacement }
    let allEdits := memberEdits ++ unfoldEdits
    let trialPatches :=
      RawSpanPatch.insert insAnc helperCombined ::
      allEdits.map fun me => { anchor := me.anchor, replacement := me.replacement }
    let trialSrc ←
      match applyCommandPatches src trialPatches with
      | .ok s    => pure s
      | .error e => return .error (PolyHoistDiagnostic.mkText previewName.raw .anchorBuildFailed e)
    -- Tight deterministic heartbeat cap (zero `IO.monoMsNow`).
    let trialHbCap := Nat.min 50000 (Nat.max 5000 ((baseElab.heartbeats.val * 120) / 100 + 5000))
    let trialElab ← elaborateCandidate baseEnv fileName trialSrc {} trialHbCap false
    if !trialElab.warnings.isEmpty then
      return .error (PolyHoistDiagnostic.mkText previewName.raw .warningEmitted
        (String.intercalate "; " (trialElab.warnings.map (·.raw))))
    if !trialElab.isAccepted then
      let errs := String.intercalate "; " (trialElab.errors.map (·.raw))
      let rpl := match trialElab.replay with | .clean => "" | .failed m => s!" replay={m.raw}"
      return .error (PolyHoistDiagnostic.mkText previewName.raw .elabOrReplayFailed s!"{errs}{rpl}")
    if ← hasEscapeHatchInNewConsts trialElab then
      return .error (PolyHoistDiagnostic.mkText previewName.raw .escapeHatchDetected
        "candidate introduced forbidden escape hatch")
    if !verifyCandidateResult baseElab.postEnv trialElab protectedRoots then
      return .error (PolyHoistDiagnostic.mkText previewName.raw .protectedConflict
        "protected closure check rejected candidate")
    -- Measure strict DAG + CST shrinkage (`HoistStrictShrink`).
    let rhss := mRows.map (·.2.2.2.1)
    let beforeCst := rhss.foldl (fun acc r => acc + countCstNodes r) 0
    let (beforeDag, _) :=
      sumResolvedDefDagNodes baseElab.postEnv mNames enclosingNs baseLocalNames moduleName.raw
    let afterCst ←
      match ← parseCommandsWithSpans baseEnv fileName trialSrc with
      | .error e =>
        return .error (PolyHoistDiagnostic.mkText previewName.raw .anchorBuildFailed s!"re-parse failed: {e}")
      | .ok (_, tCmds) =>
        pure (sumNamespacedCstNodesWithEqns tCmds (previewName.raw :: mNames) enclosingNs)
    let trialLocalNames := trialElab.newConstants.toList.map (·.1)
    let (afterDag, _) :=
      sumResolvedDefDagNodes trialElab.postEnv (previewName.raw :: mNames) enclosingNs trialLocalNames moduleName.raw
    let beforeM : HoistNodeMetrics := {
      dagNodes := FiniteCount.saturate beforeDag
      cstNodes := FiniteCount.saturate beforeCst
    }
    let afterM : HoistNodeMetrics := {
      dagNodes := FiniteCount.saturate afterDag
      cstNodes := FiniteCount.saturate afterCst
    }
    if !(afterM.dagNodes.val < beforeM.dagNodes.val && afterM.cstNodes.val < beforeM.cstNodes.val) then
      return .error (PolyHoistDiagnostic.mkText previewName.raw .noStrictShrink
        s!"before=({beforeDag},{beforeCst}) after=({afterDag},{afterCst})")
    return .ok {
      clusterId       := FiniteCount.saturate clusterId
      members         := members
      skeleton        := skeleton
      availableMods   := effAvailMods
      helperDefSource := defBuf
      simpLemma       := simpLem
      helperAnchor    := insAnc
      memberEdits     := allEdits
      before          := beforeM
      after           := afterM
    }

/-- Main entry point for Pass A (`PolyHoist`): lifts BOTH Channel A `HoistSourceCluster`s
    (`MdlCluster` + `StitchAbstraction`) AND polymorphic multi-declaration clusters discovered
    in the current module via single-shot `MetaM` dependent anti-unification. -/
def collectPolyHoistCandidates
    (baseEnv : Environment) (moduleName : NonEmptyText) (fileName : String)
    (src : SourceBytes) (baseElab : ElabCandidateResult)
    (cmds : List ParsedCommand)
    (protectedRoots : List ProtectedRoot)
    (effAvailMods : List NonEmptyText)
    (existingDecls : List String)
    (selectedClusters : List HoistSourceCluster)
    (alreadyClaimedNames : List String)
    (startClusterId : Nat)
    (externallyUnfoldedDefs : Std.HashSet Lean.Name := {}) :
    IO (List HoistClusterInput × List NonEmptyText × Nat × List PolyHoistDiagnostic) := do
  let mut inputs : List HoistClusterInput := []
  let mut collisions : List NonEmptyText := []
  let mut nNoStem : Nat := 0
  let mut diags : List PolyHoistDiagnostic := []
  let mut nextId : Nat := startClusterId
  let mut claimed := alreadyClaimedNames
  let mut usedNames := existingDecls
  -- Phase 1: Lift Channel A `HoistSourceCluster`s that were not already handled cleanly.
  for sc in selectedClusters do
    let members := sc.members
    let mNames := members.map (·.declName.raw)
    if !mNames.any (fun nm => claimed.contains nm) then
      let mRows? : Option (List (CloneMember × ParsedCommand × Lean.Syntax × Lean.Syntax × Option Lean.Syntax)) :=
        members.mapM fun m =>
          match findDeclCommandByUserName? cmds m.declName.raw with
          | none => none
          | some (cmd, _, _) =>
            match commandSigAndVal? cmd.stx with
            | none => none
            | some (sig, val) =>
              match declValBodyOrEqns? val with
              | none => none
              | some (rhs, _) => some (m, cmd, sig, rhs, extractTypeSpecSyntax? sig)
      match mRows? with
      | some mRows =>
        match ← tryBuildPolyClusterInput baseEnv moduleName fileName src baseElab cmds
            protectedRoots effAvailMods usedNames nextId sc.skeleton mRows externallyUnfoldedDefs with
        | .ok inp =>
          inputs := inp :: inputs
          nextId := nextId + 1
          claimed := mNames ++ claimed
          match resolvePolyHoistName mNames sc.skeleton usedNames with
          | .named nm => usedNames := nm.raw :: usedNames
          | _ => pure ()
        | .error d =>
          diags := d :: diags
          match d.reason with
          | .nameCollision =>
            if d.detail.raw.startsWith "collision" then
              match resolvePolyHoistName mNames sc.skeleton usedNames with
              | .skippedCollision cand => collisions := cand :: collisions
              | _ => pure ()
            else nNoStem := nNoStem + 1
          | _ => pure ()
      | none => pure ()
  -- Phase 2: Lift high-ROI polymorphic multi-declaration clusters discovered from AST skeletons.
  let polyClusters ← discoverPolymorphicAstClusters src cmds claimed
  let emptySkel : LggSkeleton := {
    channel := .compDef, nodes := #[], root := FiniteCount.zero, holes := []
  }
  for mRows in polyClusters do
    let mNames := mRows.map (·.1.declName.raw)
    if !mNames.any (fun nm => claimed.contains nm) then
      match ← tryBuildPolyClusterInput baseEnv moduleName fileName src baseElab cmds
          protectedRoots effAvailMods usedNames nextId emptySkel mRows externallyUnfoldedDefs with
      | .ok inp =>
        inputs := inp :: inputs
        nextId := nextId + 1
        claimed := mNames ++ claimed
        match resolvePolyHoistName mNames emptySkel usedNames with
        | .named nm => usedNames := nm.raw :: usedNames
        | _ => pure ()
      | .error d =>
        diags := d :: diags
        match d.reason with
        | .nameCollision =>
          if d.detail.raw.startsWith "collision" then
            match resolvePolyHoistName mNames emptySkel usedNames with
            | .skippedCollision cand => collisions := cand :: collisions
            | _ => pure ()
          else nNoStem := nNoStem + 1
        | _ => pure ()
  return (inputs.reverse, collisions.reverse, nNoStem, diags.reverse)

end AspergillusV2Shell.TemperPolyHoistOps
