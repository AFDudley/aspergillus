/-
InfoTree-based decision-procedure scope linter (`AspergillusLean.DecisionScope`).

Registers options:
- `linter.decisionScope` (Bool, default true)
- `linter.decisionScope.dump` (Bool, default false)
- `linter.decisionScope.maxOmegaHyps` (Nat, default 13)
- `linter.decisionScope.maxDecideSize` (Nat, default 300)

Inspects `TacticInfo` nodes in `InfoTree` to flag:
- `omega` invoked over more than `maxOmegaHyps` local hypotheses
- `decide` invoked over a goal containing free variables (`hasFVar`)
- `decide` invoked over a goal whose `Expr.sizeWithoutSharing` exceeds `maxDecideSize`
- `decide +kernel`
- `native_decide` / `decide +native`
-/
import Lean

open Lean Lean.Elab Lean.Elab.Command Lean.Linter Lean.Meta

namespace AspergillusLean.DecisionScope

-- ============================================================================
-- 1. Linter options
-- ============================================================================

register_option linter.decisionScope : Bool := {
  defValue := true
  descr := "enable the decision-scope linter (omega hypothesis cap, decide size/fvar/+kernel, native_decide)"
}

register_option linter.decisionScope.dump : Bool := {
  defValue := false
  descr := "emit diagnostic info observations for every omega/decide/native_decide call"
}

register_option linter.decisionScope.maxOmegaHyps : Nat := {
  defValue := 13
  descr := "maximum local Prop hypotheses permitted at an omega tactic invocation"
}

register_option linter.decisionScope.maxDecideSize : Nat := {
  defValue := 300
  descr := "maximum Expr.sizeWithoutSharing permitted for a decide tactic goal"
}

-- ============================================================================
-- 2. Closed algebraic configuration and finding types
-- ============================================================================

/-- Configuration for `DecisionScope` analysis. -/
structure DecisionScopeConfig where
  enabled : Bool := true
  dump : Bool := false
  maxOmegaHyps : Nat := 13
  maxDecideSize : Nat := 300
  deriving Repr, BEq, Inhabited

/-- Read `DecisionScopeConfig` from Lean `Options`. -/
def configFromOptions (opts : Options) : DecisionScopeConfig := {
  enabled := linter.decisionScope.get opts
  dump := linter.decisionScope.dump.get opts
  maxOmegaHyps := linter.decisionScope.maxOmegaHyps.get opts
  maxDecideSize := linter.decisionScope.maxDecideSize.get opts
}

/-- Closed algebraic classification of `DecisionScope` findings. -/
inductive DecisionScopeKind where
  | omegaHyps (hypCount : Nat) (maxAllowed : Nat)
  | decideFreeVars (fvarCount : Nat)
  | decideSize (exprSize : Nat) (maxAllowed : Nat)
  | decideKernel
  | nativeDecide
  deriving Repr, BEq, Inhabited

/-- Canonical wire tag for a `DecisionScopeKind`. -/
def DecisionScopeKind.toWire : DecisionScopeKind → String
  | .omegaHyps _ _ => "omegaHyps"
  | .decideFreeVars _ => "decideFreeVars"
  | .decideSize _ _ => "decideSize"
  | .decideKernel => "decideKernel"
  | .nativeDecide => "nativeDecide"

/-- A single `DecisionScope` finding anchored to its tactic syntax and declaration. -/
structure DecisionScopeFinding where
  kind : DecisionScopeKind
  declaration : Name
  tactic : String
  detail : String
  line : Option Nat := none
  column : Option Nat := none
  deriving Repr, BEq, Inhabited

/-- Diagnostic observation recorded for every inspected `omega`/`decide`/`native_decide`
call (surfaced when `linter.decisionScope.dump = true` and in JSON reports). -/
structure DecisionScopeObservation where
  declaration : Name
  tactic : String
  metricName : String
  metricValue : Nat
  hasFVar : Bool := false
  isKernel : Bool := false
  isNative : Bool := false
  line : Option Nat := none
  column : Option Nat := none
  deriving Repr, BEq, Inhabited

/-- Aggregate verdict across one or more `InfoTree`s. -/
structure DecisionScopeVerdict where
  findings : Array DecisionScopeFinding
  observations : Array DecisionScopeObservation
  deriving Repr, Inhabited

/-- Whether zero `DecisionScope` findings were produced. -/
def DecisionScopeVerdict.ok (v : DecisionScopeVerdict) : Bool :=
  v.findings.isEmpty

-- ============================================================================
-- 3. Syntax / InfoTree inspection helpers
-- ============================================================================

/-- Extract `(isKernel, isNative)` flags from a `decide` tactic's `optConfig` syntax. -/
partial def parseDecideFlags (stx : Syntax) : Bool × Bool :=
  let kind := stx.getKind
  if kind == ``Lean.Parser.Tactic.posConfigItem then
    if stx.getNumArgs >= 2 then
      let optName := stx[1].getId
      (optName == `kernel, optName == `native)
    else
      (false, false)
  else if kind == ``Lean.Parser.Tactic.valConfigItem then
    if stx.getNumArgs >= 4 then
      let optName := stx[1].getId
      let valIdent := stx[3].getId
      let isTrue := valIdent == `true
      (optName == `kernel && isTrue, optName == `native && isTrue)
    else
      (false, false)
  else
    stx.getArgs.foldl (init := (false, false)) fun (kAcc, nAcc) child =>
      let (ck, cn) := parseDecideFlags child
      (kAcc || ck, nAcc || cn)

/-- Resolve `(line?, column?)` from `Syntax` and an optional `FileMap`. -/
def syntaxLineCol? (stx : Syntax) (fileMap? : Option FileMap) : Option Nat × Option Nat :=
  match fileMap?, stx.getPos? with
  | some fm, some pos =>
    let p := fm.toPosition pos
    (some p.line, some p.column)
  | _, _ => (none, none)

/-- Resolve a deduplication key for a syntax node's range. -/
def rangeKey (stx : Syntax) : Nat × Nat :=
  match stx.getRange? with
  | some r => (r.start.byteIdx, r.stop.byteIdx)
  | none => (0, 0)

/-- Inspect a single `TacticInfo` node in `InfoTree` and append any findings
and observations (together with their originating `Syntax`) into accumulators. -/
def inspectTacticNode
    (cfg : DecisionScopeConfig)
    (ci : ContextInfo)
    (ti : TacticInfo)
    (fallbackDecl : Name)
    (fileMap? : Option FileMap) :
    IO (Array (Syntax × DecisionScopeFinding) × Array (Syntax × DecisionScopeObservation)) := do
  let stxKind := ti.stx.getKind
  let declName := ci.parentDecl?.getD fallbackDecl
  let (line?, col?) := syntaxLineCol? ti.stx fileMap?
  let mut findings : Array (Syntax × DecisionScopeFinding) := #[]
  let mut observations : Array (Syntax × DecisionScopeObservation) := #[]
  let ctxBefore : ContextInfo := { ci with mctx := ti.mctxBefore }

  if stxKind == ``Lean.Parser.Tactic.omega then
    let counts ← ctxBefore.runMetaM {} do
      let mut out := #[]
      for g in ti.goalsBefore do
        if let some _ := (← getMCtx).findDecl? g then
          let n ← g.withContext do
            return (← getLocalHyps).size
          out := out.push n
      return out
    for hypCount in counts do
      observations := observations.push (ti.stx, {
        declaration := declName
        tactic := "omega"
        metricName := "omega_hyps"
        metricValue := hypCount
        line := line?
        column := col?
      })
      if hypCount > cfg.maxOmegaHyps then
        findings := findings.push (ti.stx, {
          kind := .omegaHyps hypCount cfg.maxOmegaHyps
          declaration := declName
          tactic := "omega"
          detail := s!"`omega` consumes {hypCount} local hypotheses (limit {cfg.maxOmegaHyps})"
          line := line?
          column := col?
        })
  else if stxKind == ``Lean.Parser.Tactic.nativeDecide then
    observations := observations.push (ti.stx, {
      declaration := declName
      tactic := "native_decide"
      metricName := "decide_size"
      metricValue := 0
      isNative := true
      line := line?
      column := col?
    })
    findings := findings.push (ti.stx, {
      kind := .nativeDecide
      declaration := declName
      tactic := "native_decide"
      detail := "`native_decide` bypasses the Lean kernel and trusts native code execution"
      line := line?
      column := col?
    })
  else if stxKind == ``Lean.Parser.Tactic.decide then
    let optStx := if ti.stx.getNumArgs > 1 then ti.stx[1] else Syntax.missing
    let (isKernel, isNative) := parseDecideFlags optStx
    if isNative then
      findings := findings.push (ti.stx, {
        kind := .nativeDecide
        declaration := declName
        tactic := "decide +native"
        detail := "`decide +native` bypasses the Lean kernel and trusts native code execution"
        line := line?
        column := col?
      })
    if isKernel then
      findings := findings.push (ti.stx, {
        kind := .decideKernel
        declaration := declName
        tactic := "decide +kernel"
        detail := "`decide +kernel` delegates unbounded reduction to the kernel"
        line := line?
        column := col?
      })
    let goalMetrics ← ctxBefore.runMetaM {} do
      let mut out := #[]
      for g in ti.goalsBefore do
        if let some md := (← getMCtx).findDecl? g then
          let target ← instantiateMVars md.type
          let hasFV := target.hasFVar
          let fvarCount :=
            if hasFV then
              (collectFVars {} target).fvarSet.size
            else
              0
          let sz := target.sizeWithoutSharing
          out := out.push (hasFV, fvarCount, sz)
      return out
    if goalMetrics.isEmpty && (isKernel || isNative) then
      observations := observations.push (ti.stx, {
        declaration := declName
        tactic := "decide"
        metricName := "decide_size"
        metricValue := 0
        isKernel := isKernel
        isNative := isNative
        line := line?
        column := col?
      })
    for (hasFV, fvarCount, sz) in goalMetrics do
      observations := observations.push (ti.stx, {
        declaration := declName
        tactic := "decide"
        metricName := "decide_size"
        metricValue := sz
        hasFVar := hasFV
        isKernel := isKernel
        isNative := isNative
        line := line?
        column := col?
      })
      if hasFV then
        findings := findings.push (ti.stx, {
          kind := .decideFreeVars fvarCount
          declaration := declName
          tactic := "decide"
          detail := s!"`decide` target contains {fvarCount} free variable(s)"
          line := line?
          column := col?
        })
      if sz > cfg.maxDecideSize then
        findings := findings.push (ti.stx, {
          kind := .decideSize sz cfg.maxDecideSize
          declaration := declName
          tactic := "decide"
          detail := s!"`decide` target sizeWithoutSharing is {sz} (limit {cfg.maxDecideSize})"
          line := line?
          column := col?
        })
  return (findings, observations)

/-- Inspect an array of `InfoTree`s, returning deduplicated `(Syntax × DecisionScopeFinding)`
and `(Syntax × DecisionScopeObservation)` pairs. -/
def inspectInfoTreesWithSyntax
    (cfg : DecisionScopeConfig)
    (trees : Array InfoTree)
    (fileMap? : Option FileMap := none) :
    IO (Array (Syntax × DecisionScopeFinding) × Array (Syntax × DecisionScopeObservation)) := do
  if !cfg.enabled then
    return (#[], #[])
  let findingsRef : IO.Ref (Array (Syntax × DecisionScopeFinding)) ← IO.mkRef #[]
  let obsRef : IO.Ref (Array (Syntax × DecisionScopeObservation)) ← IO.mkRef #[]
  let seenFindingsRef : IO.Ref (Array (String × Name × Nat × Nat)) ← IO.mkRef #[]
  let seenObsRef : IO.Ref (Array (String × Name × Nat × Nat)) ← IO.mkRef #[]

  for tree in trees do
    let fallbackDecl := (Lean.Linter.getNewDecls tree).head?.getD .anonymous
    tree.visitM' (postNode := fun ci info _ => do
      let .ofTacticInfo ti := info | return
      let (fs, os) ← inspectTacticNode cfg ci ti fallbackDecl fileMap?
      for (stx, f) in fs do
        let (s, e) := rangeKey stx
        let key := (f.kind.toWire, f.declaration, s, e)
        let seen ← seenFindingsRef.get
        if !seen.contains key then
          seenFindingsRef.set (seen.push key)
          findingsRef.modify (·.push (stx, f))
      for (stx, o) in os do
        let (s, e) := rangeKey stx
        let key := (o.tactic, o.declaration, s, e)
        let seen ← seenObsRef.get
        if !seen.contains key then
          seenObsRef.set (seen.push key)
          obsRef.modify (·.push (stx, o)))

  return (← findingsRef.get, ← obsRef.get)

/-- Programmatic entrypoint: inspect `InfoTree`s under `cfg` and return a `DecisionScopeVerdict`. -/
def analyzeInfoTrees
    (cfg : DecisionScopeConfig)
    (trees : Array InfoTree)
    (fileMap? : Option FileMap := none) : IO DecisionScopeVerdict := do
  let (fs, os) ← inspectInfoTreesWithSyntax cfg trees fileMap?
  return {
    findings := fs.map (·.2)
    observations := os.map (·.2)
  }

-- ============================================================================
-- 4. Registered Lean.Linter.Linter
-- ============================================================================

/-- `Lean.Linter.Linter` enforcing `DecisionScope` over elaborated `InfoTree`s. -/
def decisionScope : Linter where
  run := withSetOptionIn fun _cmdStx => do
    let opts ← getOptions
    let cfg := configFromOptions opts
    unless cfg.enabled do
      return
    let trees := (← get).infoState.trees.toArray
    if trees.isEmpty then
      return
    let fileMap ← getFileMap
    let (findings, observations) ← liftM <| inspectInfoTreesWithSyntax cfg trees (some fileMap)
    if cfg.dump then
      for (stx, obs) in observations do
        logInfoAt stx m!"decisionScope.dump: decl={obs.declaration} tactic={obs.tactic} {obs.metricName}={obs.metricValue} hasFVar={obs.hasFVar} kernel={obs.isKernel} native={obs.isNative}"
    for (stx, f) in findings do
      logLint linter.decisionScope stx m!"{f.kind.toWire} ({f.declaration}): {f.detail}"

initialize addLinter decisionScope

end AspergillusLean.DecisionScope
