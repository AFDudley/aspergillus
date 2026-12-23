import Lean
import AspergillusV2.Types.Values
import AspergillusV2.Types.Values.Count
import AspergillusV2.SyntaxPatch
import AspergillusV2.Dedupe
import AspergillusV2.Certificate
import AspergillusV2.ShellSupport
import AspergillusV2.Temper.ShrinkProof
import AspergillusV2.Temper.Local
import AspergillusV2.Temper.Hoist

/-!
  Pure supporting CST/proof-metric/environment helpers for
  `AspergillusV2Shell.TemperBundleShrinkOps` (`AspergillusV2.Temper.BundleShrinkSupport`).
  - Zero `IO`, zero `Lean.Json`, zero `partial`, zero `unsafe`, zero `sorry`, zero fuel.
  - Zero raw primitives in any domain `structure` or `inductive` field.
  - Standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace AspergillusV2.Temper.BundleShrinkSupport

open Lean
open AspergillusV2.Types.Values
open AspergillusV2.SyntaxPatch
open AspergillusV2.Dedupe
open AspergillusV2.Certificate
open AspergillusV2.ShellSupport
open AspergillusV2.Temper.ShrinkProof
open AspergillusV2.Temper.Local
open AspergillusV2.Temper.Hoist

def countSyntaxNodes : Lean.Syntax → Nat
  | .missing => 1
  | .atom _ _ => 1
  | .ident _ _ _ _ => 1
  | .node _ _ args =>
    args.attach.foldl (init := 1) fun acc ⟨child, _⟩ => acc + countSyntaxNodes child
termination_by stx => sizeOf stx
decreasing_by
  have := Array.sizeOf_lt_of_mem ‹_›
  simp_wf
  omega

def countCommandsCstNodes (cmds : List ParsedCommand) : Nat :=
  cmds.foldl (init := 0) fun acc c => acc + countSyntaxNodes c.stx

def countProofDagNodes (newConsts : Std.HashMap Lean.Name Lean.ConstantInfo) : Nat :=
  newConsts.fold (init := 0) fun acc _ ci =>
    match ci.value? with
    | some v => acc + exprDagNodeCount v
    | none => acc

def axiomsVerdictOf (res : ElabCandidateResult) : ProofAxiomVerdict :=
  if res.nonStandardAxioms.isEmpty then .standardOnly
  else .nonStandard res.nonStandardAxioms

def proofMetricsOf (cstNodes : Nat) (res : ElabCandidateResult) : ProofMetrics :=
  { cstNodes   := FiniteCount.saturate cstNodes
    dagNodes   := FiniteCount.saturate (countProofDagNodes res.newConstants)
    heartbeats := res.heartbeats
    axioms     := axiomsVerdictOf res }

def commandDeclName? (cmd : ParsedCommand) : Option Lean.Name :=
  let rec findIdent (stx : Lean.Syntax) : Option Lean.Name :=
    match stx with
    | .node _ kind args =>
      if kind == ``Lean.Parser.Command.declId then
        match args[0]? with
        | some (Lean.Syntax.ident _ _ nm _) => some nm
        | _ => none
      else
        args.attach.foldl (init := none) fun acc ⟨child, _⟩ =>
          match acc with
          | some r => some r
          | none => findIdent child
    | _ => none
  termination_by sizeOf stx
  decreasing_by
    have := Array.sizeOf_lt_of_mem ‹_›
    simp_wf
    omega
  findIdent cmd.stx

def enclosingDeclName? (cmds : List ParsedCommand) (span : ByteSpan) : Option Lean.Name :=
  cmds.findSome? fun cmd =>
    if cmd.anchor.span.startByte.val ≤ span.startByte.val &&
        span.endByte.val ≤ cmd.anchor.span.endByte.val then
      commandDeclName? cmd
    else none

def allPublicDeclsPreserved (baselineConsts candConsts : Std.HashMap Lean.Name Lean.ConstantInfo) :
    Bool :=
  baselineConsts.fold (init := true) fun ok nm ci =>
    if !ok then false
    else if Lean.isPrivateName nm || nm.isInternal then true
    else
      match candConsts[nm]? with
      | none => false
      | some cci => alphaEqExpr ci.type cci.type

/-- Check that every public declaration AND every explicitly protected declaration (even if
    `private`) preserves its exact α-equal type. -/
def allPublicAndProtectedPreserved (protectedNames : Std.HashSet String)
    (baselineConsts candConsts : Std.HashMap Lean.Name Lean.ConstantInfo) : Bool :=
  if !allPublicDeclsPreserved baselineConsts candConsts then false
  else if protectedNames.isEmpty then true
  else
    baselineConsts.fold (init := true) fun ok nm ci =>
      if !ok then false
      else if protectedNames.contains (AspergillusV2.KernelEnv.userName nm).toString ||
              protectedNames.contains nm.toString then
        match candConsts[nm]? with
        | none => false
        | some cci => alphaEqExpr ci.type cci.type
      else true

/-- True iff a command introduces any non-theorem declaration whose name is in
    `protectedDefNames` (such definitions/inductives must never be altered because
    `Certificate` checks α-identity of their values). -/
def cmdTouchesProtectedDef (protectedDefNames : Std.HashSet String)
    (origConsts : Std.HashMap Lean.Name Lean.ConstantInfo) : Bool :=
  !protectedDefNames.isEmpty &&
  origConsts.toList.any fun (nm, ci) =>
    match ci with
    | .thmInfo _ => false
    | _ =>
      protectedDefNames.contains (AspergillusV2.KernelEnv.userName nm).toString ||
      protectedDefNames.contains nm.toString

/-- Partition protected declarations into:
    - `closureNames`: all protected members (including theorems), kept for `Bundle` / dead-private
      protection and type/axiom preservation.
    - `defNames`: non-theorem declarations (`defnInfo`, `inductInfo`, `opaqueInfo`, etc.) whose
      values must remain α-identical in `Certificate.verifyProtectedClosure` (NEVER shrunk).
      Protected theorems are excluded from `defNames` so `ShrinkProof` can shrink their proof
      bodies while preserving their types and `afterAxioms ⊆ beforeAxioms`. -/
def splitProtectedDefNames (env : Lean.Environment)
    (membersAndCone : List Lean.Name) (extStructs : List Lean.Name) :
    List Lean.Name × Std.HashSet String :=
  let allNames := (membersAndCone.map AspergillusV2.KernelEnv.userName) ++ extStructs
  let nonThmDefs : Std.HashSet String :=
    let base := membersAndCone.foldl (init := ({} : Std.HashSet String)) fun s nm =>
      match env.find? nm with
      | some (.thmInfo _) => s
      | some _            =>
        (s.insert nm.toString).insert (AspergillusV2.KernelEnv.userName nm).toString
      | none              =>
        (s.insert nm.toString).insert (AspergillusV2.KernelEnv.userName nm).toString
    extStructs.foldl (init := base) fun s nm => s.insert nm.toString
  (allNames, nonThmDefs)

def parseSpanPatch (span : ByteSpan) (replacementText : String) :
    Except String RawSpanPatch := do
  let bytes ← SourceBytes.parse replacementText.toUTF8
  let kind := NonEmptyText.ofLiteral "tactic"
  pure { anchor := { nodeKind := kind, span := span }, replacement := bytes }

def collectExistingDeclNames (env : Environment) : Std.HashSet Lean.Name :=
  env.constants.fold (init := ({} : Std.HashSet Lean.Name)) fun acc nm _ => acc.insert nm

private def lineIndent (line : String) : Nat :=
  (line.toList.takeWhile fun c => c == ' ' || c == '\t').length

private def containsSubstring (haystack needle : String) : Bool :=
  (haystack.splitOn needle).length > 1

private def hasMultiStepInlineProof (after : String) : Bool :=
  let t := after.trimAscii.toString
  containsSubstring t ";" || containsSubstring t "·" || containsSubstring t "have "

/-- Fast zero-elaboration source scan detecting whether a file may contain a multi-step `by`
    tactic block eligible for `GoalProofClass`-witnessed proof shrinking. -/
def hasPotentialMultiStepProofSource (src : SourceBytes) : Bool :=
  match String.fromUTF8? src.raw with
  | none => false
  | some text =>
    let lines := text.splitOn "\n"
    let rec go : List String → Bool
      | [] => false
      | line :: rest =>
        let trimmed := line.trimAscii.toString
        if trimmed.startsWith "--" then go rest
        else
          let baseInd := lineIndent line
          let hasByEnd := trimmed.endsWith ":= by" || trimmed.endsWith " by" || trimmed == "by"
          let inlineHit :=
            match trimmed.splitOn ":= by " with
            | _ :: after :: _ => hasMultiStepInlineProof after
            | _ => false
          if inlineHit then true
          else if hasByEnd then
            let proofLines :=
              rest.takeWhile fun l =>
                let lt := l.trimAscii.toString
                lt.isEmpty || lt.startsWith "--" || lineIndent l > baseInd
            let nonEmpty :=
              proofLines.filter fun l =>
                let lt := l.trimAscii.toString
                !lt.isEmpty && !lt.startsWith "--"
            match nonEmpty with
            | _ :: _ :: _ => true
            | _ => go rest
          else
            go rest
    go lines

/-- Pure fast-path predicate for `Temper.Local` only: true iff module `modName` has a
    `reexportWrapperTheorem`, `aliasHypothesis`, or `else if` scalar-chain candidate. -/
def moduleNeedsLocalPass (env : Environment) (modName : String) (src : SourceBytes)
    (protectedRoots : List ProtectedRoot) : Bool :=
  let envHasLocal :=
    match env.header.moduleNames.findIdx? (fun mn => mn.toString == modName) with
    | none => false
    | some idx =>
      if h : idx < env.header.moduleData.size then
        let md := env.header.moduleData[idx]
        (md.constNames.zip md.constants).any fun (nm, ci) =>
          if AspergillusV2.TypeDoctrine.isStructuralAuxDecl env nm then false
          else
            match ci with
            | .thmInfo tv =>
              (!isProtectedName protectedRoots nm && (reexportTargetOf? env nm).isSome) ||
                hasAliasBinderInType tv.type
            | .defnInfo dv =>
              hasAliasBinderInType dv.type
            | _ => false
      else false
  if envHasLocal then true
  else
    match String.fromUTF8? src.raw with
    | some s => containsSubstring s "else if"
    | none   => false

/-- Pure fast-path predicate: true iff module `modName` has at least one real `Temper` candidate
    (dead private decl, `reexportWrapperTheorem`, `aliasHypothesis`, `rawScalarIfChain`,
    `Hoist` cluster member, `Fca` struct bundle candidate, or potentially shrinkable multi-step
    `by` proof). Modules where this returns `false` are skipped in <1 ms without
    `preloadEnvWithParsers` or `elaborateCandidate`. -/
def moduleNeedsTemperPass (env : Environment) (modName : String) (src : SourceBytes)
    (deadPrivMods : Std.HashSet String) (hoistMods : Std.HashSet String)
    (bundleMods : Std.HashSet String)
    (protectedRoots : List ProtectedRoot) : Bool :=
  deadPrivMods.contains modName ||
  hoistMods.contains modName ||
  bundleMods.contains modName ||
  moduleNeedsLocalPass env modName src protectedRoots ||
  hasPotentialMultiStepProofSource src

/-- Parse a dotted Lean constant name (including numeric components such as private indices)
    without string-eval heuristics. -/
def parseDottedName (s : String) : Lean.Name :=
  (s.splitOn ".").foldl (init := Lean.Name.anonymous) fun acc part =>
    if part.isEmpty then acc
    else
      match part.toNat? with
      | some n => Lean.Name.num acc n
      | none   => Lean.Name.str acc part

/-- Return `true` iff any constant in `candConsts` introduces a reference to a forbidden
    escape hatch / total-fallback constant (`TypeDoctrine.isForbiddenEscapeHatch`) not already
    referenced in `initConsts` (prevents `grind`/`simp_all` proof terms from introducing
    `Option.getD` or `!` helpers that violate `aspergillus check`). -/
def candIntroducesForbiddenEscapeHatch
    (initConsts candConsts : Std.HashMap Lean.Name Lean.ConstantInfo) : Bool :=
  let origEsc : Std.HashSet Lean.Name :=
    initConsts.fold (init := {}) fun s _ ci =>
      (AspergillusV2.KernelEnv.usedConstants ci).foldl (init := s) fun acc c =>
        if AspergillusV2.TypeDoctrine.isForbiddenEscapeHatch c then acc.insert c else acc
  candConsts.toList.any fun (_, ci) =>
    (AspergillusV2.KernelEnv.usedConstants ci).any fun c =>
      AspergillusV2.TypeDoctrine.isForbiddenEscapeHatch c && !origEsc.contains c

/-- Apply per-command `(origConsts, finalConsts)` replacements from Phase B onto `baseConsts`
    so dead-private reachability immediately sees private lemmas orphaned by proof shrinking
    without any extra full-file elaboration. -/
def applyCmdConstDeltas (baseConsts : Std.HashMap Lean.Name Lean.ConstantInfo)
    (deltas : List (Std.HashMap Lean.Name Lean.ConstantInfo × Std.HashMap Lean.Name Lean.ConstantInfo)) :
    Std.HashMap Lean.Name Lean.ConstantInfo :=
  deltas.foldl (init := baseConsts) fun acc (origCs, finalCs) =>
    let pruned := origCs.fold (init := acc) fun m nm _ => m.erase nm
    finalCs.fold (init := pruned) fun m nm ci => m.insert nm ci

def countNewlinesInRange (raw : ByteArray) (hi i acc : Nat) : Nat :=
  if h : i < hi then
    if hsz : i < raw.size then
      let acc' := if raw[i]'hsz == (10 : UInt8) then acc + 1 else acc
      countNewlinesInRange raw hi (i + 1) acc'
    else acc
  else acc
termination_by hi - i
decreasing_by omega

/-- Count LF (`\n`) bytes inside `[startByte, endByte)` of `src` (total, zero `!`, zero `partial`). -/
def countNewlinesInSpan (src : SourceBytes) (startByte endByte : Nat) : Nat :=
  let hi := Nat.min endByte src.raw.size
  countNewlinesInRange src.raw hi (Nat.min startByte hi) 0

/-- Retain only high-ROI multi-line tactic subtrees spanning at least `minSpanLines` source lines
    (`minSpanLines - 1` newlines inside the span). -/
def filterMultiLineGoalSpans (src : SourceBytes) (minSpanLines : Nat)
    (snaps : List TacticSnapshot) : List TacticSnapshot :=
  if minSpanLines ≤ 1 then snaps
  else
    let minNewlines := minSpanLines - 1
    snaps.filter fun s =>
      countNewlinesInSpan src s.span.startByte.val s.span.endByte.val ≥ minNewlines

/-- Deterministic cumulative raw-heartbeat budget (`IO.getNumHeartbeats` units) for
    single-command proof shrinking (covers BOTH `MetaM` pre-filter and full-command probes). -/
def computeCmdHbBudget (origHb : Nat) : Nat :=
  Nat.max 4000000 (origHb * 8)

def spansOverlap (a b : AspergillusV2.Contraction.SpanEdit) : Bool :=
  !(a.anchor.span.endByte.val ≤ b.anchor.span.startByte.val ||
    b.anchor.span.endByte.val ≤ a.anchor.span.startByte.val)

/-- Greedily select a maximal pairwise-disjoint subset of `edits`, preserving priority order. -/
def selectDisjointEdits (edits : List AspergillusV2.Contraction.SpanEdit) :
    List AspergillusV2.Contraction.SpanEdit :=
  (edits.foldl (init := []) fun kept e =>
    if kept.any (spansOverlap e) then kept else e :: kept).reverse

def isHaveOrLetEdit (e : AspergillusV2.Contraction.SpanEdit) : Bool :=
  isRemovableHaveOrLetKind (parseDottedName e.anchor.nodeKind.raw)

def isUnusedDiagnosticText (txt : String) : Bool :=
  (txt.splitOn "unused simp argument").length > 1 ||
  (txt.splitOn "This simp argument is unused").length > 1 ||
  (txt.splitOn "unused variable").length > 1 ||
  (txt.splitOn "unusedSimpArgs").length > 1 ||
  (txt.splitOn "unusedVariables").length > 1

/-- O(N) pure derivation of intra-module hoist candidate modules directly from an already-computed
    `DedupeReport` plus sibling shared-leaf method stems (zero duplicate `AntiUnify`/`Stitch`). -/
def hoistCandidateModsFromDedupe (env : Environment) (targetMods : List NonEmptyText)
    (dedupeRep : DedupeReport) : Std.HashSet String :=
  let fromClusters : Std.HashSet String :=
    dedupeRep.nearMissClusters.foldl (init := {}) fun s cl =>
      (cl.first :: cl.second :: cl.rest).foldl (init := s) fun acc inst => acc.insert inst.member.moduleName.raw
  let fromStitch : Std.HashSet String :=
    dedupeRep.stitchAbstractions.foldl (init := fromClusters) fun s ab =>
      (ab.first :: ab.second :: ab.rest).foldl (init := s) fun acc site => acc.insert site.member.moduleName.raw
  targetMods.foldl (init := fromStitch) fun acc modNe =>
    let modStr := modNe.raw
    if acc.contains modStr then acc
    else
      let hasSharedLeafStem : Bool :=
        match env.header.moduleNames.findIdx? (fun mn => mn.toString == modStr) with
        | none => false
        | some idx =>
          if h : idx < env.header.moduleData.size then
            let md := env.header.moduleData[idx]
            let counts :=
              (md.constNames.zip md.constants).foldl (init := ({} : Std.HashMap String Nat)) fun m (nm, ci) =>
                match ci with
                | .defnInfo _ =>
                  if AspergillusV2.TypeDoctrine.isStructuralAuxDecl env nm then m
                  else
                    match ((AspergillusV2.KernelEnv.userName nm).toString.splitOn ".").reverse with
                    | leaf :: _ :: _ =>
                      if leaf.isEmpty then m
                      else
                        let prev := match m[leaf]? with | some c => c | none => 0
                        m.insert leaf (prev + 1)
                    | _ => m
                | _ => m
            counts.toList.any fun (_, n) => n ≥ 2
          else false
      if hasSharedLeafStem == true then acc.insert modStr else acc

/-- Partition `uncachedMods` so large modules (`≥ 25 KB`) run as dedicated singleton workers
    scheduled largest-first (LPT) while smaller modules share `.olean` bases in batches of ≤ 4. -/
def planLptSharedBaseBatches
    (uncachedMods : List String)
    (sizeMap : Std.HashMap String Nat)
    (importKeysMap : Std.HashMap String (List (Lean.Name × Bool)))
    (localDepsMap : Std.HashMap String (List String))
    (maxBatchSize : Nat := 4) : List (List String) :=
  let modSize (m : String) : Nat := match sizeMap[m]? with | some sz => sz | none => 0
  let largeMods :=
    (uncachedMods.filter fun m => modSize m ≥ 25000).mergeSort fun a b => modSize b ≤ modSize a
  let smallMods := uncachedMods.filter fun m => modSize m < 25000
  let smallBatches := planSharedBaseBatches smallMods importKeysMap localDepsMap maxBatchSize
  let sortedSmall := smallBatches.mergeSort fun a b =>
    let sa := a.foldl (fun acc m => acc + modSize m) 0
    let sb := b.foldl (fun acc m => acc + modSize m) 0
    sb ≤ sa
  (largeMods.map fun m => [m]) ++ sortedSmall

/-- Construct a zero-elaboration baseline `ElabCandidateResult` directly from an already-compiled
    repository `preEnv` and the target module's constants, along with the subset of
    `protectedRoots` visible in `baseEnv ∪ modConsts` (so `Certificate.verifyProtectedClosure`
    matches single-module elaboration identically without re-elaborating or replaying `src`). -/
def mkPrebuiltBaselineElab (baseEnv preEnv : Environment)
    (modConsts : Std.HashMap Lean.Name Lean.ConstantInfo)
    (protectedRoots : List ProtectedRoot) : ElabCandidateResult × List ProtectedRoot :=
  let preElab : ElabCandidateResult := {
    status            := .accepted
    errors            := []
    warnings          := []
    heartbeats        := FiniteCount.saturate 200000
    tactics           := []
    newConstants      := modConsts
    nonStandardAxioms := []
    replay            := .clean
    postEnv           := preEnv
  }
  let modProtRoots := protectedRoots.filter fun r =>
    (baseEnv.find? r.name).isSome || modConsts.contains r.name
  (preElab, modProtRoots)

/-- Head identifier of a rewrite-rule term: `f`, `@f`, `f.{u}`, `(f)`, `(f : T)`, and `f x y`
    all resolve to `f`. Arguments are not targets, and other term shapes name no constant. -/
private def headIdent? (stx : Lean.Syntax) : Option Lean.Name :=
  match stx with
  | .ident _ _ nm _ => some nm
  | .node _ kind args =>
    let headIdx? : Option Nat :=
      if kind == ``Lean.Parser.Term.app || kind == ``Lean.Parser.Term.explicitUniv ||
          kind == Lean.choiceKind then some 0
      else if kind == ``Lean.Parser.Term.explicit || kind == ``Lean.Parser.Term.paren ||
          kind == ``Lean.Parser.Term.typeAscription then some 1
      else none
    match headIdx? with
    | none => none
    | some i =>
      match _h : args[i]? with
      | none => none
      | some child => headIdent? child
  | _ => none
termination_by sizeOf stx
decreasing_by
  have := Array.sizeOf_lt_of_mem (Array.mem_of_getElem? _h)
  simp_wf
  omega

/-- Targets named directly by one tactic node: the identifier list of `unfold`/`delta` (never the
    `at h` location) or the head of a `simp` lemma / `rw` rule term. -/
private def unfoldTargetsOfNode (kind : Lean.SyntaxNodeKind) (args : Array Lean.Syntax) :
    List Lean.Name :=
  if kind == ``Lean.Parser.Tactic.unfold || kind == ``Lean.Parser.Tactic.Conv.unfold ||
      kind == ``Lean.Parser.Tactic.delta || kind == ``Lean.Parser.Tactic.Conv.delta then
    match args[1]? with
    | some (Lean.Syntax.node _ _ ids) => ids.toList.filterMap headIdent?
    | _ => []
  else if kind == ``Lean.Parser.Tactic.simpLemma || kind == ``Lean.Parser.Tactic.rwRule then
    match args.back? with
    | some term => (headIdent? term).toList
    | none => []
  else []

/-- Every constant name targeted by `unfold`, `delta`, a `simp`-family lemma, or a `rw`-family rule
    anywhere inside `stx` (tactic and `conv` modes). Erased simp lemmas (`-foo`) are not targets. -/
def collectTacticUnfoldTargetsFromStx (stx : Lean.Syntax) : List Lean.Name :=
  match stx with
  | .node _ kind args =>
    args.attach.foldl (init := unfoldTargetsOfNode kind args) fun acc ⟨child, _⟩ =>
      collectTacticUnfoldTargetsFromStx child ++ acc
  | _ => []
termination_by sizeOf stx
decreasing_by
  have := Array.sizeOf_lt_of_mem ‹_›
  simp_wf
  omega

/-- Union of `collectTacticUnfoldTargetsFromStx` over all commands of a module. -/
def collectTacticUnfoldTargets (cmds : List ParsedCommand) : Std.HashSet Lean.Name :=
  cmds.foldl (init := {}) fun acc c => acc.insertMany (collectTacticUnfoldTargetsFromStx c.stx)

/-- Drop a trailing equation-lemma component (`.eq_def` or `.eq_<digits>`). -/
def stripEqSuffix (nm : Lean.Name) : Lean.Name :=
  match nm with
  | .str p s =>
    if s == Lean.Meta.unfoldThmSuffix || Lean.Meta.isEqnReservedNameSuffix s then p else nm
  | _ => nm

/-- True iff the components of the non-anonymous name `suffix` end `full`. -/
def nameHasSuffix (full suffix : Lean.Name) : Bool :=
  match full, suffix with
  | .str p s, .str q t => s == t && (q.isAnonymous || nameHasSuffix p q)
  | .num p m, .num q n => m == n && (q.isAnonymous || nameHasSuffix p q)
  | _, _ => false

/-- `Lean.Name.appendCore` is component append. (`++` on `Name` also relocates macro scopes and
    panics when both sides carry them, so no unconditional suffix law holds for it.) -/
@[simp] theorem nameHasSuffix_append (ns nm : Lean.Name) (h : nm ≠ .anonymous) :
    nameHasSuffix (ns.appendCore nm) nm = true := by
  induction nm with
  | anonymous => exact absurd rfl h
  | str p s ih =>
    change (s == s && (p.isAnonymous || nameHasSuffix (ns.appendCore p) p)) = true
    cases p with
    | anonymous => exact (Bool.and_true _).trans (beq_self_eq_true s)
    | _ => rw [ih nofun, beq_self_eq_true, Bool.or_true, Bool.and_true]
  | num p n ih =>
    change (n == n && (p.isAnonymous || nameHasSuffix (ns.appendCore p) p)) = true
    cases p with
    | anonymous => exact (Bool.and_true _).trans (beq_self_eq_true n)
    | _ => rw [ih nofun, beq_self_eq_true, Bool.or_true, Bool.and_true]

private theorem anonymous_appendCore (nm : Lean.Name) : Lean.Name.anonymous.appendCore nm = nm := by
  induction nm with
  | anonymous => rfl
  | str p s ih => exact congrArg (Lean.Name.str · s) ih
  | num p n ih => exact congrArg (Lean.Name.num · n) ih

@[simp] theorem nameHasSuffix_self (nm : Lean.Name) (h : nm ≠ .anonymous) :
    nameHasSuffix nm nm = true := by
  have := nameHasSuffix_append .anonymous nm h
  rwa [anonymous_appendCore] at this

/-- Collect public definitions that are BOTH referenced by a theorem (`.thmInfo`) AND explicitly
    targeted by `unfold`/`delta`/`simp`/`rw` in some other checked module `M ≠ modName`.
    Intersecting kernel theorem references with per-module tactic targets avoids false positives from
    unrelated modules (e.g. local `unfold parse`) while precisely protecting downstream
    `unfold`/`split` proofs. -/
def collectExternallyUnfoldedDecls
    (env : Environment) (modName : String)
    (otherTargets : Std.HashMap String (Std.HashSet Lean.Name)) : Std.HashSet Lean.Name :=
  env.header.moduleNames.zipIdx.foldl (init := {}) fun acc (mn, idx) =>
    let mnStr := mn.toString
    if mnStr == modName then acc
    else
      match otherTargets[mnStr]? with
      | none => acc
      | some rawTargets =>
        let targets : List Lean.Name :=
          rawTargets.fold (init := []) fun ts t =>
            let base := stripEqSuffix t
            if base.isAnonymous then ts else base :: ts
        if targets.isEmpty then acc
        else if h : idx < env.header.moduleData.size then
          let used : Std.HashSet Lean.Name :=
            env.header.moduleData[idx].constants.foldl (init := {}) fun s ci =>
              match ci with
              | .thmInfo _ => s.insertMany (AspergillusV2.KernelEnv.usedConstants ci)
              | _ => s
          used.fold (init := acc) fun s c =>
            if !Lean.isPrivateName c && targets.any (nameHasSuffix c) then s.insert c else s
        else acc

/-- Lowest common ancestor pure module in `orderedNames` for `sopMods` (`none` if `< 2` distinct). -/
def findSopLibraryHomeModule (orderedNames sopMods : List String)
    (localDepsMap : Std.HashMap String (List String)) (pureMods : Std.HashSet String) :
    Option String :=
  match sopMods.eraseDups with
  | [] | [_] => none
  | _ :: _ :: _ =>
    let ancMap : Std.HashMap String (Std.HashSet String) :=
      orderedNames.foldl (init := {}) fun am m =>
        let deps := match localDepsMap[m]? with | some ds => ds | none => []
        let anc := deps.foldl (init := ({} : Std.HashSet String).insert m) fun s d =>
          match am[d]? with | some dAnc => dAnc.fold (init := s) (·.insert ·) | none => s.insert d
        am.insert m anc
    let commonAncs := orderedNames.filter fun c => pureMods.contains c &&
      sopMods.all fun s => match ancMap[s]? with | some st => st.contains c | none => false
    let best := commonAncs.foldl (init := (none : Option (String × Nat))) fun acc c =>
      let sz := match ancMap[c]? with | some st => st.size | none => 0
      match acc with | none => some (c, sz) | some (_, bsz) => if sz ≥ bsz then some (c, sz) else acc
    best.map Prod.fst

theorem findSopLibraryHomeModule_lt_two (orderedNames sopMods : List String)
    (localDepsMap : Std.HashMap String (List String)) (pureMods : Std.HashSet String)
    (h : sopMods.eraseDups.length < 2) :
    findSopLibraryHomeModule orderedNames sopMods localDepsMap pureMods = none := by
  unfold findSopLibraryHomeModule; split <;> first | rfl | (rename_i hd; simp [hd] at h; omega)

theorem findSopLibraryHomeModule_mem_pure (orderedNames sopMods : List String)
    (localDepsMap : Std.HashMap String (List String)) (pureMods : Std.HashSet String) (hMod : String)
    (heq : findSopLibraryHomeModule orderedNames sopMods localDepsMap pureMods = some hMod) :
    pureMods.contains hMod = true := by
  unfold findSopLibraryHomeModule at heq; split at heq <;> try cases heq
  obtain ⟨p, hb, rfl⟩ := Option.map_eq_some_iff.mp heq
  suffices ∀ (cs : List String) (acc : Option (String × Nat)),
      (∀ c ∈ cs, pureMods.contains c = true) → (∀ r, acc = some r → pureMods.contains r.1 = true) →
      ∀ q, cs.foldl _ acc = some q → pureMods.contains q.1 = true from
    this _ none (fun _ hc => (Bool.and_eq_true _ _ |>.mp (List.mem_filter.mp hc).2).1)
      (fun _ h => by cases h) p hb
  intro cs; induction cs with
  | nil => intro _ _ ha _ hq; exact ha _ hq
  | cons c l ih =>
    intro acc hm ha q hq; refine ih _ (fun x hx => hm x (List.mem_cons_of_mem c hx)) (fun r hr => ?_) q hq
    cases acc with
    | none => cases hr; exact hm c List.mem_cons_self
    | some _ => dsimp only at hr; split at hr <;> split at hr <;> cases hr <;> first | exact hm c List.mem_cons_self | exact ha r rfl

end AspergillusV2.Temper.BundleShrinkSupport
