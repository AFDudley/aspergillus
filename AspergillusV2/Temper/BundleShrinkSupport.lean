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

/-- Build the set of module names that participate in an intra-module `Temper.Hoist` near-miss
    clone cluster directly from `preLoaded.env` without calling `preloadEnvWithParsers` or
    `elaborateCandidate`. -/
def detectHoistCandidateModules (env : Environment) (targetMods : List NonEmptyText) :
    Std.HashSet String :=
  targetMods.foldl (init := {}) fun acc modNe =>
    let modStr := modNe.raw
    let targets : List AntiUnifyTarget :=
      match env.header.moduleNames.findIdx? (fun mn => mn.toString == modStr) with
      | none => []
      | some idx =>
        if h : idx < env.header.moduleData.size then
          let md := env.header.moduleData[idx]
          (md.constNames.zip md.constants).toList.filterMap fun (nm, ci) =>
            match ci with
            | .defnInfo dv =>
              if AspergillusV2.TypeDoctrine.isStructuralAuxDecl env nm then none
              else
                let ir := lowerCompDefParametric env [] nm dv
                if (irRootDagNodes ir).val < 5 then none
                else
                  let selfRec : SelfRecFlag :=
                    if ir.nodes.any (fun n => match n.kind with | .selfRec _ => true | _ => false) then
                      .selfRecursive
                    else .nonRecursive
                  some {
                    member := {
                      declName   := NonEmptyText.ofOr "decl" (AspergillusV2.KernelEnv.userName nm).toString
                      moduleName := modNe
                    }
                    targetKind := .compDef
                    ir         := ir
                    selfRec    := selfRec
                    topInduct  := .absent
                  }
            | _ => none
        else []
    if targets.length < 2 then acc
    else
      let hasSharedLeafStem : Bool :=
        let leaves := targets.filterMap fun t =>
          match (t.member.declName.raw.splitOn ".").reverse with
          | leaf :: _ :: _ => if leaf.isEmpty then none else some leaf
          | _ => none
        let counts := leaves.foldl (init := ({} : Std.HashMap String Nat)) fun m l =>
          let prev := match m[l]? with | some c => c | none => 0
          m.insert l (prev + 1)
        counts.toList.any fun (_, n) => n ≥ 2
      if hasSharedLeafStem then acc.insert modStr
      else
        let auRep := analyzeNearMissClones targets
        if !auRep.clusters.isEmpty then acc.insert modStr
        else
          let stitchRep := Stitch.analyzeStitchAbstractions (collectStitchItemsFromTargets targets)
          if stitchRep.abstractions.isEmpty then acc else acc.insert modStr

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
    single-command proof shrinking. -/
def computeCmdHbBudget (origHb : Nat) : Nat :=
  Nat.max 400000 (origHb * 4)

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

end AspergillusV2.Temper.BundleShrinkSupport
