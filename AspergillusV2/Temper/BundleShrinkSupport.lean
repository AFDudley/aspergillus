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

def collectExprConstRefs (e : Expr) (acc : Std.HashSet Lean.Name) :
    Std.HashSet Lean.Name :=
  match e with
  | .const nm _ => acc.insert nm
  | .app f a => collectExprConstRefs a (collectExprConstRefs f acc)
  | .lam _ d b _ => collectExprConstRefs b (collectExprConstRefs d acc)
  | .forallE _ d b _ => collectExprConstRefs b (collectExprConstRefs d acc)
  | .letE _ t v b _ => collectExprConstRefs b (collectExprConstRefs v (collectExprConstRefs t acc))
  | .mdata _ inner => collectExprConstRefs inner acc
  | .proj _ _ inner => collectExprConstRefs inner acc
  | _ => acc

def extractUsedLemmaNames (env : Environment)
    (newConsts : Std.HashMap Lean.Name Lean.ConstantInfo)
    (targetDecl? : Option Lean.Name) : List NonEmptyText :=
  let refs :=
    match targetDecl? with
    | some nm =>
      match newConsts[nm]? with
      | some (ci : ConstantInfo) =>
        match ci.value? with
        | some v => collectExprConstRefs v {}
        | none => {}
      | none => {}
    | none =>
      newConsts.fold (init := ({} : Std.HashSet Lean.Name)) fun acc _ (ci : ConstantInfo) =>
        match ci.value? with
        | some v => collectExprConstRefs v acc
        | none => acc
  let names := refs.fold (init := ([] : List String)) fun acc (nm : Lean.Name) =>
    if nm.isInternal || nm.hasMacroScopes then acc
    else
      match env.find? nm with
      | some (.thmInfo _) => nm.toString :: acc
      | _ => acc
  let sorted := (names.mergeSort (· ≤ ·)).take 16
  sorted.filterMap fun s =>
    match NonEmptyText.parse s with
    | .ok ne => some ne
    | .error _ => none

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

def parseSpanPatch (span : ByteSpan) (replacementText : String) :
    Except String RawSpanPatch := do
  let bytes ← SourceBytes.parse replacementText.toUTF8
  let kind := NonEmptyText.ofLiteral "tactic"
  pure { anchor := { nodeKind := kind, span := span }, replacement := bytes }

def collectExistingDeclNames (env : Environment) : Std.HashSet Lean.Name :=
  env.constants.fold (init := ({} : Std.HashSet Lean.Name)) fun acc nm _ => acc.insert nm

private def lineIndent (line : String) : Nat :=
  (line.toList.takeWhile fun c => c == ' ' || c == '\t').length

/-- Fast zero-elaboration source scan detecting whether a file may contain a multi-step or
    non-trivial `by` tactic block eligible for proof shrinking. -/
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
            | _ :: after :: _ => isShrinkableTacticSlice after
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
            | [] => go rest
            | [only] =>
              if isShrinkableTacticSlice only then true else go rest
            | _ :: _ :: _ => true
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
      let rep := analyzeNearMissClones targets
      if rep.clusters.isEmpty then acc else acc.insert modStr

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
    | some s => hasSubstr s "else if"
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

end AspergillusV2.Temper.BundleShrinkSupport
