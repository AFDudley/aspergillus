import Lean
import AspergillusV2.Types.Values
import AspergillusV2.KernelEnv
import AspergillusV2.TypeDoctrine
import AspergillusV2.Certificate

/-!
  In-process Tier-2 entailment bridge verifier (`AspergillusV2Shell.CertificateOps`,
  `INV-CERT-01`).

  - Deliberately imports ZERO `AspergillusV2Shell.ExternalTool` / `AspergillusV2Shell.Store`
    modules and invokes ZERO subprocesses.
  - All pure types and helpers (`BridgeSource`, `collectSnapshotMap`, `checkReplayedAxioms`,
    `collectNewConstants`, `mkReplayFailed`) live in `AspergillusV2.Certificate`; this thin
    shell adapter executes `Lean.Elab.IO.processCommands` and `Lean.Kernel.Environment.replay`
    in-memory and mints a `BridgeWitness` strictly when replay and standard-axiom checks pass.
  - Zero `partial`, zero `unsafe`, zero `sorry`, zero fuel, zero `!`/`getD`/`panic*`.
-/

namespace AspergillusV2Shell.CertificateOps

open Lean
open AspergillusV2.Types.Values
open AspergillusV2.KernelEnv
open AspergillusV2.Certificate

export AspergillusV2.Certificate (BridgeSource)

/-- Verify a Tier-2 strong-form entailment bridge `Cand.T → _BaseSnap.T` by kernel replay
    (`Lean.Kernel.Environment.replay`) and standard-axiom verification. Mints `BridgeWitness`
    strictly when elaboration, kernel replay, statement matching, and axiom checks all pass. -/
def verifyEntailmentBridge
    (baseEnv candEnv : Environment)
    (rootName : Name)
    (bridge : BridgeSource) : IO (Except CertFailure BridgeWitness) := do
  let baseMap := envConstMap baseEnv
  let candMap := envConstMap candEnv
  let some baseInfo := baseMap[rootName]?
    | return .error (.missingProtectedDecl rootName
        (NonEmptyText.ofOr "missing: " s!"protected theorem '{rootName}' missing from base environment"))
  let some candInfo := candMap[rootName]?
    | return .error (.missingProtectedDecl rootName
        (NonEmptyText.ofOr "missing: " s!"protected theorem '{rootName}' missing from candidate environment"))
  if baseInfo.levelParams != candInfo.levelParams then
    return .error (mkReplayFailed rootName
      s!"universe level parameters changed for '{rootName}' (base={baseInfo.levelParams}, cand={candInfo.levelParams})")
  let (alteredSet, snapMap) := collectSnapshotMap baseMap candMap rootName
  let snapBaseType :=
    if alteredSet.isEmpty then baseInfo.type
    else renameExprConsts alteredSet baseInfo.type
  let expectedBridgeType : Expr :=
    .forallE `hCand candInfo.type (snapBaseType.liftLooseBVars 0 1) .default
  let bName := bridge.bridgeName
  if candMap.contains bName then
    return .error (mkReplayFailed rootName
      s!"bridge constant name '{bName}' already exists in candidate environment")
  -- If any base-closure definitions diverged, replay their `_BaseSnap` copies first so the
  -- bridge environment contains the exact un-weakened base specification.
  let baseForBridgeEnv : Environment ←
    if snapMap.isEmpty then
      pure candEnv
    else
      try
        let kEnv ← Lean.Kernel.Environment.replay snapMap candEnv.toKernelEnv
        pure (Environment.ofKernelEnv kEnv)
      catch e =>
        return .error (mkReplayFailed rootName
          s!"failed replaying base snapshot for '{rootName}': {e}")
  let baseForBridgeMap := envConstMap baseForBridgeEnv
  let replayMapRes : Except CertFailure (Std.HashMap Name ConstantInfo) ←
    match bridge with
    | .proofExpr bridgeName proof =>
      let thmInfo : ConstantInfo := .thmInfo {
        name        := bridgeName
        levelParams := candInfo.levelParams
        type        := expectedBridgeType
        value       := proof
      }
      pure (.ok (snapMap.insert bridgeName thmInfo))
    | .proofSource bridgeName source =>
      let inputCtx := Lean.Parser.mkInputContext source.raw s!"<bridge:{rootName}>"
      let cmdState := Lean.Elab.Command.mkState baseForBridgeEnv {} {}
      let st ← Lean.Elab.IO.processCommands inputCtx {} cmdState
      if st.commandState.messages.hasErrors then
        let errs ← st.commandState.messages.toList.filterMapM fun msg =>
          if msg.severity == .error then do pure (some (← msg.toString)) else pure none
        return .error (mkReplayFailed rootName
          s!"bridge elaboration failed for '{rootName}': {String.intercalate "; " errs}")
      let elabMap := envConstMap st.commandState.env
      let some ci := elabMap[bridgeName]?
        | return .error (mkReplayFailed rootName
            s!"bridge source did not declare expected theorem '{bridgeName}'")
      match ci with
      | .thmInfo tv =>
        if tv.levelParams != candInfo.levelParams then
          return .error (mkReplayFailed rootName
            s!"bridge '{bridgeName}' levelParams {tv.levelParams} do not match '{rootName}' levelParams {candInfo.levelParams}")
        if !alphaEqExpr tv.type expectedBridgeType then
          return .error (.unentailedStatement rootName
            (NonEmptyText.ofOr "statement: "
              s!"bridge '{bridgeName}' type does not match `Cand.{rootName} → _BaseSnap.{rootName}`"))
        let newConsts := collectNewConstants baseForBridgeMap elabMap
        let merged := snapMap.fold (init := newConsts) fun acc nm sci => acc.insert nm sci
        pure (.ok merged)
      | _ =>
        return .error (mkReplayFailed rootName
          s!"bridge '{bridgeName}' must be declared as a `theorem`, not a def/axiom/opaque")
  let replayMap ←
    match replayMapRes with
    | .ok m => pure m
    | .error f => return .error f
  let replayedKernelEnv ←
    try
      Lean.Kernel.Environment.replay replayMap candEnv.toKernelEnv
    catch e =>
      return .error (mkReplayFailed rootName
        s!"kernel replay rejected bridge '{bName}' for '{rootName}': {e}")
  match replayedKernelEnv.find? bName with
  | some (.thmInfo _) =>
    let postMap := replayMap.fold (init := candMap) fun acc nm ci => acc.insert nm ci
    match checkReplayedAxioms postMap replayMap rootName bName with
    | some failure => return .error failure
    | none =>
      return .ok (BridgeWitness.mintAfterReplay
        rootName bName baseInfo.levelParams candInfo.levelParams baseInfo.type candInfo.type)
  | _ =>
    return .error (mkReplayFailed rootName
      s!"kernel replay did not produce theorem '{bName}' for '{rootName}'")

end AspergillusV2Shell.CertificateOps
