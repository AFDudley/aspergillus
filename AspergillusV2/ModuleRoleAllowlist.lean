import Lean
import AspergillusV2.Types.Values
import AspergillusV2.Types.Domain
import AspergillusV2.KernelEnv
import AspergillusV2.TypeDoctrine

/-!
  Pure prescriptive module-role declaration/form allowlist (`AspergillusV2.ModuleRoleAllowlist`).

  Enforces the architectural boundary across every module role in a Lake build graph by
  classifying every non-auxiliary user `ConstantInfo` in `Lean.Environment` into a closed
  `DeclForm` and verifying it against the single authoritative `allowedFormForRole` matrix
  (zero wildcards — adding any `ModuleRole` or `DeclForm` forces an explicit compile-time
  decision under `warningAsError = true`).

  - Zero `IO`, zero `Lean.Json`, zero `partial`, zero `sorry`, zero `unsafe`, zero arbitrary fuel.
  - Zero raw primitives (`String`, `Nat`, `Bool`, `Option`, `ByteArray`, ...) in any `structure`
    or `inductive` field.
  - Zero `!`, `getD`, `headD`, `getLastD`, `panic*`, or `pathExists`.
  - Compatible with `Lean.importModules ... (loadExts := false)`: inspects `env.constants`,
    `env.header`, `env.getModuleIdxFor?`, and `.olean` module entries
    (`PersistentEnvExtension.getModuleEntries`) only — never calls `getState`.
  - Standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace AspergillusV2.ModuleRoleAllowlist

open Lean
open AspergillusV2.Types.Values
open AspergillusV2.Types.Domain
open AspergillusV2.KernelEnv
open AspergillusV2.TypeDoctrine

/-! ### Section 1: Closed Domain Types (Zero Raw Primitives) -/

/-- Closed architectural role assigned to each module in a Lake build graph. -/
inductive ModuleRole where
  | domainPure
  | inspectionPure
  | shell
  | trampoline
  | exe
  | metaLib
  | test
  deriving Repr, BEq, DecidableEq

namespace ModuleRole

/-- Exhaustive list of all `ModuleRole` constructors. -/
def all : List ModuleRole := [
  .domainPure,
  .inspectionPure,
  .shell,
  .trampoline,
  .exe,
  .metaLib,
  .test
]

/-- Stable non-empty machine-readable identifier for each `ModuleRole`. -/
def code : ModuleRole → NonEmptyText
  | .domainPure     => NonEmptyText.ofLiteral "domainPure"
  | .inspectionPure => NonEmptyText.ofLiteral "inspectionPure"
  | .shell          => NonEmptyText.ofLiteral "shell"
  | .trampoline     => NonEmptyText.ofLiteral "trampoline"
  | .exe            => NonEmptyText.ofLiteral "exe"
  | .metaLib        => NonEmptyText.ofLiteral "metaLib"
  | .test           => NonEmptyText.ofLiteral "test"

/-- True iff `r` is an imperative shell/trampoline/test role permitted to declare shell-edge
    boundary types and adapters. -/
def isShellSide : ModuleRole → Bool
  | .domainPure     => false
  | .inspectionPure => false
  | .shell          => true
  | .trampoline     => true
  | .exe            => false
  | .metaLib        => false
  | .test           => true

theorem mem_all (r : ModuleRole) : r ∈ all := by
  cases r <;> simp [all]

theorem all_nodup : all.Nodup := by decide

theorem code_injective (a b : ModuleRole) (h : a.code = b.code) : a = b := by
  cases a <;> cases b <;> first | rfl | (exfalso; revert h; decide)

end ModuleRole

/-- Closed structural form of every non-auxiliary user `ConstantInfo` in `Lean.Environment`. -/
inductive DeclForm where
  | pureDomainType
  | shellBoundaryType
  | pureFunction
  | effectAdapter
  | exeMainEntry
  | kernelTheorem
  | privateProofHelper
  | typeclassInstance
  | metaDecl
  | opaqueOrAxiom
  deriving Repr, BEq, DecidableEq

namespace DeclForm

/-- Exhaustive list of all `DeclForm` constructors. -/
def all : List DeclForm := [
  .pureDomainType,
  .shellBoundaryType,
  .pureFunction,
  .effectAdapter,
  .exeMainEntry,
  .kernelTheorem,
  .privateProofHelper,
  .typeclassInstance,
  .metaDecl,
  .opaqueOrAxiom
]

/-- Stable non-empty machine-readable identifier for each `DeclForm`. -/
def code : DeclForm → NonEmptyText
  | .pureDomainType     => NonEmptyText.ofLiteral "pureDomainType"
  | .shellBoundaryType  => NonEmptyText.ofLiteral "shellBoundaryType"
  | .pureFunction       => NonEmptyText.ofLiteral "pureFunction"
  | .effectAdapter      => NonEmptyText.ofLiteral "effectAdapter"
  | .exeMainEntry       => NonEmptyText.ofLiteral "exeMainEntry"
  | .kernelTheorem      => NonEmptyText.ofLiteral "kernelTheorem"
  | .privateProofHelper => NonEmptyText.ofLiteral "privateProofHelper"
  | .typeclassInstance  => NonEmptyText.ofLiteral "typeclassInstance"
  | .metaDecl           => NonEmptyText.ofLiteral "metaDecl"
  | .opaqueOrAxiom      => NonEmptyText.ofLiteral "opaqueOrAxiom"

theorem mem_all (f : DeclForm) : f ∈ all := by
  cases f <;> simp [all]

theorem all_nodup : all.Nodup := by decide

theorem code_injective (a b : DeclForm) (h : a.code = b.code) : a = b := by
  cases a <;> cases b <;> first | rfl | (exfalso; revert h; decide)

end DeclForm

/-- Closed structured finding emitted when a declaration's `DeclForm` is disallowed in its
    module's `ModuleRole` (zero raw primitives). -/
structure RoleAllowlistFinding where
  role       : ModuleRole
  form       : DeclForm
  declName   : NonEmptyText
  moduleName : NonEmptyText
  detail     : NonEmptyText
  deriving Repr, BEq, DecidableEq

/-- Lift a `RoleAllowlistFinding` into a `TypeDoctrine.ViolationKind` using a caller-supplied
    `TypeDoctrine.ViolationTag`. -/
def RoleAllowlistFinding.toViolationWithTag (tag : TypeDoctrine.ViolationTag)
    (f : RoleAllowlistFinding) : TypeDoctrine.ViolationKind :=
  { tag := tag, target := f.declName, detail := f.detail }

@[simp] theorem RoleAllowlistFinding.toViolationWithTag_tag (tag : TypeDoctrine.ViolationTag)
    (f : RoleAllowlistFinding) :
    (f.toViolationWithTag tag).tag = tag := rfl

@[simp] theorem RoleAllowlistFinding.toViolationWithTag_target (tag : TypeDoctrine.ViolationTag)
    (f : RoleAllowlistFinding) :
    (f.toViolationWithTag tag).target = f.declName := rfl

/-! ### Section 2: Single Authoritative Prescriptive Allowlist Predicate -/

/-- Prescriptive allowlist deciding whether a declaration of form `form` is permitted in a
    module of role `role`. Exhaustively matches BOTH `ModuleRole` and `DeclForm` with zero
    wildcards so adding any role or form forces an explicit compile-time allowlist decision.
    Enforces: INV-LOGIC-02 -/
def allowedFormForRole : ModuleRole → DeclForm → Bool
  | .domainPure, .pureDomainType       => true
  | .domainPure, .shellBoundaryType    => false
  | .domainPure, .pureFunction         => true
  | .domainPure, .effectAdapter        => false
  | .domainPure, .exeMainEntry         => false
  | .domainPure, .kernelTheorem        => true
  | .domainPure, .privateProofHelper   => true
  | .domainPure, .typeclassInstance    => true
  | .domainPure, .metaDecl             => false
  | .domainPure, .opaqueOrAxiom        => false
  | .inspectionPure, .pureDomainType     => true
  | .inspectionPure, .shellBoundaryType  => false
  | .inspectionPure, .pureFunction       => true
  | .inspectionPure, .effectAdapter      => false
  | .inspectionPure, .exeMainEntry       => false
  | .inspectionPure, .kernelTheorem      => true
  | .inspectionPure, .privateProofHelper => true
  | .inspectionPure, .typeclassInstance  => true
  | .inspectionPure, .metaDecl           => false
  | .inspectionPure, .opaqueOrAxiom      => false
  | .shell, .pureDomainType       => false
  | .shell, .shellBoundaryType    => true
  | .shell, .pureFunction         => false
  | .shell, .effectAdapter        => true
  | .shell, .exeMainEntry         => false
  | .shell, .kernelTheorem        => false
  | .shell, .privateProofHelper   => true
  | .shell, .typeclassInstance    => true
  | .shell, .metaDecl             => false
  | .shell, .opaqueOrAxiom        => false
  | .trampoline, .pureDomainType     => false
  | .trampoline, .shellBoundaryType  => true
  | .trampoline, .pureFunction       => false
  | .trampoline, .effectAdapter      => true
  | .trampoline, .exeMainEntry       => false
  | .trampoline, .kernelTheorem      => false
  | .trampoline, .privateProofHelper => true
  | .trampoline, .typeclassInstance  => true
  | .trampoline, .metaDecl           => false
  | .trampoline, .opaqueOrAxiom      => false
  | .exe, .pureDomainType       => false
  | .exe, .shellBoundaryType    => false
  | .exe, .pureFunction         => false
  | .exe, .effectAdapter        => false
  | .exe, .exeMainEntry         => true
  | .exe, .kernelTheorem        => false
  | .exe, .privateProofHelper   => false
  | .exe, .typeclassInstance    => true
  | .exe, .metaDecl             => false
  | .exe, .opaqueOrAxiom        => false
  | .metaLib, .pureDomainType     => true
  | .metaLib, .shellBoundaryType  => false
  | .metaLib, .pureFunction       => true
  | .metaLib, .effectAdapter      => false
  | .metaLib, .exeMainEntry       => false
  | .metaLib, .kernelTheorem      => true
  | .metaLib, .privateProofHelper => true
  | .metaLib, .typeclassInstance  => true
  | .metaLib, .metaDecl           => true
  | .metaLib, .opaqueOrAxiom      => false
  | .test, .pureDomainType       => false
  | .test, .shellBoundaryType    => true
  | .test, .pureFunction         => false
  | .test, .effectAdapter        => true
  | .test, .exeMainEntry         => true
  | .test, .kernelTheorem        => false
  | .test, .privateProofHelper   => true
  | .test, .typeclassInstance    => true
  | .test, .metaDecl             => false
  | .test, .opaqueOrAxiom        => false

@[simp] theorem allowedFormForRole_opaqueOrAxiom_false :
    ∀ r : ModuleRole, allowedFormForRole r .opaqueOrAxiom = false := by
  have hall : ∀ r ∈ ModuleRole.all, allowedFormForRole r .opaqueOrAxiom = false := by decide
  intro r
  exact hall r (ModuleRole.mem_all r)

@[simp] theorem allowedFormForRole_shell_pureDomainType_false :
    allowedFormForRole .shell .pureDomainType = false := rfl

@[simp] theorem allowedFormForRole_shell_kernelTheorem_false :
    allowedFormForRole .shell .kernelTheorem = false := rfl

@[simp] theorem allowedFormForRole_exe_pureFunction_false :
    allowedFormForRole .exe .pureFunction = false := rfl

@[simp] theorem allowedFormForRole_domainPure_effectAdapter_false :
    allowedFormForRole .domainPure .effectAdapter = false := rfl

/-! ### Section 3: Module Role Derivation from `BuildGraphSnapshot` and `BuildGraphReport` -/

/-- Derive the structural `ModuleRole` of every module tracked by `snap` and `bg`
    (zero hardcoded repository names or file paths). -/
def moduleRoleMap (snap : BuildGraphSnapshot) (bg : BuildGraphReport) :
    Std.HashMap String ModuleRole :=
  let m0 : Std.HashMap String ModuleRole := {}
  let m1 := bg.domainPureModules.foldl (fun acc m => acc.insert m.raw .domainPure) m0
  let m2 := bg.inspectionPureModules.foldl (fun acc m =>
    if acc.contains m.raw then acc else acc.insert m.raw .inspectionPure) m1
  let m3 := bg.metaModules.foldl (fun acc m =>
    if acc.contains m.raw then acc else acc.insert m.raw .metaLib) m2
  let m4 := bg.testModules.foldl (fun acc m =>
    if acc.contains m.raw then acc else acc.insert m.raw .test) m3
  let m5 := bg.prodExes.foldl (init := m4) fun acc exe =>
    exe.modules.foldl (fun a m => if a.contains m.raw then a else a.insert m.raw .exe) acc
  let m6 :=
    match snap.exophial.trampolineModule with
    | .some tm =>
      if m5.contains tm.raw then m5 else m5.insert tm.raw .trampoline
    | .none => m5
  let m7 := bg.shellLibs.foldl (init := m6) fun acc lib =>
    lib.modules.foldl (fun a m => if a.contains m.raw then a else a.insert m.raw .shell) acc
  bg.shellAndExeModules.foldl (init := m7) fun acc m =>
    if acc.contains m.raw then acc else acc.insert m.raw .shell

/-! ### Section 4: `loadExts := false`-Safe `.olean` Helpers & Type-Alias Classification -/

private def isTypeSort : Expr → Bool
  | .sort _        => true
  | .mdata _ inner => isTypeSort inner
  | _              => false

private def isTypeclassInstance (instSet : Std.HashSet Name) (nm : Name) (ty : Expr) : Bool :=
  hasNamePrefixIn instSet nm || hasTypeclassReturnHead (returnTypeOf ty)

/-- Collect every type name `T` that has a `Lean.FromJson T` or `Lean.ToJson T` instance
    declared in `modSet` (identifying JSON wire-boundary DTOs structurally without hardcoding). -/
private def collectJsonCodecTypes (env : Environment) (constMap : Std.HashMap Name ConstantInfo)
    (modSet : Std.HashSet String) (instSet : Std.HashSet Name) : Std.HashSet Name :=
  (env.header.moduleNames.zip env.header.moduleData).foldl (init := {}) fun acc (mn, md) =>
    if modSet.contains mn.toString then
      (md.constNames.zip md.constants).foldl (init := acc) fun s (nm, ci) =>
        if instSet.contains nm then
          let ret := peelMData (returnTypeOf ci.type)
          match ret.getAppFn, ret.getAppArgs.toList with
          | .const cls _, [arg] =>
            if cls == ``Lean.FromJson || cls == ``Lean.ToJson then
              match (unfoldTypeHead constMap arg).getAppFn with
              | .const tyNm _ => s.insert tyNm
              | _             => s
            else s
          | _, _ => s
        else s
    else acc

private def isDirectIOMonadConst (nm : Name) : Bool :=
  nm == ``IO || nm == ``BaseIO || nm == ``EIO || nm == ``EST

/-- Extract the underlying monad argument `M` from standard monad transformers (`ExceptT`,
    `ReaderT`, `StateT`, `StateRefT'`, `OptionT`). -/
private def transformerInnerMonad? (nm : Name) (args : List Expr) : Option Expr :=
  if nm == ``ExceptT || nm == ``ReaderT || nm == ``StateT then
    match args with
    | _ :: mExpr :: _ => some mExpr
    | _               => none
  else if nm == ``StateRefT' then
    match args with
    | _ :: _ :: mExpr :: _ => some mExpr
    | _                    => none
  else if nm == ``OptionT then
    match args with
    | mExpr :: _ => some mExpr
    | _          => none
  else none

/-- True iff `ty` (after peeling outer `forallE` binders, unfolding `.defnInfo` type aliases,
    and unwrapping standard monad transformers) lands in `IO`, `BaseIO`, `EIO`, or `EST`. -/
private def isEffectMonadReturnType (constMap : Std.HashMap Name ConstantInfo) (ty : Expr) : Bool :=
  unfoldTypeAliasHead constMap (fun x => peelMData (returnTypeOf x))
    (fun ret =>
      match ret.getAppFn with
      | .const nm _ =>
        if isDirectIOMonadConst nm then .stop true
        else
          match transformerInnerMonad? nm ret.getAppArgs.toList with
          | some mExpr => .descend mExpr
          | none       => .unfold
      | _ => .stop false)
    (fun _ => false) ty
    (onDescendStuck := fun mExpr =>
      match (unfoldTypeHead constMap mExpr).getAppFn with
      | .const mn _ => isDirectIOMonadConst mn
      | _           => false)

private def isMainResultArg (constMap : Std.HashMap Name ConstantInfo) (arg : Expr) : Bool :=
  let u := peelMData (unfoldTypeHead constMap arg)
  match u.getAppFn with
  | .const nm _ => nm == ``UInt32 || nm == ``Unit || nm == ``PUnit
  | _           => false

/-- True iff `ty` (after stripping outer `forallE` binders and unfolding custom aliases) returns
    `IO UInt32` or `IO Unit` (equivalently `EIO IO.Error UInt32` / `EIO IO.Error Unit`). -/
private def isMainReturnType (constMap : Std.HashMap Name ConstantInfo) (ty : Expr) : Bool :=
  unfoldTypeAliasHead constMap (fun x => peelMData (returnTypeOf x))
    (fun ret =>
      match ret.getAppFn, ret.getAppArgs.toList with
      | .const nm _, [arg] =>
        if nm == ``IO then .stop (isMainResultArg constMap arg)
        else .unfold
      | .const nm _, [errTy, arg] =>
        if nm == ``EIO then
          let errHead := (peelMData (unfoldTypeHead constMap errTy)).getAppFn
          .stop (errHead.isConstOf ``IO.Error && isMainResultArg constMap arg)
        else .stop false
      | .const _ _, _ => .unfold
      | _, _ => .stop false)
    (fun _ => false) ty

/-- Return-type heads identifying metaprogramming declarations (macros, elaborators, tactics,
    parsers, syntax producers, attributes, environment extensions). Pure inspectors over
    `Lean.Environment` / `Lean.Expr` / `Lean.Syntax` / `Lean.Meta.SimpEntry` inputs returning
    plain data do NOT match. -/
private def metaDeclReturnHeads : List Name := [
  ``Lean.Macro, ``Lean.MacroM,
  ``Lean.Meta.MetaM, ``Lean.Meta.Simp.Simproc, ``Lean.Meta.Simp.DSimproc,
  ``Lean.Core.CoreM,
  ``Lean.ParserDescr, ``Lean.TrailingParserDescr,
  ``Lean.Parser.Parser, ``Lean.Parser.TrailingParser, ``Lean.Parser.ParserFn,
  ``Lean.AttributeImpl,
  ``Lean.SimpleScopedEnvExtension, ``Lean.ScopedEnvExtension,
  ``Lean.PersistentEnvExtension, ``Lean.EnvExtension,
  ``Lean.Syntax, ``Lean.TSyntax
]

private def isMetaDeclHead (nm : Name) : Bool :=
  metaDeclReturnHeads.contains nm || nm.toString.startsWith "Lean.Elab."

private def isMetaDeclType (constMap : Std.HashMap Name ConstantInfo) (ty : Expr) : Bool :=
  unfoldTypeAliasHead constMap (fun x => peelMData (returnTypeOf x))
    (fun ret =>
      match ret.getAppFn with
      | .const nm _ =>
        if isMetaDeclHead nm then .stop true
        else
          match transformerInnerMonad? nm ret.getAppArgs.toList with
          | some mExpr => .descend mExpr
          | none       => .unfold
      | _ => .stop false)
    (fun _ => false) ty
    (onDescendStuck := fun mExpr =>
      match (unfoldTypeHead constMap mExpr).getAppFn with
      | .const mn _ => isMetaDeclHead mn
      | _           => false)

/-- Structural class of shell-edge OS / I/O / JSON / Lake / concurrency constants.
    Pure compiler-inspection types (`Lean.Environment`, `Lean.Expr`, `Lean.Syntax`, `Std.HashMap`)
    are intentionally excluded so pure inspection libraries (`inspectionPure`) classify cleanly
    as `pureFunction` / `pureDomainType`. -/
def isDirectShellEdgeConst (nm : Name) : Bool :=
  let s := nm.toString
  s == "IO" || s.startsWith "IO." ||
  s == "EIO" || s.startsWith "EIO." ||
  s == "BaseIO" || s.startsWith "BaseIO." ||
  s == "EST" || s.startsWith "EST." ||
  s == "Task" || s.startsWith "Task." ||
  s == "System.FilePath" || s.startsWith "System.FilePath." ||
  s == "System.SearchPath" || s.startsWith "System.SearchPath." ||
  s == "Lean.SearchPath" ||
  s == "Lean.Json" || s.startsWith "Lean.Json." ||
  s == "Lean.JsonNumber" || s.startsWith "Lean.JsonNumber." ||
  s == "Lean.ToJson" || s.startsWith "Lean.ToJson." ||
  s == "Lean.FromJson" || s.startsWith "Lean.FromJson." ||
  s == "Lake" || s.startsWith "Lake." ||
  s == "Std.Mutex" || s == "Std.BaseMutex" || s == "Std.Condvar"

/-- Constants appearing in all constructor types of `iv`. -/
private def inductiveFieldConsts (constMap : Std.HashMap Name ConstantInfo) (iv : InductiveVal) :
    List Name :=
  iv.ctors.flatMap fun ctorNm =>
    match (constMap[ctorNm]? : Option ConstantInfo) with
    | some (.ctorInfo cv) => cv.type.getUsedConstants.toList
    | _                   => []

/-- Visit-once transitive reachability over local inductive definitions and type-level `def`
    aliases to determine whether any seed constant carries a shell-edge boundary type (directly
    or transitively — e.g. `BuildGraphCheckOutcome → DiscoveredBuildGraph → System.FilePath`,
    `E2EPlan → E2ECase → HarnessOps → IO`, `ShellM → IO`, or shell exit-code/JSON DTO types). -/
private def seedsReachShellEdge
    (env : Environment)
    (constMap : Std.HashMap Name ConstantInfo)
    (targetModSet : Std.HashSet String)
    (jsonCodecTypes : Std.HashSet Name)
    (role : ModuleRole)
    (allowExitCodeUInt32 : Bool)
    (seeds : List Name) : Bool :=
  walkConstGraph constMap {} (seeds.map (·, ())) false fun _ cur info? _ =>
    if isDirectShellEdgeConst cur then .stop true
    else if allowExitCodeUInt32 && role.isShellSide && cur == ``UInt32 then .stop true
    else if role.isShellSide && jsonCodecTypes.contains cur then .stop true
    else
      match info? with
      | none => .cont false []
      | some ci =>
        if !isInModuleSet env targetModSet cur then .cont false []
        else
          match ci with
          | .inductInfo iv =>
            if role.isShellSide && isPrivateName cur then .stop true
            else
              let next := inductiveFieldConsts constMap iv
              if role.isShellSide && next.any (· == ``UInt32) then .stop true
              else .cont false next
          | .defnInfo dv =>
            if isTypeSort (returnTypeOf dv.type) then .cont false dv.value.getUsedConstants.toList
            else .cont false []
          | _ => .cont false []

/-! ### Section 6: Declaration Classification & Allowlist Checker -/

/-- Classify a single non-auxiliary user `ConstantInfo` into its closed `DeclForm`. -/
def classifyDecl
    (env : Environment)
    (constMap : Std.HashMap Name ConstantInfo)
    (targetModSet : Std.HashSet String)
    (instSet : Std.HashSet Name)
    (jsonCodecTypes : Std.HashSet Name)
    (authToolSet : Std.HashSet String)
    (modStr : String)
    (role : ModuleRole)
    (nm : Name)
    (ci : ConstantInfo) : DeclForm :=
  match ci with
  | .axiomInfo _ => .opaqueOrAxiom
  | .opaqueInfo _ =>
    if role == .shell && authToolSet.contains modStr && Lean.isExtern env nm then
      .effectAdapter
    else
      .opaqueOrAxiom
  | .thmInfo _ =>
    if isPrivateName nm then .privateProofHelper else .kernelTheorem
  | .inductInfo iv =>
    if role.isShellSide && isPrivateName nm then .shellBoundaryType
    else if role.isShellSide && jsonCodecTypes.contains nm then .shellBoundaryType
    else
      let fieldSeeds := inductiveFieldConsts constMap iv
      if seedsReachShellEdge env constMap targetModSet jsonCodecTypes role true fieldSeeds then
        .shellBoundaryType
      else
        .pureDomainType
  | .defnInfo dv =>
    if isTypeclassInstance instSet nm dv.type then .typeclassInstance
    else if !isPrivateName nm && lastNameComponent (userName nm) == "main" &&
            isMainReturnType constMap dv.type then
      .exeMainEntry
    else if isMetaDeclType constMap dv.type then
      .metaDecl
    else if isEffectMonadReturnType constMap dv.type then
      .effectAdapter
    else if isTypeSort (returnTypeOf dv.type) &&
            seedsReachShellEdge env constMap targetModSet jsonCodecTypes role false
              dv.value.getUsedConstants.toList then
      .effectAdapter
    else if seedsReachShellEdge env constMap targetModSet jsonCodecTypes role false
              dv.type.getUsedConstants.toList then
      .effectAdapter
    else
      .pureFunction
  | .ctorInfo _ | .recInfo _ | .quotInfo _ => .pureDomainType

private def findingLe (a b : RoleAllowlistFinding) : Bool :=
  a.moduleName.raw < b.moduleName.raw ||
  (a.moduleName.raw == b.moduleName.raw &&
    (a.declName.raw < b.declName.raw ||
      (a.declName.raw == b.declName.raw &&
        (a.role.code.raw < b.role.code.raw ||
          (a.role.code.raw == b.role.code.raw && a.form.code.raw ≤ b.form.code.raw)))))

/-- Enforce the prescriptive `ModuleRole` × `DeclForm` allowlist across every module classified by
    `snap` and `bg` in `env`. Returns deterministically sorted `RoleAllowlistFinding`s. -/
def checkModuleRoleAllowlist
    (env : Environment)
    (snap : BuildGraphSnapshot)
    (bg : BuildGraphReport) : List RoleAllowlistFinding :=
  let roleMap := moduleRoleMap snap bg
  if roleMap.isEmpty then []
  else
    let targetModSet : Std.HashSet String :=
      roleMap.fold (init := {}) fun s m _ => s.insert m
    let constMap := envConstMap env
    let instSet := collectInstanceSet env targetModSet
    let jsonCodecTypes := collectJsonCodecTypes env constMap targetModSet instSet
    let authToolSet : Std.HashSet String :=
      bg.authorizedToolModules.foldl (fun s m => s.insert m.raw) {}
    let findings :=
      (env.header.moduleNames.zip env.header.moduleData).foldl (init := ([] : List RoleAllowlistFinding))
        fun acc (mn, md) =>
          let modStr := mn.toString
          match roleMap[modStr]? with
          | none => acc
          | some role =>
            (md.constNames.zip md.constants).foldl (init := acc) fun a (nm, ci) =>
              if isStructuralAuxDecl env nm then a
              else
                let form := classifyDecl env constMap targetModSet instSet jsonCodecTypes authToolSet modStr role nm ci
                if allowedFormForRole role form then a
                else
                  let uStr := (userName nm).toString
                  let finding : RoleAllowlistFinding := {
                    role       := role
                    form       := form
                    declName   := NonEmptyText.ofOr "<decl>:" uStr
                    moduleName := NonEmptyText.ofOr "<module>:" modStr
                    detail     := NonEmptyText.ofOr "disallowed form: "
                      s!"declaration '{uStr}' has form '{form.code.raw}' which is disallowed in module '{modStr}' of role '{role.code.raw}'"
                  }
                  finding :: a
    findings.mergeSort findingLe

/-- Canonicalize a declaration target string by stripping Lean's `_private.<Mod>.<N>.`
    mangling prefix when present so private declarations flagged under their kernel name
    match findings keyed by their user-facing name. -/
def canonicalDeclKey (raw : String) : String :=
  if raw.startsWith "_private." then
    let segs := raw.splitOn "."
    match segs.dropWhile fun s => s == "_private" || !(s.toList.all Char.isDigit && !s.isEmpty) with
    | _ :: rest =>
      if rest.isEmpty then raw else ".".intercalate rest
    | [] => raw
  else
    raw

/-- Retain every `ModuleRoleAllowlist` finding whose declaration (or module, for `metaDecl`
    emitted alongside an `evalInPureSource` command refusal such as `macro`) is not already
    refused by a more specific semantic `TypeDoctrine` violation, avoiding duplicate tag noise
    on a single defective declaration while preserving refusal completeness by kernel proof. -/
def filterSubsumedRoleFindings (specific : List TypeDoctrine.ViolationKind)
    (findings : List RoleAllowlistFinding) : List RoleAllowlistFinding :=
  let refusedDecls : Std.HashSet String :=
    specific.foldl (fun s v => s.insert (canonicalDeclKey v.target.raw)) {}
  let evalRefusedMods : Std.HashSet String :=
    specific.foldl (init := {}) fun s v =>
      if v.tag = .evalInPureSource then s.insert v.target.raw else s
  findings.filter fun f =>
    !refusedDecls.contains (canonicalDeclKey f.declName.raw) &&
    !(f.form == .metaDecl && evalRefusedMods.contains f.moduleName.raw)

private theorem mem_foldl_insert_filter {α : Type}
    (xs : List α) (pred : α → Prop) [DecidablePred pred] (keyOf : α → String)
    (init : Std.HashSet String) (k : String) :
    k ∈ xs.foldl (fun s v => if pred v then s.insert (keyOf v) else s) init ↔
      k ∈ init ∨ ∃ v ∈ xs, pred v ∧ keyOf v = k := by
  induction xs generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, ih, List.mem_cons]
    by_cases hp : pred x
    · simp only [hp, ↓reduceIte, Std.HashSet.mem_insert, beq_iff_eq]
      constructor
      · rintro ((rfl | hinit) | ⟨v, hv, hvp, hk⟩)
        · exact Or.inr ⟨x, Or.inl rfl, hp, rfl⟩
        · exact Or.inl hinit
        · exact Or.inr ⟨v, Or.inr hv, hvp, hk⟩
      · rintro (hinit | ⟨v, rfl | hv, hvp, hk⟩)
        · exact Or.inl (Or.inr hinit)
        · exact Or.inl (Or.inl hk)
        · exact Or.inr ⟨v, hv, hvp, hk⟩
    · simp only [hp, ↓reduceIte]
      constructor
      · rintro (hinit | ⟨v, hv, hvp, hk⟩)
        · exact Or.inl hinit
        · exact Or.inr ⟨v, Or.inr hv, hvp, hk⟩
      · rintro (hinit | ⟨v, rfl | hv, hvp, hk⟩)
        · exact Or.inl hinit
        · exact absurd hvp hp
        · exact Or.inr ⟨v, hv, hvp, hk⟩

/-- Every finding produced by `ModuleRoleAllowlist` remains refused in the merged violation list
    (either via a more specific violation on its declaration/module, or via its own
    `toViolationWithTag` entry). -/
theorem filterSubsumedRoleFindings_every_finding_refused
    (tag : TypeDoctrine.ViolationTag)
    (specific : List TypeDoctrine.ViolationKind)
    (findings : List RoleAllowlistFinding)
    (f : RoleAllowlistFinding) (hf : f ∈ findings) :
    ∃ w ∈ specific ++ (filterSubsumedRoleFindings specific findings).map (·.toViolationWithTag tag),
      canonicalDeclKey w.target.raw = canonicalDeclKey f.declName.raw ∨
      w.target.raw = f.moduleName.raw := by
  unfold filterSubsumedRoleFindings
  let refusedDecls := specific.foldl (fun s u => s.insert (canonicalDeclKey u.target.raw)) ({} : Std.HashSet String)
  let evalMods := specific.foldl (init := ({} : Std.HashSet String)) fun s u =>
    if u.tag = .evalInPureSource then s.insert u.target.raw else s
  by_cases hdecl : canonicalDeclKey f.declName.raw ∈ refusedDecls
  · have hdecl' : canonicalDeclKey f.declName.raw ∈
        specific.foldl (fun (s : Std.HashSet String) u => if True then s.insert (canonicalDeclKey u.target.raw) else s) {} := by
      simpa [refusedDecls] using hdecl
    have hspec := (mem_foldl_insert_filter specific (fun _ => True)
      (fun u => canonicalDeclKey u.target.raw) {} (canonicalDeclKey f.declName.raw)).mp hdecl'
    rcases hspec with hEmpty | ⟨w, hw, _, hEq⟩
    · simp at hEmpty
    · exact ⟨w, List.mem_append_left _ hw, Or.inl hEq⟩
  · by_cases hmeta : f.form == .metaDecl ∧ f.moduleName.raw ∈ evalMods
    · have hspec := (mem_foldl_insert_filter specific (fun u => u.tag = .evalInPureSource)
        (fun u => u.target.raw) {} f.moduleName.raw).mp hmeta.2
      rcases hspec with hEmpty | ⟨w, hw, _, hEq⟩
      · simp at hEmpty
      · exact ⟨w, List.mem_append_left _ hw, Or.inr hEq⟩
    · refine ⟨f.toViolationWithTag tag, List.mem_append_right _ ?_, Or.inl rfl⟩
      rw [List.mem_map]
      refine ⟨f, ?_, rfl⟩
      rw [List.mem_filter]
      refine ⟨hf, ?_⟩
      have hDeclFalse : refusedDecls.contains (canonicalDeclKey f.declName.raw) = false := by
        cases hc : refusedDecls.contains (canonicalDeclKey f.declName.raw)
        · rfl
        · exact absurd (Std.HashSet.contains_iff_mem.mp hc) hdecl
      have hMetaFalse : (f.form == .metaDecl && evalMods.contains f.moduleName.raw) = false := by
        cases hm : (f.form == .metaDecl)
        · rfl
        · cases he : evalMods.contains f.moduleName.raw
          · rfl
          · exact absurd ⟨hm, Std.HashSet.contains_iff_mem.mp he⟩ hmeta
      simp [refusedDecls, evalMods, hDeclFalse, hMetaFalse]

/-- Merging `specific` with `filterSubsumedRoleFindings specific findings` never turns a
    non-empty refusal into an empty (clean) list. -/
theorem filterSubsumedRoleFindings_preserves_refusal
    (tag : TypeDoctrine.ViolationTag)
    (specific : List TypeDoctrine.ViolationKind)
    (findings : List RoleAllowlistFinding)
    (hNonEmpty : specific ≠ [] ∨ findings ≠ []) :
    specific ++ (filterSubsumedRoleFindings specific findings).map (·.toViolationWithTag tag) ≠ [] := by
  rcases hNonEmpty with hs | hr
  · intro hNil
    exact hs (List.append_eq_nil_iff.mp hNil).1
  · cases hfl : findings with
    | nil => exact absurd hfl hr
    | cons f fs =>
      intro hNil
      have ⟨w, hw, _⟩ :=
        filterSubsumedRoleFindings_every_finding_refused tag specific (f :: fs) f (by simp)
      rw [hNil] at hw
      cases hw

end AspergillusV2.ModuleRoleAllowlist
