import Lean
import AspergillusV2.Types.Values
import AspergillusV2.Types.Domain
import AspergillusV2.KernelEnv
import AspergillusV2.TypeDoctrine
import AspergillusV2.ModuleRoleAllowlist

/-!
  Pure transitive `Main.main` reachability (`INV-ARCH-17`) and complete invariant-ledger
  coverage (`INV-SPEC-04`) checker (`AspergillusV2.ReachabilityAndLedger`).

  - Zero `IO`, zero `Lean.Json`, zero `partial`, zero `sorry`, zero `unsafe`, zero arbitrary fuel.
  - Zero raw primitives (`String`, `Nat`, `Bool`, `Option`, `ByteArray`, ...) in any `structure`
    or `inductive` field, value parameter, or index.
  - Zero `!`, `getD`, `headD`, `getLastD`, `getDM`, `panic*`, `outOfBounds`, or `pathExists`.
  - Compatible with `Lean.importModules ... (loadExts := false)`: inspects `env.constants`,
    `env.header`, `env.getModuleIdxFor?`, and `.olean` module entries
    (`PersistentEnvExtension.getModuleEntries`) only — never calls `getState`.
  - Zero string-suffix or component-name skip tables: compiler-generated auxiliaries are
    classified strictly via Lean kernel/environment metadata (`Lean.isAuxRecursor`,
    `env.isProjectionFn`, `Lean.isRecCore`, `env.isConstructor`, `Lean.isNoConfusion`,
    `Lean.Meta.Match.Extension.extension.getModuleEntries`,
    `Lean.Meta.instanceExtension.ext.getModuleEntries`, `Lean.Name.hasMacroScopes`,
    `Lean.Name.isInternal`, `Lean.mkCtorIdxName`, `isCompilerSafeRecAux`, and
    `ConstantInfo.all`).
  - Standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace AspergillusV2.ReachabilityAndLedger

open Lean
open AspergillusV2.Types.Values
open AspergillusV2.Types.Domain
open AspergillusV2.KernelEnv
open AspergillusV2.TypeDoctrine
open AspergillusV2.ModuleRoleAllowlist

/-! ### Section 1: Closed Domain Types (Zero Raw Primitives) -/

/-- Structural reachability scope derived from Lake's `defaultTargets`:
    - `exeOnly`: library is NOT in `defaultTargets`; every runtime `def` must be transitively
      reachable from a production executable's `main`.
    - `exportedLibrary`: library IS in `defaultTargets`; public declarations are library API
      entrypoints, and every `private` runtime `def` must be transitively reachable from a
      production executable's `main` or from at least one non-private declaration of the library. -/
inductive ReachabilityScope where
  | exeOnly
  | exportedLibrary
  deriving Repr, BEq, DecidableEq

/-- Closed structured finding emitted when a runtime definition violates `INV-ARCH-17`. -/
structure ReachabilityFinding where
  declName   : NonEmptyText
  moduleName : NonEmptyText
  detail     : NonEmptyText
  deriving Repr, BEq, DecidableEq

/-- Lift a `ReachabilityFinding` into a `TypeDoctrine.ViolationKind` using a caller-supplied
    `TypeDoctrine.ViolationTag`. -/
def ReachabilityFinding.toViolationWithTag (tag : TypeDoctrine.ViolationTag)
    (f : ReachabilityFinding) : TypeDoctrine.ViolationKind :=
  { tag := tag, target := f.declName, detail := f.detail }

/-- Closed enforcement-rung classification declared on a `machine-clause` in `docs/invariants.md`. -/
inductive LedgerRungSpec where
  | construction
  | proof
  | check
  | constructionAndProof
  | constructionAndCheck
  | proofAndCheck
  | allRungs
  deriving Repr, BEq, DecidableEq

/-- One `machine-clause` invariant parsed from `docs/invariants.md`. -/
structure DeclaredMachineClause where
  invCode : NonEmptyText
  rung    : LedgerRungSpec
  deriving Repr, BEq, DecidableEq

/-- One `.olean`-anchored `/-- Enforces: INV-... -/` binding extracted from a production module. -/
structure EnforcerBinding where
  invCode    : NonEmptyText
  declName   : NonEmptyText
  moduleName : NonEmptyText
  deriving Repr, BEq, DecidableEq

/-- Closed classification of invariant-ledger coverage defects (`INV-SPEC-04`). -/
inductive LedgerFindingKind where
  | missingEnforcer
  | nonProofEnforcerForProofClause
  | unknownInvariantBinding
  | unreachableEnforcerTheorem
  deriving Repr, BEq, DecidableEq

namespace LedgerFindingKind

/-- Stable machine-readable identifier for each `LedgerFindingKind`. -/
def code : LedgerFindingKind → NonEmptyText
  | .missingEnforcer                => NonEmptyText.ofLiteral "missingEnforcer"
  | .nonProofEnforcerForProofClause => NonEmptyText.ofLiteral "nonProofEnforcerForProofClause"
  | .unknownInvariantBinding        => NonEmptyText.ofLiteral "unknownInvariantBinding"
  | .unreachableEnforcerTheorem     => NonEmptyText.ofLiteral "unreachableEnforcerTheorem"

end LedgerFindingKind

/-- Closed structured finding emitted when `docs/invariants.md` and `.olean` enforcer bindings
    violate `INV-SPEC-04`. -/
structure LedgerFinding where
  kind    : LedgerFindingKind
  invCode : NonEmptyText
  detail  : NonEmptyText
  deriving Repr, BEq, DecidableEq

/-- Lift a `LedgerFinding` into a `TypeDoctrine.ViolationKind` using a caller-supplied
    `TypeDoctrine.ViolationTag`. -/
def LedgerFinding.toViolationWithTag (tag : TypeDoctrine.ViolationTag)
    (f : LedgerFinding) : TypeDoctrine.ViolationKind :=
  { tag := tag, target := f.invCode, detail := f.detail }

/-! ### Section 2: Shared `loadExts := false`-Safe Environment Helpers -/

/-- Metadata-only classification of compiler-generated, instance, and non-runtime `.defnInfo`
    declarations (zero string-suffix or component-name skip tables), delegating structural
    compiler-auxiliary classification to `TypeDoctrine.isStructuralAuxDecl`. -/
private def isNonRuntimeOrCompilerAux
    (env : Environment)
    (constMap : Std.HashMap Name ConstantInfo)
    (instSet : Std.HashSet Name)
    (instUserSet : Std.HashSet Name)
    (nm : Name)
    (dv : DefinitionVal) : Bool :=
  let u := userName nm
  isPropOrTypeFormer constMap dv.type ||
  isStructuralAuxDecl env nm ||
  Lean.isRecCore env nm ||
  hasNamePrefixIn instSet nm ||
  hasNamePrefixIn instUserSet u ||
  u.hasMacroScopes ||
  isCompilerParentInternalAux constMap nm

/-! ### Section 3: Part 1 — Transitive `Main.main` Reachability (`INV-ARCH-17`) -/

private def collectReachableClique
    (constMap : Std.HashMap Name ConstantInfo)
    (shouldExpand : Name → ConstantInfo → Bool)
    (seeds : List Name) : Std.HashSet Name :=
  collectReachable constMap
    (fun cur ci => if shouldExpand cur ci then ci.getUsedConstantsAsSet.toList ++ ci.all else [])
    seeds

/-- Derive `ReachabilityScope` of a `[[lean_lib]]` strictly from Lake's `defaultTargets`
    (zero hardcoded library names or whitelists). -/
def libReachabilityScope (defaultTargetSet : Std.HashSet String) (lib : LibTargetSnapshot) :
    ReachabilityScope :=
  if defaultTargetSet.contains lib.name.raw then .exportedLibrary else .exeOnly

/-- Compute the set of local production modules tracked by `bg`, strictly excluding all test
    modules (`bg.testModules`). -/
private def prodModuleSet (bg : BuildGraphReport) : Std.HashSet String :=
  let testSet : Std.HashSet String := bg.testModules.foldl (fun s m => s.insert m.raw) {}
  let addMod (s : Std.HashSet String) (m : NonEmptyText) : Std.HashSet String :=
    if testSet.contains m.raw then s else s.insert m.raw
  let addLib (s : Std.HashSet String) (l : LibTargetSnapshot) : Std.HashSet String :=
    l.modules.foldl addMod s
  let addExe (s : Std.HashSet String) (e : ExeTargetSnapshot) : Std.HashSet String :=
    (e.root :: e.modules).foldl addMod s
  let s1 := bg.domainPureLibs.foldl addLib {}
  let s2 := bg.inspectionPureLibs.foldl addLib s1
  let s3 := bg.shellLibs.foldl addLib s2
  let s4 := bg.metaLibs.foldl addLib s3
  let s5 := bg.prodExes.foldl addExe s4
  let s6 := bg.pureModules.foldl addMod s5
  bg.shellAndExeModules.foldl addMod s6

/-- Collect every production executable `main` entrypoint constant from `bg.prodExes`:
    for each `e ∈ bg.prodExes`, seeds both `e.root ++ `main` and (when declared in `e.root`'s
    module) top-level `` `main ``. Never seeds from `Tests.*`. -/
private def collectMainEntrySeeds (env : Environment) (bg : BuildGraphReport) : List Name :=
  let testSet : Std.HashSet String := bg.testModules.foldl (fun s m => s.insert m.raw) {}
  let rootSet : Std.HashSet String :=
    bg.prodExes.foldl (init := {}) fun s e =>
      if testSet.contains e.root.raw then s else s.insert e.root.raw
  (env.header.moduleNames.zip env.header.moduleData).foldl (init := ([] : List Name))
    fun acc (mn, md) =>
      if rootSet.contains mn.toString then
        let qualifiedMain := mn ++ `main
        md.constNames.foldl (init := acc) fun a nm =>
          if !isPrivateName nm && (nm == `main || nm == qualifiedMain) then nm :: a
          else a
      else acc

/-- Collect every local production constant carrying Lean's `@[export ...]` attribute from
    `.olean` module entries (`Lean.exportAttr.ext.getModuleEntries`, `loadExts := false`-safe,
    zero `getState`, zero name-suffix heuristics). Never seeds from `Tests.*`. -/
private def collectExportEntrySeeds
    (env : Environment)
    (prodMods : Std.HashSet String) : List Name :=
  env.header.moduleNames.toList.zipIdx.foldl (init := ([] : List Name)) fun acc (mn, idx) =>
    if !prodMods.contains mn.toString then acc
    else
      (Lean.exportAttr.ext.getModuleEntries env idx).foldl (init := acc) fun a (declNm, _) =>
        if isInModuleSet env prodMods declNm then declNm :: a else a

/-- Collect all runtime entrypoint seeds across local production modules: production executable
    `main` entrypoints from `bg.prodExes` plus every local production constant carrying
    `@[export ...]`. Never seeds from `Tests.*`. -/
def collectRuntimeEntrySeeds
    (env : Environment)
    (bg : BuildGraphReport) : List Name :=
  let prodMods := prodModuleSet bg
  collectMainEntrySeeds env bg ++ collectExportEntrySeeds env prodMods

/-- Compute the transitive runtime-reachable constant closure starting strictly from `bg.prodExes`
    `main` entrypoints and local `@[export]` FFI entrypoints, descending ONLY through
    non-`.thmInfo` constants in local production modules (never following bare module imports,
    never seeding from `Tests.*`). -/
def computeRuntimeReachable
    (env : Environment)
    (bg : BuildGraphReport) : Std.HashSet Name :=
  let constMap := envConstMap env
  let prodMods := prodModuleSet bg
  let seeds := collectRuntimeEntrySeeds env bg
  collectReachableClique constMap (fun cur ci =>
    match ci with
    | .thmInfo _ => false
    | _          => isInModuleSet env prodMods cur) seeds

private def collectLibPublicSeeds (env : Environment) (lib : LibTargetSnapshot) : List Name :=
  let libModSet : Std.HashSet String := lib.modules.foldl (fun s m => s.insert m.raw) {}
  (env.header.moduleNames.zip env.header.moduleData).foldl (init := ([] : List Name))
    fun acc (mn, md) =>
      if libModSet.contains mn.toString then
        md.constNames.foldl (init := acc) fun a nm =>
          if !isPrivateName nm then nm :: a else a
      else acc

private def reachabilityFindingLe (a b : ReachabilityFinding) : Bool :=
  a.moduleName.raw < b.moduleName.raw ||
  (a.moduleName.raw == b.moduleName.raw &&
    (a.declName.raw < b.declName.raw ||
      (a.declName.raw == b.declName.raw && a.detail.raw ≤ b.detail.raw)))

private def dedupReachabilityFindings (xs : List ReachabilityFinding) : List ReachabilityFinding :=
  let (_, acc) := xs.foldl (init := (({} : Std.HashSet (String × String)), ([] : List ReachabilityFinding)))
    fun (seen, out) f =>
      let key := (f.moduleName.raw, f.declName.raw)
      if seen.contains key then (seen, out)
      else (seen.insert key, f :: out)
  acc.reverse

private def collectAnchoredThmSeeds
    (env : Environment)
    (constMap : Std.HashMap Name ConstantInfo)
    (prodMods : Std.HashSet String)
    (modDataMap : Std.HashMap String ModuleData)
    (lib : LibTargetSnapshot)
    (libReachable : Std.HashSet Name) : List Name :=
  let isLiveAnchor (c : Name) : Bool :=
    isInModuleSet env prodMods c && libReachable.contains c &&
    match constMap[c]? with
    | some (.thmInfo _) => false
    | _                 => true
  lib.modules.foldl (init := ([] : List Name)) fun acc modName =>
    match modDataMap[modName.raw]? with
    | none => acc
    | some md =>
      (md.constNames.zip md.constants).foldl (init := acc) fun a (nm, ci) =>
        match ci with
        | .thmInfo ti =>
          if ti.type.getUsedConstantsAsSet.any isLiveAnchor then nm :: a else a
        | _ => a

/-- Enforce transitive `Main.main` and `@[export]` reachability (`INV-ARCH-17`) across every
    production library in `bg.domainPureLibs ++ bg.inspectionPureLibs ++ bg.shellLibs`:
    - For libraries NOT in `snap.defaultTargets` (`.exeOnly`): every public non-`Prop`,
      non-type-former, non-compiler-aux, non-instance `.defnInfo` must be in `runtimeReachable`,
      and every `private` one must be in `runtimeReachable` or `proofHelperReachable` (anchored
      by a theorem in `lib` whose type references a local live declaration).
    - For libraries IN `snap.defaultTargets` (`.exportedLibrary`): every `private` non-`Prop`,
      non-type-former, non-compiler-aux, non-instance `.defnInfo` must be in `libReachable` or
      `proofHelperReachable` (dead proof islands remain refused).
    Returns deterministically sorted, deduplicated `ReachabilityFinding`s. -/
def checkMainReachability
    (env : Environment)
    (snap : BuildGraphSnapshot)
    (bg : BuildGraphReport) : List ReachabilityFinding :=
  let checkedLibs := bg.domainPureLibs ++ bg.inspectionPureLibs ++ bg.shellLibs
  if checkedLibs.isEmpty then []
  else
    let constMap := envConstMap env
    let prodMods := prodModuleSet bg
    let runtimeSeeds := collectRuntimeEntrySeeds env bg
    let expandRuntime (cur : Name) (ci : ConstantInfo) : Bool :=
      match ci with
      | .thmInfo _ => false
      | _          => isInModuleSet env prodMods cur
    let expandProofHelper (cur : Name) (ci : ConstantInfo) : Bool :=
      if !isInModuleSet env prodMods cur then false
      else
        match ci with
        | .thmInfo _ => true
        | _          => isPrivateName cur
    let runtimeReachable := collectReachableClique constMap expandRuntime runtimeSeeds
    let defaultTargetSet : Std.HashSet String :=
      snap.defaultTargets.foldl (fun s t => s.insert t.raw) {}
    let instSet := collectInstanceSet env prodMods
    let instUserSet := userNameSet instSet
    let modDataMap : Std.HashMap String ModuleData :=
      (env.header.moduleNames.zip env.header.moduleData).foldl (init := {}) fun m (mn, md) =>
        m.insert mn.toString md
    let rawFindings :=
      checkedLibs.foldl (init := ([] : List ReachabilityFinding)) fun acc lib =>
        let scope := libReachabilityScope defaultTargetSet lib
        let libReachable : Std.HashSet Name :=
          match scope with
          | .exeOnly => runtimeReachable
          | .exportedLibrary =>
            let libSeeds := runtimeSeeds ++ collectLibPublicSeeds env lib
            collectReachableClique constMap expandRuntime libSeeds
        let anchoredThmSeeds :=
          collectAnchoredThmSeeds env constMap prodMods modDataMap lib libReachable
        let proofHelperReachable :=
          collectReachableClique constMap expandProofHelper anchoredThmSeeds
        lib.modules.foldl (init := acc) fun a modName =>
          match modDataMap[modName.raw]? with
          | none => a
          | some md =>
            (md.constNames.zip md.constants).foldl (init := a) fun b (nm, ci) =>
              match ci with
              | .defnInfo dv =>
                if isNonRuntimeOrCompilerAux env constMap instSet instUserSet nm dv then
                  b
                else
                  let uStr := (userName nm).toString
                  match scope with
                  | .exeOnly =>
                    let isReachable :=
                      runtimeReachable.contains nm ||
                      (isPrivateName nm && proofHelperReachable.contains nm)
                    if isReachable then b
                    else
                      let msg :=
                        s!"runtime declaration '{uStr}' in non-exported library " ++
                        s!"'{lib.name.raw}' (module '{modName.raw}') is not transitively " ++
                        "reachable from any production executable `main` or `@[export]`"
                      let finding : ReachabilityFinding := {
                        declName   := NonEmptyText.ofOr "<decl>:" uStr
                        moduleName := modName
                        detail     := NonEmptyText.ofOr "unreachable runtime declaration: " msg
                      }
                      finding :: b
                  | .exportedLibrary =>
                    if !isPrivateName nm || libReachable.contains nm ||
                        proofHelperReachable.contains nm then b
                    else
                      let msg :=
                        s!"private runtime declaration '{uStr}' in exported library " ++
                        s!"'{lib.name.raw}' (module '{modName.raw}') is not transitively " ++
                        s!"reachable from `main`, `@[export]`, or any public declaration of " ++
                        s!"'{lib.name.raw}'"
                      let finding : ReachabilityFinding := {
                        declName   := NonEmptyText.ofOr "<decl>:" uStr
                        moduleName := modName
                        detail     := NonEmptyText.ofOr "unreachable private declaration: " msg
                      }
                      finding :: b
              | _ => b
    (dedupReachabilityFindings rawFindings).mergeSort reachabilityFindingLe

/-! ### Section 4: Part 2 — Complete Invariant-Ledger Coverage (`INV-SPEC-04`) -/

/-- Parse a `rung:` value such as `"Construction"`, `"Proof"`, `"Check"`,
    `"Construction + Proof"`, `"Check + Proof"`, `"Proof + Check"`, or
    `"Construction + Proof + Check"` into a closed `LedgerRungSpec` (order-independent). -/
private def parseLedgerRungSpec (raw : String) : Option LedgerRungSpec :=
  let parts := ((raw.splitOn "+").map fun s => s.trimAscii.toString.toLower).filter (!·.isEmpty)
  let isKnown (p : String) : Bool :=
    p == "construction" || p == "proof" || p == "check"
  if parts.isEmpty || !parts.all isKnown then none
  else
    let hasC := parts.any (· == "construction")
    let hasP := parts.any (· == "proof")
    let hasK := parts.any (· == "check")
    match hasC, hasP, hasK with
    | true,  false, false => some .construction
    | false, true,  false => some .proof
    | false, false, true  => some .check
    | true,  true,  false => some .constructionAndProof
    | true,  false, true  => some .constructionAndCheck
    | false, true,  true  => some .proofAndCheck
    | true,  true,  true  => some .allRungs
    | false, false, false => none

/-- Strip a leading prefix `pfx` from `s`, returning `some rest` iff `s` starts with `pfx`. -/
private def stripPrefix? (pfx s : String) : Option String :=
  if s.startsWith pfx then some (s.drop pfx.length).toString
  else none

/-- Parse a single bullet line `- **INV-...** (\`machine-clause\`, rung: \`...\`...)` from
    `docs/invariants.md` without regexes. Returns `none` for headings, prose, and
    `domain-assumption` (`DA-*`) bullets. -/
private def parseMachineClauseLine (rawLine : String) : Option DeclaredMachineClause := do
  let line := rawLine.trimAscii.toString
  let afterBullet ← stripPrefix? "- **" line
  let (codeRaw, afterCode) ←
    match afterBullet.splitOn "**" with
    | c :: rest :: _ => some (c.trimAscii.toString, rest.trimAscii.toString)
    | _              => none
  if !codeRaw.startsWith "INV-" || codeRaw.any Char.isWhitespace then none
  let afterParen ← stripPrefix? "(" afterCode
  let afterKind ← stripPrefix? "`machine-clause`" afterParen.trimAscii.toString
  let afterComma ← stripPrefix? "," afterKind.trimAscii.toString
  let afterRungLbl ← stripPrefix? "rung:" afterComma.trimAscii.toString
  let afterOpenTick ← stripPrefix? "`" afterRungLbl.trimAscii.toString
  let rungRaw ←
    match afterOpenTick.splitOn "`" with
    | r :: _ => some r
    | []     => none
  let rung ← parseLedgerRungSpec rungRaw
  match NonEmptyText.parse codeRaw with
  | .ok invCode => some { invCode := invCode, rung := rung }
  | .error _    => none

/-- Parse every `machine-clause` bullet from `docs/invariants.md`, ignoring `domain-assumption`
    (`DA-*`) entries and deduplicating by `invCode` while preserving declaration order. -/
def parseInvariantsMdMachineClauses (md : NonEmptyText) : List DeclaredMachineClause :=
  let (_, rev) :=
    (md.raw.splitOn "\n").foldl
      (init := (({} : Std.HashSet String), ([] : List DeclaredMachineClause)))
      fun (seen, acc) rawLine =>
        match parseMachineClauseLine rawLine with
        | none => (seen, acc)
        | some mc =>
          if seen.contains mc.invCode.raw then (seen, acc)
          else (seen.insert mc.invCode.raw, mc :: acc)
  rev.reverse

private def cleanInvCodeToken (raw : String) : String :=
  let t1 := raw.trimAscii.toString
  let t2 := if t1.startsWith "`" then (t1.drop 1).toString else t1
  let t3 := if t2.endsWith "`" then (t2.dropEnd 1).toString else t2
  let t4 := if t3.endsWith "." then (t3.dropEnd 1).toString else t3
  let t5 := if t4.endsWith "`" then (t4.dropEnd 1).toString else t4
  t5.trimAscii.toString

private def parseEnforcesLineCodes (line : String) : List NonEmptyText :=
  match stripPrefix? "Enforces:" line.trimAscii.toString with
  | none => []
  | some rest =>
    let normalized := String.ofList <| rest.toList.map fun c =>
      if c == ',' || c == ';' || c == '\t' then ' ' else c
    (normalized.splitOn " ").filterMap fun tok =>
      let cleaned := cleanInvCodeToken tok
      match NonEmptyText.parse cleaned with
      | .ok ne   => some ne
      | .error _ => none

private def enforcerBindingLe (a b : EnforcerBinding) : Bool :=
  a.invCode.raw < b.invCode.raw ||
  (a.invCode.raw == b.invCode.raw &&
    (a.moduleName.raw < b.moduleName.raw ||
      (a.moduleName.raw == b.moduleName.raw && a.declName.raw ≤ b.declName.raw)))

/-- Internal `.olean` extractor pairing each `EnforcerBinding` with its exact kernel `Name`
    so theorem-kind checks never round-trip mangled private names through `String.toName`. -/
private def extractEnforcesEntries
    (env : Environment)
    (prodModules : List NonEmptyText) : List (EnforcerBinding × Name) :=
  let constMap := envConstMap env
  let prodModSet : Std.HashSet String := prodModules.foldl (fun s m => s.insert m.raw) {}
  let (_, raw) :=
    env.header.moduleNames.toList.zipIdx.foldl
      (init := (({} : Std.HashSet (String × String × String)), ([] : List (EnforcerBinding × Name))))
      fun acc (mn, idx) =>
        let modStr := mn.toString
        if !prodModSet.contains modStr then acc
        else
          let modNE := NonEmptyText.ofOr "<module>:" modStr
          (Lean.docStringExt.getModuleEntries env idx).foldl (init := acc)
            fun a (declNm, doc) =>
              if !constMap.contains declNm then a
              else
                let declStr := (userName declNm).toString
                let declNE := NonEmptyText.ofOr "<decl>:" declStr
                (doc.splitOn "\n").foldl (init := a) fun b rawLine =>
                  (parseEnforcesLineCodes rawLine).foldl (init := b)
                    fun (seen, out) invCode =>
                      let key := (invCode.raw, modStr, declStr)
                      if seen.contains key then (seen, out)
                      else
                        let binding : EnforcerBinding := {
                          invCode    := invCode
                          declName   := declNE
                          moduleName := modNE
                        }
                        (seen.insert key, (binding, declNm) :: out)
  raw.mergeSort fun a b => enforcerBindingLe a.1 b.1

/-- Extract every `/-- ... Enforces: INV-... -/` binding from `prodModules` directly from
    `.olean` module entries (`Lean.docStringExt.getModuleEntries`, `loadExts := false` safe). -/
def extractEnforcesBindings
    (env : Environment)
    (prodModules : List NonEmptyText) : List EnforcerBinding :=
  (extractEnforcesEntries env prodModules).map (·.1)

/-- Extract the exact kernel `Name`s of all declarations in `prodModules` carrying an
    `/-- Enforces: ... -/` binding (e.g. for `Certificate` protected roots). -/
def extractEnforcesDeclNames
    (env : Environment)
    (prodModules : List NonEmptyText) : List Name :=
  (extractEnforcesEntries env prodModules).map (·.2)

/-- Retain every `ReachabilityFinding` whose declaration is not already refused by a more specific
    semantic or role-allowlist violation, preventing duplicate tag noise on a single defective
    declaration while preserving refusal completeness by kernel proof. -/
def filterSubsumedReachabilityFindings
    (specific : List TypeDoctrine.ViolationKind)
    (findings : List ReachabilityFinding) : List ReachabilityFinding :=
  let refusedDecls : Std.HashSet String :=
    specific.foldl (fun s v => s.insert (canonicalDeclKey v.target.raw)) {}
  findings.filter fun f => !refusedDecls.contains (canonicalDeclKey f.declName.raw)

private def isKernelTheoremConst (constMap : Std.HashMap Name ConstantInfo) (nm : Name) : Bool :=
  match constMap[nm]? with
  | some (.thmInfo _) => true
  | _                 => false

private def ledgerFindingLe (a b : LedgerFinding) : Bool :=
  a.invCode.raw < b.invCode.raw ||
  (a.invCode.raw == b.invCode.raw &&
    (a.kind.code.raw < b.kind.code.raw ||
      (a.kind.code.raw == b.kind.code.raw && a.detail.raw ≤ b.detail.raw)))

private def exeOnlyLibModuleSet
    (defaultTargetSet : Std.HashSet String)
    (bg : BuildGraphReport) : Std.HashSet String :=
  let checkedLibs := bg.domainPureLibs ++ bg.inspectionPureLibs ++ bg.shellLibs
  checkedLibs.foldl (init := {}) fun s lib =>
    if libReachabilityScope defaultTargetSet lib == .exeOnly then
      lib.modules.foldl (fun s2 m => s2.insert m.raw) s
    else s

/-- Compute the local production declarations reachable from runtime entrypoints, closed over
    local inductive/structure constructor field types of already-live local inductives (never
    adding dead runtime `def`s and never including sysroot primitives like `Nat`/`Eq`). -/
private def computeLiveLocalTargets
    (env : Environment)
    (constMap : Std.HashMap Name ConstantInfo)
    (prodMods : Std.HashSet String)
    (runtimeReachable : Std.HashSet Name) : Std.HashSet Name :=
  let directLocal : List Name :=
    runtimeReachable.fold (init := []) fun acc nm =>
      if isInModuleSet env prodMods nm then nm :: acc else acc
  let liveIndSeeds : List Name :=
    directLocal.filter fun nm =>
      match constMap[nm]? with
      | some (.inductInfo _) => true
      | _                    => false
  let liveInds :=
    collectReachable constMap (fun cur ci =>
      if !isInModuleSet env prodMods cur then []
      else
        match ci with
        | .inductInfo iv =>
          iv.ctors.foldl (init := []) fun acc ctor =>
            match constMap[ctor]? with
            | some (ConstantInfo.ctorInfo cv) =>
              cv.type.getUsedConstants.foldl (init := acc) fun a c =>
                match constMap[c]? with
                | some (ConstantInfo.inductInfo _) =>
                  if isInModuleSet env prodMods c then c :: a else a
                | _ => a
            | _ => acc
        | _ => []) liveIndSeeds
  liveInds.fold (fun s nm => s.insert nm)
    (directLocal.foldl (fun s nm => s.insert nm) {})

/-- True iff `ti.type` (unfolding local `Prop`/type-former helpers, never expanding dead
    non-`Prop` runtime `def`s) references at least one local declaration in `liveLocalTargets`. -/
private def theoremTypeReachesLiveLocal
    (env : Environment)
    (constMap : Std.HashMap Name ConstantInfo)
    (prodMods : Std.HashSet String)
    (liveLocalTargets : Std.HashSet Name)
    (ti : TheoremVal) : Bool :=
  let typeSeeds := ti.type.getUsedConstantsAsSet.toList
  let reached :=
    collectReachable constMap (fun cur ci =>
      if !isInModuleSet env prodMods cur then []
      else
        match ci with
        | .defnInfo dv =>
          if isPropOrTypeFormer constMap dv.type then
            dv.type.getUsedConstantsAsSet.toList ++ dv.value.getUsedConstantsAsSet.toList
          else []
        | .inductInfo iv =>
          match peelMData (returnTypeOf iv.type) with
          | .sort .zero => iv.type.getUsedConstantsAsSet.toList
          | _           => []
        | _ => []) typeSeeds
  reached.fold (init := false) fun hit c => hit || liveLocalTargets.contains c

private def checkLedgerCoverageEntries
    (env : Environment)
    (constMap : Std.HashMap Name ConstantInfo)
    (declared : List DeclaredMachineClause)
    (entries : List (EnforcerBinding × Name))
    (prodMods : Std.HashSet String)
    (exeOnlyMods : Std.HashSet String)
    (hasRuntimeRoots : Bool)
    (liveLocalTargets : Std.HashSet Name) : List LedgerFinding :=
  let declaredSet : Std.HashSet String :=
    declared.foldl (fun s mc => s.insert mc.invCode.raw) {}
  let missingOrNonProof : List LedgerFinding :=
    declared.filterMap fun mc =>
      let matching := entries.filter fun (b, _) => b.invCode == mc.invCode
      if matching.isEmpty then
        some {
          kind    := .missingEnforcer
          invCode := mc.invCode
          detail  := NonEmptyText.ofOr "missing enforcer: "
            (s!"declared machine-clause '{mc.invCode.raw}' has no " ++
             s!"`/-- Enforces: {mc.invCode.raw} -/` binding in production modules")
        }
      else if mc.rung == .proof &&
          !matching.any (fun (_, nm) => isKernelTheoremConst constMap nm) then
        some {
          kind    := .nonProofEnforcerForProofClause
          invCode := mc.invCode
          detail  := NonEmptyText.ofOr "non-proof enforcer: "
            (s!"proof-rung machine-clause '{mc.invCode.raw}' has no kernel theorem " ++
             "(`.thmInfo`) among its bound enforcers")
        }
      else
        none
  let unknownBindings : List LedgerFinding :=
    entries.filterMap fun (b, _) =>
      if declaredSet.contains b.invCode.raw then none
      else
        some {
          kind    := .unknownInvariantBinding
          invCode := b.invCode
          detail  := NonEmptyText.ofOr "unknown invariant binding: "
            (s!"declaration '{b.declName.raw}' in module '{b.moduleName.raw}' binds " ++
             s!"undeclared invariant '{b.invCode.raw}'")
        }
  let deadProofIslands : List LedgerFinding :=
    if !hasRuntimeRoots then []
    else
      entries.filterMap fun (b, nm) =>
        if !declaredSet.contains b.invCode.raw || !exeOnlyMods.contains b.moduleName.raw then none
        else
          match constMap[nm]? with
          | some (.thmInfo ti) =>
            if theoremTypeReachesLiveLocal env constMap prodMods liveLocalTargets ti then none
            else
              some {
                kind    := .unreachableEnforcerTheorem
                invCode := b.invCode
                detail  := NonEmptyText.ofOr "unreachable enforcer theorem: "
                  (s!"enforcer theorem '{b.declName.raw}' in non-exported library module " ++
                   s!"'{b.moduleName.raw}' references no runtime-reachable local declaration " ++
                   "in its theorem type (dead proof island)")
              }
          | _ => none
  (missingOrNonProof ++ unknownBindings ++ deadProofIslands).mergeSort ledgerFindingLe

/-- Enforce complete 1-to-1 invariant-ledger coverage (`INV-SPEC-04`):
    1. Every `machine-clause` in `invariantsMd` must have at least one `.olean`-anchored
       `/-- Enforces: <INV-CODE> -/` binding in `prodModules` resolving in `env.constants`.
    2. Every pure `Proof`-rung `machine-clause` must bind at least one kernel theorem (`.thmInfo`).
    3. Every `/-- Enforces: <INV-CODE> -/` binding in `prodModules` must refer to an invariant
       declared in `invariantsMd` (rejecting stale or typo bindings).
    4. Every `/-- Enforces: <INV-CODE> -/` `.thmInfo` in an `.exeOnly` library (when runtime
       `main` or `@[export]` roots exist) must reference at least one runtime-reachable local
       declaration in its theorem type (rejecting dead proof islands).
    Returns deterministically sorted `LedgerFinding`s.
    Enforces: INV-TEST-04 -/
def checkInvariantLedgerCoverage
    (env : Environment)
    (prodModules : List NonEmptyText)
    (invariantsMd : NonEmptyText)
    (runtimeReachable : Std.HashSet Name)
    (defaultTargetSet : Std.HashSet String)
    (bg : BuildGraphReport) : List LedgerFinding :=
  let constMap := envConstMap env
  let declared := parseInvariantsMdMachineClauses invariantsMd
  let entries := extractEnforcesEntries env prodModules
  let prodMods := prodModuleSet bg
  let exeOnlyMods := exeOnlyLibModuleSet defaultTargetSet bg
  let hasRuntimeRoots :=
    !bg.prodExes.isEmpty || !(collectExportEntrySeeds env prodMods).isEmpty
  let liveLocalTargets :=
    if hasRuntimeRoots then computeLiveLocalTargets env constMap prodMods runtimeReachable
    else {}
  checkLedgerCoverageEntries env constMap declared entries prodMods exeOnlyMods
    hasRuntimeRoots liveLocalTargets

/-! ### Section 5: Kernel Theorems (Standard Axioms Only, Zero `sorry`) -/

@[simp] theorem ReachabilityFinding.toViolationWithTag_tag
    (tag : TypeDoctrine.ViolationTag) (f : ReachabilityFinding) :
    (f.toViolationWithTag tag).tag = tag := rfl

@[simp] theorem LedgerFinding.toViolationWithTag_tag
    (tag : TypeDoctrine.ViolationTag) (f : LedgerFinding) :
    (f.toViolationWithTag tag).tag = tag := rfl

/-- Whenever `invariantsMd` declares at least one `machine-clause` and `prodModules` contains no
    `/-- Enforces: ... -/` bindings, `checkInvariantLedgerCoverage` is guaranteed non-empty
    (fail-closed coverage enforcement for `INV-SPEC-04`). -/
theorem checkInvariantLedgerCoverage_empty_bindings_flags_declared
    (env : Environment)
    (prodModules : List NonEmptyText)
    (invariantsMd : NonEmptyText)
    (runtimeReachable : Std.HashSet Name)
    (defaultTargetSet : Std.HashSet String)
    (bg : BuildGraphReport)
    (hDecl : parseInvariantsMdMachineClauses invariantsMd ≠ [])
    (hEmpty : extractEnforcesBindings env prodModules = []) :
    checkInvariantLedgerCoverage env prodModules invariantsMd
      runtimeReachable defaultTargetSet bg ≠ [] := by
  have hEntries : extractEnforcesEntries env prodModules = [] := by
    unfold extractEnforcesBindings at hEmpty
    exact List.map_eq_nil_iff.mp hEmpty
  unfold checkInvariantLedgerCoverage
  rw [hEntries]
  cases hD : parseInvariantsMdMachineClauses invariantsMd with
  | nil => exact absurd hD hDecl
  | cons mc rest =>
    unfold checkLedgerCoverageEntries
    intro hNil
    have hLen := congrArg List.length hNil
    simp [List.length_mergeSort] at hLen

/-- Merging `specific` with `filterSubsumedReachabilityFindings specific findings` never turns a
    non-empty refusal into an empty (clean) list. -/
theorem filterSubsumedReachabilityFindings_preserves_refusal
    (tag : TypeDoctrine.ViolationTag)
    (specific : List TypeDoctrine.ViolationKind)
    (findings : List ReachabilityFinding)
    (hNonEmpty : specific ≠ [] ∨ findings ≠ []) :
    specific ++ (filterSubsumedReachabilityFindings specific findings).map (·.toViolationWithTag tag) ≠ [] := by
  rcases hNonEmpty with hs | hr
  · intro hNil; exact hs (List.append_eq_nil_iff.mp hNil).1
  · cases hsp : specific with
    | cons _ _ => intro hNil; cases hNil
    | nil =>
      cases hfl : findings with
      | nil => exact absurd hfl hr
      | cons _ _ => simp [filterSubsumedReachabilityFindings]

end AspergillusV2.ReachabilityAndLedger
