import Lean
import AspergillusV2.Types.Values
import AspergillusV2.Types.NonEmpty
import AspergillusV2.Types.Domain

/-!
  Pure Lean 4 `TypeDoctrine` engine (`AspergillusV2.TypeDoctrine`, `docs/writing-lean.md`).
  - Zero `IO`, zero `Lean.Json`, zero `partial`, zero `sorry`, zero `unsafe`.
  - Zero raw primitives (`String`, `Nat`, `Bool`, `Option`) in any `structure` or `inductive` field.
  - Zero hand-rolled TOML parsing: consumes a closed `BuildGraphSnapshot` decoded directly by
    Lake's own TOML/config decoders (`Lake.Toml.loadToml`, `Lake.PackageConfig.decodeToml`,
    `Lake.LeanLibConfig.decodeToml`, `Lake.LeanExeConfig.decodeToml`).
  - Structural allowlists and fail-closed traversal:
    1. Pure module membership resolved via `env.getModuleIdxFor?` → `env.header.moduleNames`
       across Lake's actual resolved `roots`/`globs`/`srcDir` modules + transitive local closure;
       `env.find? = none` fails closed (`.unresolvedConstant`).
    2. Transitive kernel purity check via `cinfo.isUnsafe`, `Lean.isExtern`,
       `Lean.Compiler.getImplementedBy?`, `IO`/`EIO`/`BaseIO`/`EST`, `Init.Util.*`, `Init.System.*`
       (catching `dbgTrace`, `dbgTraceIfShared`, `dbgSleep`, `dbgStackTrace`, `unsafeIO`,
       `unsafeBaseIO`, and local `@[implemented_by]`/`@[extern]` as a single structural class).
    3. Structural escape-hatch ban across all production libraries & executables: any constant
       whose last name component ends with `!` (`head!`, `get!`, `getElem!`, `pos!`, ...) or
       equals `getD` (`Option.getD`, `List.getD`, `Array.getD`, ...), plus `panic`/`panicCore`/
       `panicWithPosWithDecl`/`System.FilePath.pathExists`.
    4. Pure source command allowlist via `Lean.Parser.parseCommand` with structural termination on
       remaining bytes (catching `#eval`, `#eval!`, `#guard`, `run_cmd`, `run_elab`, `run_meta`,
       `set_option`, `elab`, `macro`, `syntax` as a single class).
    5. Decidable structural value-wrapper check in `*.Types.Values` (`private mk` + at least one
       `Prop` invariant field referencing the carrier).
    6. Strict 1-to-1 `/-- Concept: ... -/` docstring extraction from `Lean.Environment`.
-/

namespace AspergillusV2.TypeDoctrine

open Lean
open AspergillusV2.Types
open AspergillusV2.Types.Values
open AspergillusV2.Types.Domain

/-- Closed diagnostic tag for every `TypeDoctrine` refusal class. -/
inductive ViolationTag where
  | sorryInDeclaration
  | unsafeInPureCore
  | nonStandardAxiom
  | ioInPureCore
  | jsonInPureCore
  | rawPrimitiveInDomainType
  | unvalidatedValueWrapper
  | pureImportsShell
  | pureImportsLeanCompiler
  | unauthorizedSubprocess
  | forbiddenEscapeHatch
  | unresolvedConstant
  | evalInPureSource
  | weakBuildOption
  | invalidBuildGraph
  | invalidConceptDocstring
  -- Software-proof quality classes (`docs/writing-proofs.md`), detected by `AspergillusV2.ProofQuality`.
  | reexportWrapperTheorem
  | trivialCasesRflRestatement
  | echoingOrHardcodedNegationHyp
  | duplicatedPrivateHelperLemma
  | rawScalarIfChain
  | anonymousNestedConjProp
  | manualBitBlastOrMissingSimpApi
  deriving Repr, BEq, DecidableEq

namespace ViolationTag

def code : ViolationTag → String
  | .sorryInDeclaration       => "sorryInDeclaration"
  | .unsafeInPureCore         => "unsafeInPureCore"
  | .nonStandardAxiom         => "nonStandardAxiom"
  | .ioInPureCore             => "ioInPureCore"
  | .jsonInPureCore           => "jsonInPureCore"
  | .rawPrimitiveInDomainType => "rawPrimitiveInDomainType"
  | .unvalidatedValueWrapper  => "unvalidatedValueWrapper"
  | .pureImportsShell         => "pureImportsShell"
  | .pureImportsLeanCompiler  => "pureImportsLeanCompiler"
  | .unauthorizedSubprocess   => "unauthorizedSubprocess"
  | .forbiddenEscapeHatch     => "forbiddenEscapeHatch"
  | .unresolvedConstant       => "unresolvedConstant"
  | .evalInPureSource         => "evalInPureSource"
  | .weakBuildOption          => "weakBuildOption"
  | .invalidBuildGraph        => "invalidBuildGraph"
  | .invalidConceptDocstring  => "invalidConceptDocstring"
  | .reexportWrapperTheorem          => "reexportWrapperTheorem"
  | .trivialCasesRflRestatement      => "trivialCasesRflRestatement"
  | .echoingOrHardcodedNegationHyp   => "echoingOrHardcodedNegationHyp"
  | .duplicatedPrivateHelperLemma    => "duplicatedPrivateHelperLemma"
  | .rawScalarIfChain                => "rawScalarIfChain"
  | .anonymousNestedConjProp         => "anonymousNestedConjProp"
  | .manualBitBlastOrMissingSimpApi  => "manualBitBlastOrMissingSimpApi"

def all : List ViolationTag := [
  .sorryInDeclaration,
  .unsafeInPureCore,
  .nonStandardAxiom,
  .ioInPureCore,
  .jsonInPureCore,
  .rawPrimitiveInDomainType,
  .unvalidatedValueWrapper,
  .pureImportsShell,
  .pureImportsLeanCompiler,
  .unauthorizedSubprocess,
  .forbiddenEscapeHatch,
  .unresolvedConstant,
  .evalInPureSource,
  .weakBuildOption,
  .invalidBuildGraph,
  .invalidConceptDocstring,
  .reexportWrapperTheorem,
  .trivialCasesRflRestatement,
  .echoingOrHardcodedNegationHyp,
  .duplicatedPrivateHelperLemma,
  .rawScalarIfChain,
  .anonymousNestedConjProp,
  .manualBitBlastOrMissingSimpApi
]

theorem mem_all (t : ViolationTag) : t ∈ all := by cases t <;> simp [all]

theorem all_nodup : all.Nodup := by decide

theorem code_injective (a b : ViolationTag) (h : a.code = b.code) : a = b := by
  cases a <;> cases b <;> simp_all [code]

end ViolationTag

/-- Closed structured `TypeDoctrine` violation value (zero raw primitives). -/
structure ViolationKind where
  tag    : ViolationTag
  target : NonEmptyText
  detail : NonEmptyText
  deriving Repr, BEq

namespace ViolationKind

def render (v : ViolationKind) : String :=
  s!"[{v.tag.code}] {v.target.raw}: {v.detail.raw}"

end ViolationKind

def mkViol (tag : ViolationTag) (target : String) (detail : String) : ViolationKind :=
  { tag    := tag
    target := match NonEmptyText.parse target with
      | .ok ne => ne
      | .error _ => NonEmptyText.prependLiteral "<target>:" target
    detail := match NonEmptyText.parse detail with
      | .ok ne => ne
      | .error _ => NonEmptyText.prependLiteral "violation: " detail }

/-- One decoded Lean option key/value pair from Lake's TOML config. -/
structure DecodedLeanOption where
  key   : NonEmptyText
  value : NonEmptyText
  deriving Repr, BEq

/-- One decoded `[[lean_lib]]` target from Lake's TOML config + resolved modules under `srcDir`. -/
structure LibTargetSnapshot where
  name         : NonEmptyText
  roots        : List NonEmptyText
  modules      : List NonEmptyText
  leanOptions  : List DecodedLeanOption
  moreLeanArgs : List NonEmptyText
  weakLeanArgs : List NonEmptyText
  deriving Repr, BEq

/-- One decoded `[[lean_exe]]` target from Lake's TOML config + resolved modules under `srcDir`. -/
structure ExeTargetSnapshot where
  name         : NonEmptyText
  root         : NonEmptyText
  modules      : List NonEmptyText
  leanOptions  : List DecodedLeanOption
  moreLeanArgs : List NonEmptyText
  weakLeanArgs : List NonEmptyText
  deriving Repr, BEq

/-- Closed snapshot of `lakefile.toml` decoded strictly by Lake's own config decoders. -/
structure BuildGraphSnapshot where
  packageName     : PackageName
  defaultTargets  : List NonEmptyText
  testDriver      : PackageName
  inspectionLib   : PackageName
  shellLib        : PackageName
  pkgLeanOptions  : List DecodedLeanOption
  pkgMoreLeanArgs : List NonEmptyText
  pkgWeakLeanArgs : List NonEmptyText
  libs            : List LibTargetSnapshot
  exes            : List ExeTargetSnapshot
  deriving Repr, BEq

/-- Resolved architectural classification computed from `BuildGraphSnapshot` and `Lean.Environment`. -/
structure BuildGraphReport where
  domainPureLibs        : List LibTargetSnapshot
  inspectionPureLibs    : List LibTargetSnapshot
  shellLibs             : List LibTargetSnapshot
  prodExes              : List ExeTargetSnapshot
  pureModules           : List NonEmptyText
  domainPureModules     : List NonEmptyText
  inspectionPureModules : List NonEmptyText
  shellAndExeModules    : List NonEmptyText
  authorizedToolModules : List NonEmptyText
  violations            : List ViolationKind
  deriving Repr, BEq

/-- Result of pure-core `Lean.Environment` inspection. -/
structure DoctrineReport where
  checkedDeclarations : List NonEmptyText
  checkedTheorems     : List NonEmptyText
  violations          : List ViolationKind
  deriving Repr, BEq

/-! ### Section 1: Closed Build-Graph & Option Verification (Lake-decoded, zero hand-rolled TOML) -/

private def checkLeanArgsWeakening (scope : String) (args : List NonEmptyText) : List ViolationKind :=
  args.foldl (init := []) fun acc arg =>
    let s := arg.raw
    if s == "-DautoImplicit=true" || s == "autoImplicit=true" then
      mkViol .weakBuildOption scope s!"forbidden Lean CLI option weakening: {s}" :: acc
    else if s == "-DrelaxedAutoImplicit=true" || s == "relaxedAutoImplicit=true" then
      mkViol .weakBuildOption scope s!"forbidden Lean CLI option weakening: {s}" :: acc
    else if s == "-DwarningAsError=false" || s == "warningAsError=false" then
      mkViol .weakBuildOption scope s!"forbidden Lean CLI option weakening: {s}" :: acc
    else acc

private def checkTargetOptionsWeakening (scope : String) (opts : List DecodedLeanOption) : List ViolationKind :=
  opts.foldl (init := []) fun acc opt =>
    if opt.key.raw == "autoImplicit" && opt.value.raw != "false" then
      mkViol .weakBuildOption scope s!"{opt.key.raw} weakened to '{opt.value.raw}' (must be false)" :: acc
    else if opt.key.raw == "relaxedAutoImplicit" && opt.value.raw != "false" then
      mkViol .weakBuildOption scope s!"{opt.key.raw} weakened to '{opt.value.raw}' (must be false)" :: acc
    else if opt.key.raw == "warningAsError" && opt.value.raw != "true" then
      mkViol .weakBuildOption scope s!"{opt.key.raw} weakened to '{opt.value.raw}' (must be true)" :: acc
    else acc

private def checkRequiredPkgOption (opts : List DecodedLeanOption) (k expected : String) : List ViolationKind :=
  let matching := opts.filter (fun o => o.key.raw == k)
  match matching with
  | [] => [mkViol .weakBuildOption "lakefile.toml" s!"missing required [leanOptions] {k} = {expected}"]
  | xs =>
    if xs.all (fun o => o.value.raw == expected) then []
    else [mkViol .weakBuildOption "lakefile.toml" s!"[leanOptions] {k} must be {expected}"]

/-- Check all Lake-decoded package and target build options for strictness (`autoImplicit=false`,
    `relaxedAutoImplicit=false`, `warningAsError=true`) and structural target invariants. -/
def checkBuildGraphSnapshot (snap : BuildGraphSnapshot) : List ViolationKind :=
  let pkgReq :=
    checkRequiredPkgOption snap.pkgLeanOptions "autoImplicit" "false" ++
    checkRequiredPkgOption snap.pkgLeanOptions "relaxedAutoImplicit" "false" ++
    checkRequiredPkgOption snap.pkgLeanOptions "warningAsError" "true" ++
    checkLeanArgsWeakening "lakefile.toml [package]" (snap.pkgMoreLeanArgs ++ snap.pkgWeakLeanArgs)
  let libOptViols := snap.libs.foldl (init := []) fun acc l =>
    acc ++ checkTargetOptionsWeakening s!"[[lean_lib]] {l.name.raw}" l.leanOptions
        ++ checkLeanArgsWeakening s!"[[lean_lib]] {l.name.raw}" (l.moreLeanArgs ++ l.weakLeanArgs)
  let exeOptViols := snap.exes.foldl (init := []) fun acc e =>
    acc ++ checkTargetOptionsWeakening s!"[[lean_exe]] {e.name.raw}" e.leanOptions
        ++ checkLeanArgsWeakening s!"[[lean_exe]] {e.name.raw}" (e.moreLeanArgs ++ e.weakLeanArgs)
  let libNames := snap.libs.map (·.name.raw)
  let exeNames := snap.exes.map (·.name.raw)
  let tdViols :=
    match snap.testDriver with
    | .unnamed => []
    | .named td =>
      let missingExe :=
        if exeNames.contains td.raw then []
        else [mkViol .invalidBuildGraph "lakefile.toml" s!"testDriver '{td.raw}' does not match any declared [[lean_exe]]"]
      let prodExes := snap.exes.filter (fun e => e.name.raw != td.raw)
      let soleExe :=
        if !snap.exes.isEmpty && prodExes.isEmpty then
          [mkViol .invalidBuildGraph "lakefile.toml"
            s!"testDriver '{td.raw}' excludes the sole [[lean_exe]] from production doctrine inspection"]
        else []
      missingExe ++ soleExe
  let roleViols :=
    (match snap.inspectionLib with
     | .unnamed => []
     | .named nm =>
       if libNames.contains nm.raw then []
       else [mkViol .invalidBuildGraph "lakefile.toml" s!"[exophial].inspectionLib '{nm.raw}' is not a declared [[lean_lib]]"]) ++
    (match snap.shellLib with
     | .unnamed => []
     | .named nm =>
       if libNames.contains nm.raw then []
       else [mkViol .invalidBuildGraph "lakefile.toml" s!"[exophial].shellLib '{nm.raw}' is not a declared [[lean_lib]]"]) ++
    (match snap.inspectionLib, snap.shellLib with
     | .named i, .named s =>
       if i == s then
         [mkViol .invalidBuildGraph "lakefile.toml" s!"[exophial].inspectionLib and shellLib cannot both be '{i.raw}'"]
       else []
     | _, _ => [])
  let noLibViols :=
    if snap.libs.isEmpty then
      [mkViol .invalidBuildGraph "lakefile.toml" "must declare at least one pure [[lean_lib]] target"]
    else []
  pkgReq ++ libOptViols ++ exeOptViols ++ tdViols ++ roleViols ++ noLibViols

/-! ### Section 2: Module Graph Resolution & FCIS Import Enforcement -/

private def isStdlibOrCoreModule (modName : Name) : Bool :=
  let s := modName.toString
  s == "Init" || s.startsWith "Init." ||
  s == "Std" || s.startsWith "Std." ||
  s == "Lean" || s.startsWith "Lean." ||
  s == "Lake" || s.startsWith "Lake." ||
  s == "Batteries" || s.startsWith "Batteries."

private def isLeanCompilerModule (modName : Name) : Bool :=
  let s := modName.toString
  s == "Lean" || s.startsWith "Lean." || s == "Lake" || s.startsWith "Lake."

private def envModuleImports (env : Environment) (modName : Name) : Option (List Name) :=
  match env.header.moduleNames.idxOf? modName with
  | none => none
  | some idx =>
    if h : idx < env.header.moduleData.size then
      some (env.header.moduleData[idx].imports.toList.map (·.module))
    else none

/-- Compute the transitive closure of local (non-stdlib) modules imported by `seeds` in `env`.
    Uses exact cardinality of `env.header.moduleNames` as pigeonhole termination bound. -/
private def transitiveLocalModules (env : Environment) (seeds : List Name) : NameSet :=
  let initSet := seeds.foldl (fun s n => s.insert n) ({} : NameSet)
  let rec go (rem : Nat) (visited : NameSet) : List Name → NameSet
    | [] => visited
    | cur :: queue =>
      match rem with
      | 0 => visited
      | r + 1 =>
        let imps := match envModuleImports env cur with
          | some xs => xs
          | none => []
        let (vis', next) := imps.foldl (init := (visited, queue)) fun (v, q) imp =>
          if isStdlibOrCoreModule imp || v.contains imp then (v, q)
          else (v.insert imp, imp :: q)
        go r vis' next
  go (env.header.moduleNames.size + seeds.length + 1) initSet seeds

private def dedupNonEmpty (xs : List NonEmptyText) : List NonEmptyText :=
  (xs.foldl (init := (({} : Std.HashSet String), ([] : List NonEmptyText))) fun (seen, acc) x =>
    if seen.contains x.raw then (seen, acc)
    else (seen.insert x.raw, x :: acc)).2.reverse

/-- Analyze the Lake-decoded build graph against the elaborated `Lean.Environment`:
    - Verifies `leanOptions`, `moreLeanArgs`/`weakLeanArgs`, `testDriver`, and `[exophial]` roles.
    - Classifies every library into `domainPureLibs`, `inspectionPureLibs`, or `shellLibs`.
    - Computes the transitive local closure of every pure library via `env.header.moduleData`
      so modules added via `roots`, `globs`, `srcDir`, or undeclared local helper imports
      can NEVER escape pure-core inspection.
    - Enforces `INV-ARCH-01`: no pure module may import any shell module (or `Lake.*`), and no
      domain pure module may import `Lean.*`. -/
def analyzeBuildGraphFromEnv (snap : BuildGraphSnapshot) (env : Environment) : BuildGraphReport :=
  let baseViols := checkBuildGraphSnapshot snap
  let isShellLib (l : LibTargetSnapshot) : Bool :=
    match snap.shellLib with
    | .named s => l.name == s
    | .unnamed => false
  let isInspLib (l : LibTargetSnapshot) : Bool :=
    match snap.inspectionLib with
    | .named i => l.name == i
    | .unnamed => false
  let shellLibs := snap.libs.filter isShellLib
  let inspLibs := snap.libs.filter (fun l => isInspLib l && !isShellLib l)
  let domainLibs := snap.libs.filter (fun l => !isShellLib l && !isInspLib l)
  let prodExes :=
    match snap.testDriver with
    | .unnamed => snap.exes
    | .named td => snap.exes.filter (fun e => e.name != td)
  let testDriverExes : List ExeTargetSnapshot :=
    match snap.testDriver with
    | .unnamed => []
    | .named td => snap.exes.filter (fun (e : ExeTargetSnapshot) => e.name == td)
  let prodRootPrefixes : List String :=
    (snap.libs.map (fun l => l.roots.map (·.raw))).flatten ++
    (prodExes.map (·.root.raw))
  let testNsPrefixes : List String :=
    testDriverExes.map fun te =>
      let segs := (te.root.raw.splitOn ".").filter (fun s => !s.isEmpty)
      let rec pickPrefix (acc : String) : List String → String
        | [] => acc
        | seg :: rest =>
          let cand := if acc.isEmpty then seg else acc ++ "." ++ seg
          let collides := prodRootPrefixes.any fun p =>
            p == cand || p.startsWith (cand ++ ".") || cand.startsWith (p ++ ".")
          if !collides then cand
          else pickPrefix cand rest
      pickPrefix "" segs
  let isTestNamespace (modStr : String) : Bool :=
    testNsPrefixes.any fun p => !p.isEmpty && (modStr == p || modStr.startsWith (p ++ "."))
  let shellModSet : Std.HashSet String :=
    shellLibs.foldl (init := {}) fun s l =>
      l.modules.foldl (fun s2 m => s2.insert m.raw) s
  let exeModSet : Std.HashSet String :=
    prodExes.foldl (init := {}) fun s e =>
      e.modules.foldl (fun s2 m => s2.insert m.raw) s
  let domainSeeds := (domainLibs.map (·.modules)).flatten.map (fun m => m.raw.toName)
  let inspSeeds := (inspLibs.map (·.modules)).flatten.map (fun m => m.raw.toName)
  let domainClosure := transitiveLocalModules env domainSeeds
  let inspClosure := transitiveLocalModules env inspSeeds
  -- Check import boundaries on every module in domainClosure and inspClosure
  let checkPureImport (allowLean : Bool) (modName : Name) (acc : List ViolationKind) : List ViolationKind :=
    match envModuleImports env modName with
    | none =>
      mkViol .unresolvedConstant modName.toString "module missing from elaborated Lean.Environment header" :: acc
    | some imps =>
      imps.foldl (init := acc) fun a imp =>
        let impStr := imp.toString
        if shellModSet.contains impStr || exeModSet.contains impStr || isTestNamespace impStr then
          mkViol .pureImportsShell modName.toString s!"pure module imports shell/test/executable module '{impStr}' (INV-ARCH-01)" :: a
        else if !allowLean && isLeanCompilerModule imp then
          mkViol .pureImportsLeanCompiler modName.toString s!"domain pure module imports Lean/Lake compiler module '{impStr}'" :: a
        else if allowLean && (impStr == "Lake" || impStr.startsWith "Lake.") then
          mkViol .pureImportsShell modName.toString s!"inspection pure module imports Lake module '{impStr}'" :: a
        else a
  let importViols :=
    domainClosure.foldl (fun acc m => checkPureImport false m acc)
      (inspClosure.foldl (fun acc m => checkPureImport true m acc) [])
  let nameSetToNE (ns : NameSet) : List NonEmptyText :=
    ns.foldl (init := []) fun acc n =>
      if shellModSet.contains n.toString || exeModSet.contains n.toString then acc
      else match NonEmptyText.parse n.toString with
        | .ok ne => ne :: acc
        | .error _ => acc
  let domainMods := dedupNonEmpty (nameSetToNE domainClosure)
  let inspMods := dedupNonEmpty (nameSetToNE inspClosure)
  let pureMods := dedupNonEmpty (domainMods ++ inspMods)
  let shellAndExeMods := dedupNonEmpty ((shellLibs.map (·.modules)).flatten ++ (prodExes.map (·.modules)).flatten)
  let authorizedToolMods := shellLibs.foldl (init := []) fun acc l =>
    let candidate := l.name.raw ++ ".ExternalTool"
    match NonEmptyText.parse candidate with
    | .ok ne => ne :: acc
    | .error _ => acc
  { domainPureLibs        := domainLibs
    inspectionPureLibs    := inspLibs
    shellLibs             := shellLibs
    prodExes              := prodExes
    pureModules           := pureMods
    domainPureModules     := domainMods
    inspectionPureModules := inspMods
    shellAndExeModules    := shellAndExeMods
    authorizedToolModules := authorizedToolMods
    violations            := baseViols ++ importViols }

/-! ### Section 3: Structural Kernel Purity, Escape-Hatch, and Type-Discipline Checks -/

private def moduleNameOf (env : Environment) (n : Name) : Option Name :=
  match env.getModuleIdxFor? n with
  | some idx =>
    if h : idx.toNat < env.header.moduleNames.size then
      some env.header.moduleNames[idx.toNat]
    else none
  | none => none

private def isInModuleSet (env : Environment) (mods : Std.HashSet String) (n : Name) : Bool :=
  match moduleNameOf env n with
  | some mn => mods.contains mn.toString
  | none => false

private def isValuesWrapperModule (env : Environment) (n : Name) : Bool :=
  match moduleNameOf env n with
  | some mn =>
    let s := mn.toString
    s.endsWith ".Types.Values" || (s.splitOn ".Types.Values.").length > 1
  | none => false

private def isStandardAxiom (n : Name) : Bool :=
  n == ``propext || n == ``Classical.choice || n == ``Quot.sound

private def isForbiddenIOMonadName (n : Name) : Bool :=
  let s := n.toString
  s == "IO" || s.startsWith "IO." ||
  s == "EIO" || s.startsWith "EIO." ||
  s == "BaseIO" || s.startsWith "BaseIO." ||
  s == "EST" || s.startsWith "EST." ||
  s == "IO.RealWorld"

private def isForbiddenImpureStdlibModule (modName : Name) : Bool :=
  let s := modName.toString
  s == "Init.Util" || s.startsWith "Init.Util." ||
  s == "Init.System" || s.startsWith "Init.System." ||
  s == "Init.Control.EState" || s.startsWith "Init.Control.EState." ||
  s == "Lake" || s.startsWith "Lake."

/-- Pure stdlib data/core modules whose internal `@[extern]` / `@[implemented_by]` implementations
    (such as `Nat.add`, `String.append`, `ByteArray.push`, `Std.HashMap`) are trusted pure primitives. -/
private def isAllowedPureStdlibModule (modName : Name) : Bool :=
  let s := modName.toString
  !isForbiddenImpureStdlibModule modName &&
  (s == "Init.Prelude" || s == "Init.Core" || s == "Init.Coe" || s == "Init.WF" ||
   s == "Init.Notation" || s == "Init.NotationExtra" || s == "Init.SizeOf" ||
   s == "Init.ByCases" || s == "Init.Classical" || s == "Init.PropLemmas" ||
   s == "Init.SimpLemmas" || s == "Init.Tactics" || s == "Init.Ext" ||
   s == "Init.GetElem" || s == "Init.WFTactics" ||
   s == "Init.Omega" || s.startsWith "Init.Omega." ||
   s == "Init.Grind" || s.startsWith "Init.Grind." ||
   s.startsWith "Init.Data." || s.startsWith "Init.Control." ||
   s.startsWith "Std.Data." || s.startsWith "Std.Internal." || s.startsWith "Std.Classes.")

private def isForbiddenJson (n : Name) : Bool :=
  let s := n.toString
  s == "Lean.Json" || s.startsWith "Lean.Json." ||
  s == "Lean.JsonNumber" || s.startsWith "Lean.JsonNumber." ||
  s == "Lean.ToJson" || s.startsWith "Lean.ToJson." ||
  s == "Lean.FromJson" || s.startsWith "Lean.FromJson." ||
  s == "Lean.toJson" || s.startsWith "Lean.fromJson?"

private def isBannedDomainPrimitive (n : Name) : Bool :=
  n == ``String || n == ``Nat || n == ``Bool || n == ``Option ||
  n == ``Int || n == ``Char || n == ``Float || n == ``Substring ||
  n == ``UInt8 || n == ``UInt16 || n == ``UInt32 || n == ``UInt64 || n == ``USize ||
  n == ``Int8 || n == ``Int16 || n == ``Int32 || n == ``Int64 || n == ``ISize

private def isProcessSpawnConst (n : Name) : Bool :=
  let s := n.toString
  s == "IO.Process.output" || s == "IO.Process.spawn" || s == "IO.Process.run" ||
  s.startsWith "IO.Process.Child." || s == "Lean.findSysroot"

/-- Structural escape-hatch / fallback / panic ban across ALL production code:
    - Any constant whose last component ends with `!` (`head!`, `get!`, `getElem!`, `pos!`, `panic!`, ...)
    - Any constant whose last component is `getD` (`Option.getD`, `List.getD`, `Array.getD`, `HashMap.getD`, ...)
    - `panic`, `panicCore`, `panicWithPosWithDecl`, `System.FilePath.pathExists`. -/
private def isForbiddenEscapeHatch (n : Name) : Bool :=
  n == ``System.FilePath.pathExists ||
  n == ``panic ||
  n == ``panicCore ||
  n == ``panicWithPosWithDecl ||
  match n with
  | .str _ last => last.endsWith "!" || last == "getD"
  | _ => false

/-- Determine whether `e` is a Type-level sort (`Sort u` with `u ≠ 0`) by unfolding type aliases
    strictly within the finite environment cardinality (failing closed if budget exhausted). -/
private def isTypeSort (env : Environment) (e : Expr) : Bool :=
  let maxSteps := env.constants.map₁.size + env.constants.map₂.toList.length + 1024
  let rec goExpr (budget : Nat) (unfolded : NameSet) (expr : Expr) : Bool :=
    match budget with
    | 0 => true -- fail-closed
    | b + 1 =>
      match expr with
      | .sort .zero => false
      | .sort _ => true
      | .forallE _ _ body _ => goExpr b unfolded body
      | .mdata _ inner => goExpr b unfolded inner
      | .letE _ _ val body _ => goExpr b unfolded (body.instantiate1 val)
      | _ =>
        match expr.getAppFn with
        | .const nm _ =>
          if unfolded.contains nm then false
          else
            match env.find? nm with
            | some (.defnInfo dv) => goExpr b (unfolded.insert nm) dv.value
            | _ => false
        | _ => false
  goExpr maxSteps {} e

/-- `dom`, the type of a constructor field, is itself a `Type`-level type (a data field) rather than a
    proposition (an invariant field). `isTypeSort` answers a different question (is the expression a
    sort?), so a field type is classified through the result sort of its head constant: `Nat : Type`
    and `Option α : Type` are data, `Eq a b : Prop` and `n > 0 : Prop` are invariants. Pi-types are
    classified by their codomain; heads that are not constants (type variables) count as data. -/
private def isDataFieldType (env : Environment) : Expr → Bool
  | .mdata _ inner => isDataFieldType env inner
  | .forallE _ _ body _ => isDataFieldType env body
  | e =>
    match e.getAppFn with
    | .const nm _ =>
      match env.find? nm with
      | some ci =>
        let rec stripArgs : Nat → Expr → Expr
          | k + 1, .forallE _ _ b _ => stripArgs k b
          | _, t => t
        isTypeSort env (stripArgs e.getAppNumArgs ci.type)
      | none => true
    | _ => true

private def stripLeadingLambdas : Expr → Expr
  | .lam _ _ body _ => stripLeadingLambdas body
  | .mdata _ inner => stripLeadingLambdas inner
  | e => e

private def extractBinderDomains : Expr → List Expr
  | .forallE _ dom body _ => dom :: extractBinderDomains body
  | .mdata _ inner => extractBinderDomains inner
  | _ => []

/-- Outcome of primitive search in a domain type expression (fail-closed on unresolved constants or budget). -/
private inductive PrimSearchResult where
  | clean
  | bannedPrimitive (prim : Name)
  | unresolved      (constName : Name)

/-- Recursively check a field type expression for banned raw primitives, unfolding type aliases
    and recursing strictly into `Type`-level arguments of applied type constructors (`Fin n`, `Vector α n`).
    Fails closed on unresolved constants or traversal budget exhaustion. -/
private def findBannedPrimitive (env : Environment) (e : Expr) : PrimSearchResult :=
  let maxSteps := env.constants.map₁.size + env.constants.map₂.toList.length + 1024
  let rec go (budget : Nat) (unfolded : NameSet) (expr : Expr) : PrimSearchResult :=
    match budget with
    | 0 => .unresolved `AspergillusV2.traversalBudgetExceeded -- fail-closed
    | b + 1 =>
      match expr with
      | .mdata _ inner => go b unfolded inner
      | .letE _ _ val body _ =>
        match go b unfolded val with
        | .clean => go b unfolded (body.instantiate1 val)
        | hit => hit
      | .lam _ _ body _ => go b unfolded body
      | .forallE _ dom body _ =>
        match go b unfolded dom with
        | .clean => go b unfolded body
        | hit => hit
      | _ =>
        match expr.getAppFn with
        | .const nm _ =>
          if isBannedDomainPrimitive nm then
            .bannedPrimitive nm
          else
            let args := expr.getAppArgs.toList
            match env.find? nm with
            | none => .unresolved nm
            | some cinfo =>
              let aliasRes : PrimSearchResult :=
                match cinfo with
                | .defnInfo defVal =>
                  if unfolded.contains nm then .clean
                  else go b (unfolded.insert nm) (stripLeadingLambdas defVal.value)
                | _ => .clean
              match aliasRes with
              | .clean =>
                let paramDomains := extractBinderDomains cinfo.type
                let rec checkArgs : List Expr → List Expr → PrimSearchResult
                  | [], _ => .clean
                  | a :: as', d :: ds' =>
                    if isTypeSort env d then
                      match go b unfolded a with
                      | .clean => checkArgs as' ds'
                      | hit => hit
                    else
                      checkArgs as' ds'
                  | a :: as', [] =>
                    match go b unfolded a with
                    | .clean => checkArgs as' []
                    | hit => hit
                checkArgs args paramDomains
              | hit => hit
        | _ => .clean
  go maxSteps {} e

private def checkInductiveTypeDiscipline (env : Environment) (indName : Name) (indVal : InductiveVal) :
    List ViolationKind :=
  if isTypeSort env indVal.type then
    let inValuesMod := isValuesWrapperModule env indName
    let checkCtor (ctorName : Name) : List ViolationKind :=
      match env.find? ctorName with
      | none =>
        [mkViol .unresolvedConstant indName.toString s!"constructor '{ctorName}' missing from Lean.Environment"]
      | some cinfo =>
        let rec stripParams (k : Nat) (e : Expr) : Expr :=
          match k, e with
          | 0, e => e
          | k' + 1, .forallE _ _ body _ => stripParams k' body
          | _, e => e
        let fieldExpr := stripParams indVal.numParams cinfo.type
        if inValuesMod then
          -- Decidable structural value-wrapper check: private constructor + ≥ 1 Prop field referencing carrier
          let isPrivateCtor := Lean.isPrivateName ctorName
          let rec inspectFields (hasPropRef : Bool) (hasCarrier : Bool) : Expr → (Bool × Bool)
            | .forallE _ dom body _ =>
              let isData := isDataFieldType env dom
              let isPropField := !isData && dom.hasLooseBVars
              inspectFields (hasPropRef || isPropField) (hasCarrier || isData) body
            | .mdata _ inner => inspectFields hasPropRef hasCarrier inner
            | _ => (hasPropRef, hasCarrier)
          let (hasPropRef, hasCarrier) := inspectFields false false fieldExpr
          if hasCarrier && (!isPrivateCtor || !hasPropRef) then
            [mkViol .unvalidatedValueWrapper indName.toString
              s!"value wrapper '{indName}' in *.Types.Values must use `private mk ::` with at least one `Prop` invariant field referencing its carrier"]
          else []
        else
          -- Domain type outside *.Types.Values: zero raw primitives in non-Prop fields
          let rec checkFields (idx : Nat) : Expr → List ViolationKind
            | .forallE binderName dom body _ =>
              let thisViol :=
                if isDataFieldType env dom then
                  match findBannedPrimitive env dom with
                  | .clean => []
                  | .bannedPrimitive prim =>
                    [mkViol .rawPrimitiveInDomainType indName.toString
                      s!"field '{binderName}' (#{idx}) of constructor '{ctorName}' carries raw primitive '{prim}'"]
                  | .unresolved nm =>
                    [mkViol .unresolvedConstant indName.toString
                      s!"unresolved type constant '{nm}' while checking field '{binderName}'"]
                else []
              thisViol ++ checkFields (idx + 1) body
            | .mdata _ inner => checkFields idx inner
            | _ => []
          checkFields 0 fieldExpr
    (indVal.ctors.map checkCtor).flatten
  else []

/-- Single `O(V + E)` multi-source BFS checking non-standard axioms and unresolved constants
    reachable from `roots`, preserving exact root attribution via `origin` map. -/
private def checkReachableAxiomsBatch (env : Environment) (roots : List Name) : List ViolationKind :=
  let maxNodes := env.constants.map₁.size + env.constants.map₂.toList.length + roots.length + 1
  let (initOrigin, initQueue) :=
    roots.foldl (init := (({} : Std.HashMap Name Name), ([] : List Name))) fun (orig, q) r =>
      if orig.contains r then (orig, q)
      else (orig.insert r r, r :: q)
  let rec go (rem : Nat) (origin : Std.HashMap Name Name) (viols : List ViolationKind) :
      List Name → List ViolationKind
    | [] => viols
    | cur :: queue =>
      let root := match origin.get? cur with | some r => r | none => cur
      match rem with
      | 0 => mkViol .unresolvedConstant root.toString s!"axiom traversal exceeded environment size at '{cur}'" :: viols
      | r + 1 =>
        match env.find? cur with
        | none =>
          go r origin (mkViol .unresolvedConstant root.toString s!"unresolved constant '{cur}' in axiom walk" :: viols) queue
        | some (.axiomInfo _) =>
          let viols' :=
            if isStandardAxiom cur then viols
            else if cur == ``sorryAx then viols -- reported directly as sorryInDeclaration
            else mkViol .nonStandardAxiom root.toString s!"depends on non-standard axiom '{cur}'" :: viols
          go r origin viols' queue
        | some ci =>
          let (orig', next) := ci.getUsedConstantsAsSet.foldl (init := (origin, queue)) fun (o, q) c =>
            if o.contains c then (o, q)
            else (o.insert c root, c :: q)
          go r orig' viols next
  go maxNodes initOrigin [] initQueue

/-- Single `O(V + E)` multi-source transitive structural purity walk over all pure declarations:
    - Fails closed on `env.find? = none`.
    - Checks every pure declaration's direct attributes (`isUnsafe`, `@[extern]`, `@[implemented_by]`)
      and direct constant calls (`isForbiddenEscapeHatch`, `isForbiddenJson`, `IO`/`Init.Util`/`Init.System`).
    - Walks the transitive non-stdlib closure ONCE (`O(V + E)` total!) preserving exact root attribution
      for any transitively reached `unsafe`, local `@[extern]`/`@[implemented_by]`, `IO`/`Init.Util`/`Init.System`,
      or `Lean.Json`. -/
private def checkTransitivePureSafetyBatch (env : Environment)
    (pureDecls : List (Name × ConstantInfo × Bool)) : List ViolationKind :=
  let maxNodes := env.constants.map₁.size + env.constants.map₂.toList.length + pureDecls.length + 1
  -- Direct checks on every pure decl + seed queue with direct used constants
  let (directViols, initOrigin, initQueue) :=
    pureDecls.foldl (init := (([] : List ViolationKind), ({} : Std.HashMap Name (Name × Bool)), ([] : List Name)))
      fun (accV, orig, q) (root, rootInfo, allowLean) =>
        let v1 := if rootInfo.isUnsafe then
            mkViol .unsafeInPureCore root.toString "declaration is marked `unsafe`" :: accV
          else accV
        let v2 := if Lean.isExtern env root then
            mkViol .unsafeInPureCore root.toString "pure declaration uses `@[extern]`" :: v1
          else v1
        let v3 := match Lean.Compiler.getImplementedBy? env root with
          | some impl => mkViol .unsafeInPureCore root.toString s!"pure declaration uses `@[implemented_by {impl}]`" :: v2
          | none => v2
        let used := rootInfo.getUsedConstantsAsSet
        let v4 := used.foldl (init := v3) fun vs c =>
          let vs1 :=
            if isForbiddenEscapeHatch c then
              mkViol .forbiddenEscapeHatch root.toString s!"uses forbidden escape hatch / partial / fallback '{c}'" :: vs
            else vs
          let vs2 :=
            if isForbiddenJson c then
              mkViol .jsonInPureCore root.toString s!"references forbidden JSON constant '{c}'" :: vs1
            else vs1
          let inImpureStd := match moduleNameOf env c with
            | some mn => isForbiddenImpureStdlibModule mn
            | none => false
          if isForbiddenIOMonadName c || inImpureStd then
            mkViol .ioInPureCore root.toString s!"reaches impure/IO/debug constant '{c}'" :: vs2
          else vs2
        let orig0 := orig.insert root (root, allowLean)
        let (orig', q') := used.foldl (init := (orig0, q)) fun (o, qq) c =>
          if o.contains c then (o, qq)
          else (o.insert c (root, allowLean), c :: qq)
        (v4, orig', q')
  -- Transitive non-stdlib walk (visits each constant at most once!)
  let rec go (rem : Nat) (origin : Std.HashMap Name (Name × Bool)) (viols : List ViolationKind) :
      List Name → List ViolationKind
    | [] => viols
    | cur :: queue =>
      let (root, allowLean) := match origin.get? cur with | some p => p | none => (cur, false)
      match rem with
      | 0 => mkViol .unresolvedConstant root.toString s!"purity traversal exceeded environment size at '{cur}'" :: viols
      | r + 1 =>
        match env.find? cur with
        | none =>
          go r origin (mkViol .unresolvedConstant root.toString s!"unresolved constant '{cur}' in Lean.Environment" :: viols) queue
        | some ci =>
          let mod? := moduleNameOf env cur
          let inAllowedStd := match mod? with
            | some mn => isAllowedPureStdlibModule mn
            | none => false
          let inAllowedLean := match mod? with
            | some mn =>
              allowLean &&
              ((isLeanCompilerModule mn && !(mn.toString == "Lake" || mn.toString.startsWith "Lake.")) ||
               mn.toString == "Init.Meta" || mn.toString.startsWith "Init.Meta.")
            | none => false
          let inImpureStd := match mod? with
            | some mn => isForbiddenImpureStdlibModule mn
            | none => false
          let v1 := if isForbiddenJson cur then
              mkViol .jsonInPureCore root.toString s!"transitively reaches forbidden JSON constant '{cur}'" :: viols
            else viols
          let v2 := if isForbiddenIOMonadName cur || inImpureStd then
              mkViol .ioInPureCore root.toString s!"transitively reaches impure/IO/debug constant '{cur}'" :: v1
            else v1
          let v3 := if ci.isUnsafe && !inAllowedStd && !inAllowedLean then
              mkViol .unsafeInPureCore root.toString s!"reaches unsafe declaration '{cur}'" :: v2
            else v2
          let v4 :=
            if !inAllowedStd && !inAllowedLean then
              let a1 := if Lean.isExtern env cur then
                  mkViol .unsafeInPureCore root.toString s!"reaches local/unauthorized @[extern] declaration '{cur}'" :: v3
                else v3
              match Lean.Compiler.getImplementedBy? env cur with
              | some impl => mkViol .unsafeInPureCore root.toString s!"reaches @[implemented_by {impl}] override on '{cur}'" :: a1
              | none => a1
            else v3
          let shouldDescend := !inAllowedStd && !inAllowedLean && !inImpureStd
          if shouldDescend then
            let (orig', next) := ci.getUsedConstantsAsSet.foldl (init := (origin, queue)) fun (o, qq) c =>
              if o.contains c then (o, qq) else (o.insert c (root, allowLean), c :: qq)
            go r orig' v4 next
          else
            go r origin v4 queue
  go maxNodes initOrigin directViols initQueue

/-- Inspect all declarations belonging to pure library modules in `env` in `O(V + E)` time. -/
def checkEnvironment (env : Environment) (domainPureMods : List NonEmptyText)
    (inspectionPureMods : List NonEmptyText) : DoctrineReport :=
  let domainSet : Std.HashSet String := domainPureMods.foldl (fun s m => s.insert m.raw) {}
  let inspSet : Std.HashSet String := inspectionPureMods.foldl (fun s m => s.insert m.raw) {}
  let allPureSet : Std.HashSet String := inspSet.fold (fun s m => s.insert m) domainSet
  let step (acc : List NonEmptyText × List NonEmptyText × List (Name × ConstantInfo × Bool) × List Name × List ViolationKind)
      (nm : Name) (ci : ConstantInfo) :=
    if !isInModuleSet env allPureSet nm then acc
    else
      match ci with
      | .quotInfo _ => acc
      | _ =>
        let (decls, thms, pureDecls, axiomRoots, viols) := acc
        let allowLean := match moduleNameOf env nm with
          | some mn => inspSet.contains mn.toString && !domainSet.contains mn.toString
          | none => false
        let nameNE := match NonEmptyText.parse nm.toString with
          | .ok ne => ne
          | .error _ => NonEmptyText.prependLiteral "<decl>:" nm.toString
        let decls' := nameNE :: decls
        let usedSet := ci.getUsedConstantsAsSet
        let sorryViols :=
          if usedSet.contains ``sorryAx then
            [mkViol .sorryInDeclaration nm.toString "declaration uses `sorry` (`sorryAx`)"]
          else []
        let (thms', axiomViols) :=
          match ci with
          | .thmInfo _ => (nameNE :: thms, [])
          | .axiomInfo _ => (thms, [mkViol .nonStandardAxiom nm.toString "custom `axiom` declared inside pure core"])
          | _ => (thms, [])
        let typeViols :=
          match ci with
          | .inductInfo indVal => checkInductiveTypeDiscipline env nm indVal
          | _ => []
        (decls', thms', (nm, ci, allowLean) :: pureDecls, nm :: axiomRoots, sorryViols ++ axiomViols ++ typeViols ++ viols)
  let (d1, t1, p1, a1, v1) := env.constants.map₁.fold (init := ([], [], [], [], [])) step
  let (d2, t2, p2, a2, v2) := env.constants.map₂.toList.foldl (init := (d1, t1, p1, a1, v1)) fun acc (nm, ci) => step acc nm ci
  let purityViols := checkTransitivePureSafetyBatch env p2
  let axiomBatchViols := checkReachableAxiomsBatch env a2
  { checkedDeclarations := d2, checkedTheorems := t2, violations := v2 ++ purityViols ++ axiomBatchViols }

/-- Enforce subprocess confinement (`IO.Process.*`, `Lean.findSysroot`) strictly to authorized
    `*.ExternalTool` modules across all shell libraries and production executables. -/
def checkShellSubprocessConfinement (env : Environment) (shellAndExeMods : List NonEmptyText)
    (authorizedToolMods : List NonEmptyText) : List ViolationKind :=
  let targetSet : Std.HashSet String := shellAndExeMods.foldl (fun s m => s.insert m.raw) {}
  let authSet : Std.HashSet String := authorizedToolMods.foldl (fun s m => s.insert m.raw) {}
  let step (acc : List ViolationKind) (nm : Name) (ci : ConstantInfo) : List ViolationKind :=
    if !isInModuleSet env targetSet nm || isInModuleSet env authSet nm then acc
    else
      match ci with
      | .quotInfo _ => acc
      | _ =>
        ci.getUsedConstantsAsSet.foldl (init := acc) fun a c =>
          if isProcessSpawnConst c then
            mkViol .unauthorizedSubprocess nm.toString
              s!"unauthorized subprocess primitive '{c}' outside authorized ExternalTool module" :: a
          else a
  let v1 := env.constants.map₁.fold (init := []) step
  env.constants.map₂.toList.foldl (init := v1) fun acc (nm, ci) => step acc nm ci

/-- Enforce production safety (`sorry`, `unsafe`, non-standard axioms, and structural `!`/`getD`/panic/`pathExists`
    escape hatches) across all shell libraries and production executables in `O(V + E)` time. -/
def checkProdSafety (env : Environment) (shellAndExeMods : List NonEmptyText) : List ViolationKind :=
  let targetSet : Std.HashSet String := shellAndExeMods.foldl (fun s m => s.insert m.raw) {}
  let step (acc : List Name × List ViolationKind) (nm : Name) (ci : ConstantInfo) : (List Name × List ViolationKind) :=
    if !isInModuleSet env targetSet nm then acc
    else
      match ci with
      | .quotInfo _ => acc
      | _ =>
        let (roots, viols) := acc
        let used := ci.getUsedConstantsAsSet
        let vSorry :=
          if used.contains ``sorryAx then
            [mkViol .sorryInDeclaration nm.toString "production declaration uses `sorry` (`sorryAx`)"]
          else []
        let vUnsafe :=
          if ci.isUnsafe then
            [mkViol .unsafeInPureCore nm.toString "production declaration is marked `unsafe`"]
          else []
        let vAxiom :=
          match ci with
          | .axiomInfo _ => [mkViol .nonStandardAxiom nm.toString "custom `axiom` in production shell/exe"]
          | _ =>
            if used.contains `Lean.ofReduceBool || used.contains `Lean.trustCompiler then
              [mkViol .nonStandardAxiom nm.toString "production shell/exe uses compiler-trusted reduction (`native_decide`/`bv_decide`)"]
            else []
        let roots' :=
          match ci with
          | .thmInfo _ => nm :: roots
          | _ => roots
        let vEsc := used.foldl (init := []) fun a c =>
          if isForbiddenEscapeHatch c then
            mkViol .forbiddenEscapeHatch nm.toString s!"uses forbidden escape hatch / partial / fallback '{c}'" :: a
          else a
        (roots', vSorry ++ vUnsafe ++ vAxiom ++ vEsc ++ viols)
  let (r1, v1) := env.constants.map₁.fold (init := ([], [])) step
  let (r2, v2) := env.constants.map₂.toList.foldl (init := (r1, v1)) fun acc (nm, ci) => step acc nm ci
  v2 ++ checkReachableAxiomsBatch env r2

/-! ### Section 4: Pure Source Command Allowlist (Zero Arbitrary Fuel) -/

/-- Closed allowlist of legal pure Lean module/declaration top-level command syntax kinds.
    Automatically refuses `#eval`, `#eval!`, `#guard`, `#check`, `run_cmd`, `run_elab`, `run_meta`,
    `set_option`, `elab`, `macro`, `syntax`, etc. as ONE structural class! -/
private def isAllowedPureCommandKind (k : SyntaxNodeKind) : Bool :=
  k == ``Lean.Parser.Command.declaration ||
  k == ``Lean.Parser.Command.deriving ||
  k == ``Lean.Parser.Command.namespace ||
  k == ``Lean.Parser.Command.section ||
  k == ``Lean.Parser.Command.end ||
  k == ``Lean.Parser.Command.open ||
  k == ``Lean.Parser.Command.export ||
  k == ``Lean.Parser.Command.variable ||
  k == ``Lean.Parser.Command.universe ||
  k == ``Lean.Parser.Command.attribute ||
  k == ``Lean.Parser.Command.in ||
  k == ``Lean.Parser.Command.moduleDoc ||
  k == ``Lean.Parser.Command.mutual ||
  k == ``Lean.Parser.Command.eoi

/-- The command declares (or attaches) a `@[simp]`/`@[grind]` attribute, read off the parsed
    `Lean.Syntax` (no text matching). Under `loadExts := false` the `simp`/`grind` attribute syntaxes
    are not registered, so they parse as `Attr.simple` with the attribute name as identifier; with
    extensions loaded they parse as `Attr.simp`/`Attr.grind`. -/
def declaresSimpOrGrind (cmd : Syntax) : Bool :=
  (cmd.find? fun s =>
    s.isOfKind ``Lean.Parser.Attr.simp || s.isOfKind ``Lean.Parser.Attr.grind ||
    (s.isOfKind ``Lean.Parser.Attr.simple &&
      ((s.getArg 0).getId == `simp || (s.getArg 0).getId == `grind))).isSome

/-- Everything learned about one pure module from a single `Lean.Parser.parseCommand` pass. -/
structure PureSourceFacts where
  violations       : List ViolationKind
  /-- The module itself when its source declares a `@[simp]`/`@[grind]` lemma, else empty. -/
  simpGrindModules : List NonEmptyText

/-- Inspect every top-level command in a pure-library `.lean` source file using Lean's real parser
    (`Lean.Parser.parseCommand`): the closed pure command allowlist, and whether the module declares
    `@[simp]`/`@[grind]` lemmas (needed by `ProofQuality` because `loadExts := false` environments
    carry no simp/grind extension state).
    Terminates structurally on remaining input bytes (zero arbitrary fuel). -/
def extractPureSourceFacts (env : Environment) (modName : NonEmptyText)
    (inputCtx : Lean.Parser.InputContext) (initState : Lean.Parser.ModuleParserState) :
    PureSourceFacts :=
  let pmctx : Lean.Parser.ParserModuleContext := { env := env, options := {} }
  let totalBytes := inputCtx.inputString.utf8ByteSize
  let rec go (st : Lean.Parser.ModuleParserState) (acc : List ViolationKind) (api : Bool) :
      List ViolationKind × Bool :=
    if _hlt : st.pos.byteIdx < totalBytes then
      let (cmd, st', _) := Lean.Parser.parseCommand inputCtx pmctx st {}
      let acc1 :=
        if !isAllowedPureCommandKind cmd.getKind then
          mkViol .evalInPureSource modName.raw
            s!"disallowed command '{cmd.getKind}' in pure module (only pure declarations and scoping allowed)" :: acc
        else acc
      let api1 := api || declaresSimpOrGrind cmd
      if _hprog : st.pos.byteIdx < st'.pos.byteIdx then
        go st' acc1 api1
      else
        if cmd.getKind == ``Lean.Parser.Command.eoi then (acc1, api1)
        else (mkViol .evalInPureSource modName.raw s!"Lean parser stalled at byte {st.pos.byteIdx}" :: acc1, api1)
    else
      (acc, api)
  termination_by totalBytes - st.pos.byteIdx
  decreasing_by omega
  let (viols, api) := go initState [] false
  { violations := viols.reverse, simpGrindModules := if api then [modName] else [] }

/-! ### Section 5: Strict 1-to-1 `/-- Concept: ... -/` Docstring Extraction -/

private def normalizeConceptIdent (s : String) : String :=
  let cs := s.toList.filter fun c =>
    ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z') || ('0' ≤ c && c ≤ '9')
  (String.ofList cs).toLower

private def extractConceptSubject (sentence : String) : Option String :=
  if sentence.startsWith "Every " then
    let rest := (sentence.drop 6).toString.trimAscii.toString
    match rest.splitOn " " with
    | subj :: _ => if subj.isEmpty then none else some subj
    | [] => none
  else
    match sentence.splitOn " " with
    | subj :: _ => if subj.isEmpty then none else some subj
    | [] => none

/-- Extract every `/-- Concept: ... -/` docstring directly from elaborated `Lean.Environment`
    (`Lean.docStringExt.find?`) across pure modules, enforcing:
    1. Non-empty sentence ending with `.`
    2. Subject matches the declaration's normalized name
    3. Strict 1-to-1 uniqueness across all Concept subjects (no two declarations claim the same concept). -/
def extractAndCheckConceptDocstrings (env : Environment) (pureMods : List NonEmptyText) :
    (List (String × String) × List ViolationKind) :=
  let pureSet : Std.HashSet String := pureMods.foldl (fun s m => s.insert m.raw) {}
  let step (acc : List (String × String × String) × List ViolationKind) (nm : Name) (_ : ConstantInfo) :=
    if !isInModuleSet env pureSet nm then acc
    else
      match Lean.docStringExt.find? env nm with
      | none => acc
      | some doc =>
        let lastIdent := match nm with | .str _ s => s | _ => nm.toString
        let declNorm := normalizeConceptIdent lastIdent
        let lines := (doc.splitOn "\n").map (fun l => l.trimAscii.toString)
        lines.foldl (init := acc) fun (found, viols) line =>
          if line.startsWith "Concept:" then
            let sentence := (line.drop "Concept:".length).toString.trimAscii.toString
            if sentence.isEmpty then
              (found, mkViol .invalidConceptDocstring nm.toString "empty `Concept:` docstring" :: viols)
            else if !sentence.endsWith "." then
              (found, mkViol .invalidConceptDocstring nm.toString s!"`Concept:` sentence must end with '.': {sentence}" :: viols)
            else
              match extractConceptSubject sentence with
              | none =>
                (found, mkViol .invalidConceptDocstring nm.toString s!"`Concept:` sentence missing subject: {sentence}" :: viols)
              | some subj =>
                let subjNorm := normalizeConceptIdent subj
                if subjNorm != declNorm then
                  (found, mkViol .invalidConceptDocstring nm.toString
                    s!"`Concept:` subject '{subj}' does not match declaration '{lastIdent}'" :: viols)
                else
                  ((nm.toString, sentence, subjNorm) :: found, viols)
          else (found, viols)
  let (f1, v1) := env.constants.map₁.fold (init := ([], [])) step
  let (f2, v2) := env.constants.map₂.toList.foldl (init := (f1, v1)) fun acc (nm, ci) => step acc nm ci
  let sorted := f2.mergeSort (fun a b => a.1 ≤ b.1)
  let (_, dupViols) := sorted.foldl (init := (({} : Std.HashMap String String), ([] : List ViolationKind)))
    fun (seen, vs) (dn, _, subjNorm) =>
      match seen.get? subjNorm with
      | some firstDecl =>
        (seen, mkViol .invalidConceptDocstring dn
          s!"duplicate `Concept:` subject '{subjNorm}' already bound by '{firstDecl}'" :: vs)
      | none =>
        (seen.insert subjNorm dn, vs)
  (sorted.map (fun (dn, sent, _) => (dn, sent)), v2 ++ dupViols)

end AspergillusV2.TypeDoctrine
