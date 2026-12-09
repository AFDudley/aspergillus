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
       `unsafeBaseIO`, and local `@[implemented_by]`/`@[extern]`/`@[csimp]` as a single structural class;
       `@[csimp]` entries are read from the `.olean` module entries, which `loadExts := false` keeps).
    3. Structural escape-hatch ban across all production libraries & executables: any constant
       whose last name component contains `!` (`head!`, `get!Internal`, `getElem!`, `panic!`, ...)
       or equals `getD`, plus `panic`/`panicCore`/`panicWithPos`/`panicWithPosWithDecl`/
       `outOfBounds`/`List.headD`/`List.getLastD`/`Option.getDM`/`System.FilePath.pathExists`.
    4. Pure source command allowlist via `Lean.Parser.parseCommand` with structural termination on
       remaining bytes: `Command.in` wrappers are allowlisted recursively, an `eoi` before true end
       of file is refused, and a lexical scan (comment/string aware) refuses every `#…` command and
       `run_cmd`/`run_meta`/`run_elab` even where parser error recovery swallowed them.
    5. Decidable structural value-wrapper check in `*.Types.Values` (`private mk` + every carrier
       field referenced by a non-trivial `Prop` invariant field, helper defs unfolded).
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
  cases a <;> cases b <;> first | rfl | (exfalso; revert h; decide)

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
  valuesModulePrefixes  : List NonEmptyText
  violations            : List ViolationKind
  deriving Repr, BEq

/-- Result of pure-core `Lean.Environment` inspection. -/
structure DoctrineReport where
  checkedDeclarations : List NonEmptyText
  checkedTheorems     : List NonEmptyText
  violations          : List ViolationKind
  deriving Repr, BEq

/-! ### Section 1: Closed Build-Graph & Option Verification (Lake-decoded, zero hand-rolled TOML) -/

/-- Split a Lean option name (optionally written as the CLI flag `-Dname`) into its canonical name
    and whether it was addressed through the `weak.` namespace. Lean applies `weak.` options after
    `leanOptions` and does not record them in `.setup.json`, so they must be refused outright. -/
private def splitOptionName (raw : String) : String × Bool :=
  let flagless := if raw.startsWith "-D" then (raw.drop 2).toString else raw
  let segments := flagless.splitOn "."
  let canonical := segments.dropWhile (· == "weak")
  (".".intercalate canonical, canonical.length < segments.length)

/-- The value each strict option must keep (`INV-ARCH-08`). -/
private def strictOptionValue (name : String) : Option String :=
  if name == "autoImplicit" || name == "relaxedAutoImplicit" then some "false"
  else if name == "warningAsError" then some "true"
  else none

/-- Why setting `key := value` weakens the build, if it does. -/
private def weakeningReason (key value : String) : Option String :=
  let (name, weakPrefixed) := splitOptionName key
  match strictOptionValue name with
  | none => none
  | some required =>
    if weakPrefixed then some s!"{name} overridden through the `weak.` namespace (forbidden)"
    else if value != required then some s!"{name} weakened to '{value}' (must be {required})"
    else none

private def checkLeanArgsWeakening (scope : String) (args : List NonEmptyText) : List ViolationKind :=
  args.filterMap fun arg =>
    let (key, value) :=
      match arg.raw.splitOn "=" with
      | k :: v => (k, "=".intercalate v)
      | [] => (arg.raw, "")
    (weakeningReason key value).map fun why =>
      mkViol .weakBuildOption scope s!"forbidden Lean CLI option weakening: {arg.raw} ({why})"

private def checkTargetOptionsWeakening (scope : String) (opts : List DecodedLeanOption) : List ViolationKind :=
  opts.filterMap fun opt =>
    (weakeningReason opt.key.raw opt.value.raw).map fun why =>
      mkViol .weakBuildOption scope s!"leanOptions {opt.key.raw}: {why}"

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
    checkTargetOptionsWeakening "lakefile.toml [package]"
      (snap.pkgLeanOptions.filter fun o => (splitOptionName o.key.raw).2) ++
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
      let sameAsPkg :=
        match snap.packageName with
        | .named pkg =>
          if pkg.raw == td.raw then
            [mkViol .invalidBuildGraph "lakefile.toml"
              s!"testDriver '{td.raw}' cannot name the package's primary executable '{pkg.raw}'"]
          else []
        | .unnamed => []
      let libRootsSet : Std.HashSet String :=
        snap.libs.foldl (init := {}) fun s l => l.roots.foldl (fun s2 r => s2.insert r.raw) s
      let tdExeViols :=
        (snap.exes.filter (fun e => e.name.raw == td.raw)).flatMap fun te =>
          (if te.root.raw == "Main" then
            [mkViol .invalidBuildGraph "lakefile.toml"
              s!"testDriver '{td.raw}' cannot use production entrypoint root 'Main'"]
           else []) ++
          (if libRootsSet.contains te.root.raw then
            [mkViol .invalidBuildGraph "lakefile.toml"
              s!"testDriver '{td.raw}' root '{te.root.raw}' collides with a declared library root"]
           else [])
      missingExe ++ soleExe ++ sameAsPkg ++ tdExeViols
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

/-- Transitive closure of the local (non-stdlib) modules imported by `seeds` in `env`.
    `Environment.header.moduleNames` lists every module after all of its imports (import
    post-order), so a single pass from the last module to the first sees every importer before
    its imports: the closure is exact, with no fuel and no partial result. -/
private def transitiveLocalModules (env : Environment) (seeds : List Name) : NameSet :=
  let initSet := seeds.foldl (fun s n => s.insert n) ({} : NameSet)
  (env.header.moduleNames.zip env.header.moduleData).reverse.foldl (init := initSet) fun visited (mn, data) =>
    if visited.contains mn then
      data.imports.foldl (init := visited) fun v imp =>
        if isStdlibOrCoreModule imp.module then v else v.insert imp.module
    else visited

/-- Order-preserving deduplication of non-empty texts. -/
def dedupNonEmpty (xs : List NonEmptyText) : List NonEmptyText :=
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
  -- Precondition: the caller already ran `checkBuildGraphSnapshot snap` and refused on violations.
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
  let shellAndExeSeeds := ((shellLibs.map (·.modules)).flatten ++ (prodExes.map (·.modules)).flatten).map (fun m => m.raw.toName)
  let domainClosure := transitiveLocalModules env domainSeeds
  let inspClosure := transitiveLocalModules env inspSeeds
  let shellAndExeClosure := transitiveLocalModules env shellAndExeSeeds
  -- Check import boundaries on every module in domainClosure, inspClosure, and shellAndExeClosure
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
  let checkShellImport (modName : Name) (acc : List ViolationKind) : List ViolationKind :=
    if domainClosure.contains modName || inspClosure.contains modName then acc
    else
      match envModuleImports env modName with
      | none => acc
      | some imps =>
        imps.foldl (init := acc) fun a imp =>
          let impStr := imp.toString
          if isTestNamespace impStr then
            mkViol .invalidBuildGraph modName.toString
              s!"production shell/executable module imports test module '{impStr}' (INV-TEST-02)" :: a
          else a
  let importViols :=
    shellAndExeClosure.foldl (fun acc m => checkShellImport m acc)
      (domainClosure.foldl (fun acc m => checkPureImport false m acc)
        (inspClosure.foldl (fun acc m => checkPureImport true m acc) []))
  let nameSetToNE (ns : NameSet) : List NonEmptyText :=
    ns.foldl (init := []) fun acc n =>
      if shellModSet.contains n.toString || exeModSet.contains n.toString then acc
      else match NonEmptyText.parse n.toString with
        | .ok ne => ne :: acc
        | .error _ => acc
  let domainMods := dedupNonEmpty (nameSetToNE domainClosure)
  let inspMods := dedupNonEmpty (nameSetToNE inspClosure)
  let pureMods := dedupNonEmpty (domainMods ++ inspMods)
  let pureModSet : Std.HashSet String := pureMods.foldl (fun s m => s.insert m.raw) {}
  let shellTransitiveMods : List NonEmptyText :=
    shellAndExeClosure.foldl (init := []) fun acc n =>
      let s := n.toString
      if pureModSet.contains s then acc
      else match NonEmptyText.parse s with
        | .ok ne => ne :: acc
        | .error _ => acc
  let shellAndExeMods := dedupNonEmpty
    ((shellLibs.map (·.modules)).flatten ++ (prodExes.map (·.modules)).flatten ++ shellTransitiveMods)
  let authorizedToolMods := shellLibs.foldl (init := []) fun acc l =>
    let candidate := l.name.raw ++ ".ExternalTool"
    match NonEmptyText.parse candidate with
    | .ok ne => ne :: acc
    | .error _ => acc
  let valuesModPrefixes := (domainLibs ++ inspLibs).foldl (init := []) fun acc l =>
    let candidate := l.name.raw ++ ".Types.Values"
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
    valuesModulePrefixes  := dedupNonEmpty valuesModPrefixes
    violations            := importViols }

/-! ### Section 3: Structural Kernel Purity, Escape-Hatch, and Type-Discipline Checks -/

/-- Name of the module that defines `n` in `env`, if it is an imported constant. -/
def moduleNameOf (env : Environment) (n : Name) : Option Name :=
  match env.getModuleIdxFor? n with
  | some idx =>
    if h : idx.toNat < env.header.moduleNames.size then
      some env.header.moduleNames[idx.toNat]
    else none
  | none => none

/-- Fold over every constant of `env` (imported and local) without materialising a list. -/
def foldConstants {β : Type} (env : Environment) (init : β) (f : β → Name → ConstantInfo → β) : β :=
  env.constants.fold f init

private def isInModuleSet (env : Environment) (mods : Std.HashSet String) (n : Name) : Bool :=
  match moduleNameOf env n with
  | some mn => mods.contains mn.toString
  | none => false

private def isValuesWrapperModule (allowedPrefixes : List NonEmptyText) (env : Environment) (n : Name) : Bool :=
  match moduleNameOf env n with
  | some mn =>
    let s := mn.toString
    allowedPrefixes.any fun p => s == p.raw || s.startsWith (p.raw ++ ".")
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
  n == ``ByteArray || n == ``FloatArray || n == ``String.Pos.Raw ||
  n == ``UInt8 || n == ``UInt16 || n == ``UInt32 || n == ``UInt64 || n == ``USize ||
  n == ``Int8 || n == ``Int16 || n == ``Int32 || n == ``Int64 || n == ``ISize

private def isProcessSpawnConst (n : Name) : Bool :=
  let s := n.toString
  s == "IO.Process.output" || s == "IO.Process.spawn" || s == "IO.Process.run" ||
  s.startsWith "IO.Process.Child." || s == "Lean.findSysroot"

/-- Structural escape-hatch / fallback / panic ban across ALL production code:
    - Any constant whose last component contains `!` (`head!`, `get!`, `get!Internal`, `getElem!`,
      `pos!`, `panic!`, `unreachable!`, `assert!`, ...) — one class, not a list of spellings.
    - Any constant whose last component is `getD` (`Option.getD`, `List.getD`, `Array.getD`, ...)
      and its siblings `List.headD`, `List.getLastD`, `Option.getDM`.
    - `panic`, `panicCore`, `panicWithPos`, `panicWithPosWithDecl`, `outOfBounds`,
      `System.FilePath.pathExists`. -/
private def isForbiddenEscapeHatch (n : Name) : Bool :=
  n == ``System.FilePath.pathExists ||
  n == ``panic ||
  n == ``panicCore ||
  n == ``panicWithPos ||
  n == ``panicWithPosWithDecl ||
  n == `outOfBounds ||
  n == `List.headD ||
  n == `List.getLastD ||
  n == `Option.getDM ||
  match n with
  | .str _ last => last.contains '!' || last == "getD"
  | _ => false

/-- Number of constants in `env` (bounds every definition-unfolding chain exactly). -/
private def constantCount (env : Environment) : Nat :=
  env.constants.map₂.foldl (fun n _ _ => n + 1) env.constants.map₁.size

/-- Constants referenced by the type or value of `ci`. -/
private def usedConstants (ci : ConstantInfo) : List Name :=
  ci.getUsedConstantsAsSet.foldl (init := []) fun acc c => c :: acc

/-- Finite pigeonhole bound: any duplicate-free list whose elements all lie in `ys` is no longer
    than `ys`. Used to prove termination of constant unfolding over `Std.HashMap` with zero fuel. -/
private theorem nodup_subset_length_le {α : Type} [DecidableEq α] :
    ∀ (xs ys : List α), xs.Nodup → (∀ x ∈ xs, x ∈ ys) → xs.length ≤ ys.length
  | [], _, _, _ => Nat.zero_le _
  | x :: xs, ys, hnd, hsub => by
    have hx : x ∈ ys := hsub x List.mem_cons_self
    have hnd' : xs.Nodup := (List.nodup_cons.mp hnd).2
    have hnot : x ∉ xs := (List.nodup_cons.mp hnd).1
    have hsub' : ∀ z ∈ xs, z ∈ ys.erase x := fun z hz =>
      (List.mem_erase_of_ne (fun h => hnot (by subst h; exact hz))).mpr (hsub z (List.mem_cons_of_mem _ hz))
    have hle := nodup_subset_length_le xs (ys.erase x) hnd' hsub'
    have herase : (ys.erase x).length + 1 = ys.length := by
      rw [List.length_erase_of_mem hx]
      have : 0 < ys.length := List.length_pos_of_mem hx
      omega
    simp only [List.length_cons]
    omega

/-- Unfolding a fresh constant `nm ∈ m` strictly reduces the remaining unvisited cardinality
    `m.size - unfolded.length`. -/
private theorem unfold_measure_lt {m : Std.HashMap Name ConstantInfo} {unfolded : List Name} {nm : Name}
    (hnd : unfolded.Nodup) (hsub : ∀ n ∈ unfolded, n ∈ m) (hmem : nm ∈ m) (hnot : nm ∉ unfolded) :
    m.size - (nm :: unfolded).length < m.size - unfolded.length := by
  have hnd' : (nm :: unfolded).Nodup := List.nodup_cons.mpr ⟨hnot, hnd⟩
  have hsub' : ∀ n ∈ nm :: unfolded, n ∈ m.keys := fun n hn =>
    Std.HashMap.mem_keys.mpr (match List.mem_cons.mp hn with
      | .inl h => h ▸ hmem
      | .inr h => hsub n h)
  have hle : (nm :: unfolded).length ≤ m.size := by
    have h1 := nodup_subset_length_le (nm :: unfolded) m.keys hnd' hsub'
    rwa [Std.HashMap.length_keys] at h1
  simp only [List.length_cons] at hle ⊢
  omega

/-- Constant table of `env` as a single `Std.HashMap`. For imported environments (`map₂` empty),
    this returns `env.constants.map₁` in `O(1)` time with zero allocation. -/
private def envConstMap (env : Environment) : Std.HashMap Name ConstantInfo :=
  if env.constants.map₂.isEmpty then env.constants.map₁
  else env.constants.map₂.foldl (fun m n c => m.insert n c) env.constants.map₁

/-- Split an application chain into `(head, args)` while keeping a proof that every argument is a
    strict subterm (`sizeOf a < sizeOf expr`). -/
private def splitAppArgs (expr : Expr) : Expr × List { a : Expr // sizeOf a < sizeOf expr } :=
  let rec go (e : Expr) (acc : List { a : Expr // sizeOf a < sizeOf expr })
      (hle : sizeOf e ≤ sizeOf expr) : Expr × List { a : Expr // sizeOf a < sizeOf expr } :=
    match e with
    | .app f a =>
      have : sizeOf f < sizeOf (Expr.app f a) := by simp_wf; omega
      have : sizeOf a < sizeOf (Expr.app f a) := by simp_wf; omega
      go f (⟨a, by omega⟩ :: acc) (by omega)
    | other => (other, acc)
  go expr [] (Nat.le_refl _)

private def stripMData : Expr → Expr
  | .mdata _ inner => stripMData inner
  | e => e

/-- Determine whether `expr` is a `Type`-level sort (`Sort u` with `u ≠ 0`) by unfolding type
    aliases and reducing lambda applications, terminating structurally on `(m.size - |unfolded|, sizeOf expr)`
    with zero fuel and zero `partial`. -/
private def isTypeSortGo (m : Std.HashMap Name ConstantInfo) (unfolded : List Name)
    (hnd : unfolded.Nodup) (hsub : ∀ n ∈ unfolded, n ∈ m) (expr : Expr) : Bool :=
  match expr with
  | .sort .zero => false
  | .sort _ => true
  | .forallE _ _ body _ => isTypeSortGo m unfolded hnd hsub body
  | .lam _ _ body _ => isTypeSortGo m unfolded hnd hsub body
  | .mdata _ inner => isTypeSortGo m unfolded hnd hsub inner
  | .letE _ _ _ body _ => isTypeSortGo m unfolded hnd hsub body
  | .app (.lam _ _ body _) _ => isTypeSortGo m unfolded hnd hsub body
  | .app f _ =>
    match expr.getAppFn with
    | .const nm _ =>
      if hnot : nm ∉ unfolded then
        match hfind : m[nm]? with
        | some (.defnInfo dv) =>
          have hmem : nm ∈ m := (Std.HashMap.getElem?_eq_some_iff.mp hfind).1
          have hnd' : (nm :: unfolded).Nodup := List.nodup_cons.mpr ⟨hnot, hnd⟩
          have hsub' : ∀ n ∈ nm :: unfolded, n ∈ m := fun n hn =>
            match List.mem_cons.mp hn with
            | .inl h => h ▸ hmem
            | .inr h => hsub n h
          isTypeSortGo m (nm :: unfolded) hnd' hsub' (dv.value.beta expr.getAppArgs)
        | _ => false
      else false
    | _ => isTypeSortGo m unfolded hnd hsub f
  | .const nm _ =>
    if hnot : nm ∉ unfolded then
      match hfind : m[nm]? with
      | some (.defnInfo dv) =>
        have hmem : nm ∈ m := (Std.HashMap.getElem?_eq_some_iff.mp hfind).1
        have hnd' : (nm :: unfolded).Nodup := List.nodup_cons.mpr ⟨hnot, hnd⟩
        have hsub' : ∀ n ∈ nm :: unfolded, n ∈ m := fun n hn =>
          match List.mem_cons.mp hn with
          | .inl h => h ▸ hmem
          | .inr h => hsub n h
        isTypeSortGo m (nm :: unfolded) hnd' hsub' dv.value
      | _ => false
    else false
  | _ => false
termination_by (m.size - unfolded.length, sizeOf expr)
decreasing_by
  all_goals simp_wf
  all_goals first
    | exact Prod.Lex.left _ _ (unfold_measure_lt hnd hsub ‹_› ‹_›)
    | exact Prod.Lex.right _ (by omega)

private def isTypeSortMap (m : Std.HashMap Name ConstantInfo) (e : Expr) : Bool :=
  isTypeSortGo m [] List.nodup_nil (fun _ h => nomatch h) e

/-- `dom`, the type of a constructor field, is itself a `Type`-level type (a data field) rather than a
    proposition (an invariant field). `isTypeSortMap` answers a different question (is the expression a
    sort?), so a field type is classified through the result sort of its head constant: `Nat : Type`
    and `Option α : Type` are data, `Eq a b : Prop` and `n > 0 : Prop` are invariants. Pi-types are
    classified by their codomain; heads that are not constants (type variables, projections) count as data. -/
private def isDataFieldType (m : Std.HashMap Name ConstantInfo) : Expr → Bool
  | .mdata _ inner => isDataFieldType m inner
  | .forallE _ _ body _ => isDataFieldType m body
  | e =>
    match e.getAppFn with
    | .const nm _ =>
      match m[nm]? with
      | some ci =>
        let rec stripArgs : Nat → Expr → Expr
          | k + 1, .forallE _ _ b _ => stripArgs k b
          | _, t => t
        isTypeSortMap m (stripArgs e.getAppNumArgs ci.type)
      | none => true
    | _ => true

/-- Outcome of primitive search in a domain type expression (fail-closed on unresolved constants). -/
private inductive PrimSearchResult where
  | clean
  | bannedPrimitive (prim : Name)
  | unresolved      (constName : Name)

/-- Retain arguments whose instantiated parameter domain in `ty` is a `Type`-level sort
    (so value indices like `Fin 5` are skipped while `ite Type c inst Nat Unit` and
    `Bool.casesOn (fun _ => Type) b Unit Nat` inspect their type branches). -/
private def filterTypeArgs {P : Expr → Prop} (m : Std.HashMap Name ConstantInfo) :
    List { a : Expr // P a } → Expr → List { a : Expr // P a }
  | [], _ => []
  | a :: as', ty =>
    match stripMData ty with
    | .forallE _ dom body _ =>
      if isTypeSortMap m dom.headBeta then a :: filterTypeArgs m as' (body.instantiate1 a.val)
      else filterTypeArgs m as' (body.instantiate1 a.val)
    | _ => a :: filterTypeArgs m as' ty

/-- Recursively check a field type expression for banned raw primitives, unfolding type aliases
    (with beta reduction), reducing structure/class projections (e.g. `@HasCarrier.C instHasCarrierNat`),
    and inspecting `Type`-level arguments of applied type constructors (`Fin n` skips `n`; `Vector Nat n`
    and `ite Type c inst Nat Unit` inspect `Nat`). Terminates structurally on `(m.size - |unfolded|, sizeOf expr)`
    with zero fuel, zero `traversalBudgetExceeded`, and zero `partial`. -/
private def findBannedPrimitiveGo (m : Std.HashMap Name ConstantInfo) (unfolded : List Name)
    (hnd : unfolded.Nodup) (hsub : ∀ n ∈ unfolded, n ∈ m) (expr : Expr) : PrimSearchResult :=
  match hExpr : expr with
  | .mdata _ inner => findBannedPrimitiveGo m unfolded hnd hsub inner
  | .letE _ ty val body _ =>
    let valRes :=
      if isTypeSortMap m ty then findBannedPrimitiveGo m unfolded hnd hsub val
      else .clean
    match valRes with
    | .clean => findBannedPrimitiveGo m unfolded hnd hsub body
    | hit => hit
  | .lam _ _ body _ => findBannedPrimitiveGo m unfolded hnd hsub body
  | .forallE _ dom body _ =>
    match findBannedPrimitiveGo m unfolded hnd hsub dom with
    | .clean => findBannedPrimitiveGo m unfolded hnd hsub body
    | hit => hit
  | .proj structName idx s =>
    let (sFn, sArgs) := splitAppArgs s
    match sFn with
    | .const c _ =>
      match hfind : m[c]? with
      | none => .unresolved c
      | some (.ctorInfo cv) =>
        match sArgs[cv.numParams + idx]? with
        | some ⟨fieldArg, hlt⟩ =>
          have : sizeOf fieldArg < sizeOf (Expr.proj structName idx s) := by simp_wf; omega
          findBannedPrimitiveGo m unfolded hnd hsub fieldArg
        | none => .clean
      | some (.defnInfo dv) =>
        if hnot : c ∉ unfolded then
          have hmem : c ∈ m := (Std.HashMap.getElem?_eq_some_iff.mp hfind).1
          have hnd' : (c :: unfolded).Nodup := List.nodup_cons.mpr ⟨hnot, hnd⟩
          have hsub' : ∀ n ∈ c :: unfolded, n ∈ m := fun n hn =>
            match List.mem_cons.mp hn with
            | .inl h => h ▸ hmem
            | .inr h => hsub n h
          let s' := dv.value.beta (sArgs.map (·.val)).toArray
          findBannedPrimitiveGo m (c :: unfolded) hnd' hsub' (.proj structName idx s')
        else .clean
      | some _ => findBannedPrimitiveGo m unfolded hnd hsub s
    | _ => findBannedPrimitiveGo m unfolded hnd hsub s
  | other =>
    let (fn, args) := splitAppArgs other
    match fn with
    | .const nm _ =>
      if isBannedDomainPrimitive nm then
        .bannedPrimitive nm
      else
        match hfind : m[nm]? with
        | none => .unresolved nm
        | some cinfo =>
          let aliasRes : PrimSearchResult :=
            match cinfo with
            | .defnInfo dv =>
              if hnot : nm ∉ unfolded then
                have hmem : nm ∈ m := (Std.HashMap.getElem?_eq_some_iff.mp hfind).1
                have hnd' : (nm :: unfolded).Nodup := List.nodup_cons.mpr ⟨hnot, hnd⟩
                have hsub' : ∀ n ∈ nm :: unfolded, n ∈ m := fun n hn =>
                  match List.mem_cons.mp hn with
                  | .inl h => h ▸ hmem
                  | .inr h => hsub n h
                let reduced := dv.value.beta (args.map (·.val)).toArray
                findBannedPrimitiveGo m (nm :: unfolded) hnd' hsub' reduced
              else .clean
            | _ => .clean
          match aliasRes with
          | .clean =>
            (filterTypeArgs m args cinfo.type).foldl (init := .clean) fun acc ⟨a, hlt⟩ =>
              match acc with
              | .clean => findBannedPrimitiveGo m unfolded hnd hsub a
              | hit => hit
          | hit => hit
    | _ => .clean
termination_by (m.size - unfolded.length, sizeOf expr)
decreasing_by
  all_goals simp_wf
  all_goals first
    | exact Prod.Lex.left _ _ (unfold_measure_lt hnd hsub ‹_› ‹_›)
    | exact Prod.Lex.right _ (by omega)

private def findBannedPrimitive (m : Std.HashMap Name ConstantInfo) (e : Expr) : PrimSearchResult :=
  findBannedPrimitiveGo m [] List.nodup_nil (fun _ h => nomatch h) e

/-! #### Value-wrapper invariants and binder discipline (`INV-ARCH-03`) -/

/-- `e` with every leading `∀` removed. -/
private def stripForalls : Expr → Expr
  | .forallE _ _ b _ => stripForalls b
  | .mdata _ b => stripForalls b
  | e => e

/-- `dom` is a type former (`Sort u`, `α → Sort u`): a type parameter, not a value. -/
private def isTypeFormerDomain (dom : Expr) : Bool :=
  match stripForalls dom with
  | .sort _ => true
  | _ => false

/-- The type's final codomain is `Prop`. -/
private def resultIsProp (ty : Expr) : Bool :=
  match stripForalls ty with
  | .sort .zero => true
  | _ => false

/-- One unfolding step of a non-stdlib `Prop`-valued helper definition applied in `e`. -/
private def unfoldPropHelper? (env : Environment) (e : Expr) : Option Expr :=
  match e.getAppFn with
  | .const c lvls =>
    match env.find? c, moduleNameOf env c with
    | some (.defnInfo dv), some mn =>
      if resultIsProp dv.type && !isStdlibOrCoreModule mn then
        some ((dv.value.instantiateLevelParams dv.levelParams lvls).beta e.getAppArgs)
      else none
    | _, _ => none
  | _ => none

/-- Unfold every local `Prop` helper application in `e`, round by round, to a fixed point. Each
    productive round expands at least one definition, so `rounds = |constants|` is exact. -/
private def unfoldPropHelpers (env : Environment) : Nat → Expr → Expr
  | 0, e => e
  | rounds + 1, e =>
    let e' := e.replace (unfoldPropHelper? env)
    if e'.eqv e then e else unfoldPropHelpers env rounds e'

private def natLiteral? : Expr → Option Nat
  | .mdata _ b => natLiteral? b
  | .lit (.natVal n) => some n
  | e =>
    match e.getAppFn, e.getAppArgs.toList with
    | .const nm _, [_, .lit (.natVal n), _] => if nm == ``OfNat.ofNat then some n else none
    | _, _ => none

/-- `b` is syntactically `a + k` with a positive literal `k`, or `Nat.succ a`. -/
private def isSuccessorOf (a b : Expr) : Bool :=
  match b.getAppFn, b.getAppArgs.toList with
  | .const nm _, [_, _, _, _, x, y] => nm == ``HAdd.hAdd && x.eqv a && (natLiteral? y).any (· ≥ 1)
  | .const nm _, [x] => nm == ``Nat.succ && x.eqv a
  | _, _ => false

/-- Atomic tautology shapes: `a = a`, `a ↔ a`, `a ≤ a`, `0 ≤ n`, `a < a + 1` (and `≥`/`>` mirrors). -/
private def isTautologyShape (e : Expr) : Bool :=
  match e.getAppFn, e.getAppArgs.toList with
  | .const nm _, [_, a, b] => nm == ``Eq && a.eqv b
  | .const nm _, [a, b] => nm == ``Iff && a.eqv b
  | .const nm _, [t, _, a, b] =>
    if nm == ``LE.le then a.eqv b || (t.isConstOf ``Nat && natLiteral? a == some 0) || isSuccessorOf a b
    else if nm == ``GE.ge then a.eqv b || (t.isConstOf ``Nat && natLiteral? b == some 0) || isSuccessorOf b a
    else if nm == ``LT.lt then isSuccessorOf a b
    else if nm == ``GT.gt then isSuccessorOf b a
    else false
  | _, _ => false

/-- The statement negated by `¬ p` or `a ≠ b`. -/
private def negatedStatement? (e : Expr) : Option Expr :=
  match e.getAppFn, e.getAppArgs.toList with
  | .const nm _, [p] => if nm == ``Not then some p else none
  | .const nm lvls, [α, a, b] => if nm == ``Ne then some (mkApp3 (.const ``Eq lvls) α a b) else none
  | _, _ => none

private def isTrueConst : Expr → Bool
  | .mdata _ b => isTrueConst b
  | .const nm _ => nm == ``True
  | _ => false

/-- The proposition carries no information: `True`, an atomic tautology, `P ∧ True`/`True ∧ P`, an
    excluded-middle disjunction, or a `∀`/`∧`/`∨` built only from such parts. Helper definitions must
    already be unfolded (`unfoldPropHelpers`). -/
private def isTrivialProp : Expr → Bool
  | .mdata _ b => isTrivialProp b
  | .forallE _ _ b _ => isTrivialProp b
  | e@(.app (.app (.const nm _) p) q) =>
    if nm == ``And then isTrueConst p || isTrueConst q || (isTrivialProp p && isTrivialProp q)
    else if nm == ``Or then
      isTrivialProp p || isTrivialProp q ||
      (negatedStatement? q).any (·.eqv p) || (negatedStatement? p).any (·.eqv q)
    else isTautologyShape e
  | e => isTrueConst e || isTautologyShape e

/-- Constructor fields in order: `(is a carrier, is a Prop invariant, field type with helper defs
    unfolded)`. A carrier is a data field that is not itself a type. -/
private def valueFieldRoles (env : Environment) (m : Std.HashMap Name ConstantInfo) : Expr → List (Bool × Bool × Expr)
  | .forallE _ dom body _ =>
    let isData := isDataFieldType m dom
    (isData && !isTypeFormerDomain dom, !isData, unfoldPropHelpers env (constantCount env) dom) ::
      valueFieldRoles env m body
  | .mdata _ inner => valueFieldRoles env m inner
  | _ => []

/-- Indices of carrier fields that no non-trivial `Prop` invariant field mentions. -/
private def unreferencedCarriers (fields : List (Bool × Bool × Expr)) : List Nat :=
  let indexed := fields.zipIdx
  (indexed.filter fun ((carrier, _, _), k) =>
    carrier && !(indexed.any fun ((_, invariant, dom), j) =>
      invariant && k < j && !isTrivialProp dom && dom.hasLooseBVar (j - 1 - k))).map (·.2)

private def primitiveViolations (m : Std.HashMap Name ConstantInfo) (indName : Name) (what : String) (dom : Expr) :
    List ViolationKind :=
  match findBannedPrimitive m dom with
  | .clean => []
  | .bannedPrimitive prim =>
    [mkViol .rawPrimitiveInDomainType indName.toString s!"{what} carries raw primitive '{prim}'"]
  | .unresolved nm =>
    [mkViol .unresolvedConstant indName.toString s!"unresolved type constant '{nm}' while checking {what}"]

/-- Value parameters and indices of an inductive (`structure S (n : Nat)`, `inductive S : Nat → Type`)
    are domain data too; type parameters (`α : Type`) stay polymorphic. -/
private def checkTypeBinders (m : Std.HashMap Name ConstantInfo) (indName : Name) : Expr → List ViolationKind
  | .forallE binderName dom body _ =>
    (if !isTypeFormerDomain dom && isDataFieldType m dom then
      primitiveViolations m indName s!"parameter/index '{binderName}' of '{indName}'" dom
     else []) ++ checkTypeBinders m indName body
  | .mdata _ inner => checkTypeBinders m indName inner
  | _ => []

private def checkInductiveTypeDiscipline (env : Environment) (m : Std.HashMap Name ConstantInfo)
    (allowedValuesPrefixes : List NonEmptyText) (indName : Name) (indVal : InductiveVal) :
    List ViolationKind :=
  if isTypeSortMap m indVal.type then
    let inValuesMod := isValuesWrapperModule allowedValuesPrefixes env indName
    let binderViols := if inValuesMod then [] else checkTypeBinders m indName indVal.type
    let checkCtor (ctorName : Name) : List ViolationKind :=
      match m[ctorName]? with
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
          -- Private constructor + every carrier referenced by a non-trivial `Prop` invariant field
          let fields := valueFieldRoles env m fieldExpr
          if fields.any (·.1) && (!Lean.isPrivateName ctorName || !(unreferencedCarriers fields).isEmpty) then
            [mkViol .unvalidatedValueWrapper indName.toString
              s!"value wrapper '{indName}' in <Lib>.Types.Values must use `private mk ::` and give every carrier field a non-trivial `Prop` invariant field that mentions it"]
          else []
        else
          -- Domain type outside declared <Lib>.Types.Values: zero raw primitives in non-Prop fields
          let rec checkFields (idx : Nat) : Expr → List ViolationKind
            | .forallE binderName dom body _ =>
              (if isDataFieldType m dom then
                primitiveViolations m indName s!"field '{binderName}' (#{idx}) of constructor '{ctorName}'" dom
               else []) ++ checkFields (idx + 1) body
            | .mdata _ inner => checkFields idx inner
            | _ => []
          checkFields 0 fieldExpr
    binderViols ++ (indVal.ctors.map checkCtor).flatten
  else []

/-! #### Visit-once constant walks -/

/-- Visit-once multi-source traversal of the constants of `env`. `marked` constants count as already
    visited (their own checks ran elsewhere); `seeds` are visited first. `visit payload cur info`
    returns the violations at `cur` and the constants to descend into. Every constant is visited at
    most once, so `|constants| + |marked| + |seeds| + 1` visits are exact; the final arm cannot be
    reached and fails closed. -/
private def walkConstants {α : Type} (env : Environment) (marked seeds : List (Name × α))
    (visit : α → Name → Option ConstantInfo → List ViolationKind × List Name)
    (exhausted : α → Name → ViolationKind) : List ViolationKind :=
  let fuel := constantCount env + marked.length + seeds.length + 1
  let seen0 := marked.foldl (fun s (n, _) => s.insert n) ({} : Std.HashSet Name)
  let (seen1, queue0) :=
    seeds.foldl (init := (seen0, ([] : List (Name × α)))) fun (s, q) (n, a) =>
      if s.contains n then (s, q) else (s.insert n, (n, a) :: q)
  let rec go (rem : Nat) (seen : Std.HashSet Name) (viols : List ViolationKind) :
      List (Name × α) → List ViolationKind
    | [] => viols
    | (cur, a) :: queue =>
      match rem with
      | 0 => exhausted a cur :: viols
      | r + 1 =>
        let (vs, next) := visit a cur (env.find? cur)
        let (seen', queue') := next.foldl (init := (seen, queue)) fun (s, q) c =>
          if s.contains c then (s, q) else (s.insert c, (c, a) :: q)
        go r seen' (vs ++ viols) queue'
  go fuel seen1 [] queue0

/-- Non-standard axioms and unresolved constants reachable from `roots`, attributed to their root. -/
private def checkReachableAxiomsBatch (env : Environment) (roots : List Name) : List ViolationKind :=
  let visit (root : Name) (cur : Name) (info? : Option ConstantInfo) : List ViolationKind × List Name :=
    match info? with
    | none => ([mkViol .unresolvedConstant root.toString s!"unresolved constant '{cur}' in axiom walk"], [])
    | some (.axiomInfo _) =>
      -- `sorryAx` is reported directly as `sorryInDeclaration`
      if isStandardAxiom cur || cur == ``sorryAx then ([], [])
      else ([mkViol .nonStandardAxiom root.toString s!"depends on non-standard axiom '{cur}'"], [])
    | some ci => ([], usedConstants ci)
  walkConstants env [] (roots.map fun r => (r, r)) visit fun root cur =>
    mkViol .unresolvedConstant root.toString s!"axiom traversal exceeded environment size at '{cur}'"

/-! ### `@[csimp]`: verified-versus-executed divergence -/

/-- The `@[csimp]` entries module `modIdx` stored in its `.olean`. Read from the module entries,
    which are populated under `loadExts := false` (where `CSimp.ext.getState` is empty). -/
private def moduleCsimpEntries (env : Environment) (modIdx : Nat) : List Lean.Compiler.CSimp.Entry :=
  (Lean.Compiler.CSimp.ext.ext.getModuleEntries env modIdx).toList.map fun
    | .global e => e
    | .scoped _ e => e

/-- Every `@[csimp]` entry of `env` paired with the module that declared it. -/
private def allCsimpEntries (env : Environment) : List (Name × Lean.Compiler.CSimp.Entry) :=
  env.header.moduleNames.toList.zipIdx.flatMap fun (mn, idx) =>
    (moduleCsimpEntries env idx).map (mn, ·)

private def isTrustedStdlibModule (mn : Name) : Bool :=
  let r := mn.getRoot
  r == `Init || r == `Std || r == `Lean || r == `Lake

/-- A `@[csimp]` theorem in a checked module makes the compiler swap one definition for another, so
    the executed code is no longer the verified code. Refused in every module of `mods`. -/
private def csimpInModulesViolations (env : Environment) (mods : Std.HashSet String) (kind : String) :
    List ViolationKind :=
  (allCsimpEntries env).filterMap fun (mn, e) =>
    if mods.contains mn.toString then
      some (mkViol .unsafeInPureCore e.thmName.toString
        s!"{kind} module '{mn}' declares `@[csimp]` rewriting '{e.fromDeclName}' to '{e.toDeclName}'")
    else none

/-- Definitions rewritten by a `@[csimp]` theorem of a non-stdlib module. -/
private def untrustedCsimpSources (env : Environment) : Std.HashSet Name :=
  (allCsimpEntries env).foldl (init := {}) fun s (mn, e) =>
    if isTrustedStdlibModule mn then s else s.insert e.fromDeclName

/-- Direct purity checks of one pure declaration: `unsafe`, `@[extern]`, `@[implemented_by]` and
    every directly used escape-hatch / JSON / IO constant. -/
private def directPurityViolations (env : Environment) (root : Name) (info : ConstantInfo) :
    List ViolationKind :=
  let attrViols :=
    (if info.isUnsafe then [mkViol .unsafeInPureCore root.toString "declaration is marked `unsafe`"] else []) ++
    (if Lean.isExtern env root then [mkViol .unsafeInPureCore root.toString "pure declaration uses `@[extern]`"]
     else []) ++
    (match Lean.Compiler.getImplementedBy? env root with
     | some impl => [mkViol .unsafeInPureCore root.toString s!"pure declaration uses `@[implemented_by {impl}]`"]
     | none => [])
  let usedViols := (usedConstants info).flatMap fun c =>
    (if isForbiddenEscapeHatch c then
      [mkViol .forbiddenEscapeHatch root.toString s!"uses forbidden escape hatch / partial / fallback '{c}'"]
     else []) ++
    (if isForbiddenJson c then
      [mkViol .jsonInPureCore root.toString s!"references forbidden JSON constant '{c}'"]
     else []) ++
    (if isForbiddenIOMonadName c || (moduleNameOf env c).any isForbiddenImpureStdlibModule then
      [mkViol .ioInPureCore root.toString s!"reaches impure/IO/debug constant '{c}'"]
     else [])
  attrViols ++ usedViols

/-- Transitive structural purity walk over all pure declarations (each constant visited once):
    fails closed on unresolved constants and reports any transitively reached `unsafe`, foreign
    `@[extern]`/`@[implemented_by]`, `IO`/`Init.Util`/`Init.System`, or `Lean.Json` constant with its
    exact pure root. The payload is `(root, may use Lean compiler modules)`. -/
private def checkTransitivePureSafetyBatch (env : Environment)
    (pureDecls : List (Name × ConstantInfo × Bool)) : List ViolationKind :=
  let directViols := pureDecls.flatMap fun (root, info, _) => directPurityViolations env root info
  let csimpSources := untrustedCsimpSources env
  let marked := pureDecls.map fun (root, _, allowLean) => (root, (root, allowLean))
  let seeds := pureDecls.flatMap fun (root, info, allowLean) =>
    (usedConstants info).map fun c => (c, (root, allowLean))
  let visit (origin : Name × Bool) (cur : Name) (info? : Option ConstantInfo) :
      List ViolationKind × List Name :=
    let (root, allowLean) := origin
    match info? with
    | none => ([mkViol .unresolvedConstant root.toString s!"unresolved constant '{cur}' in Lean.Environment"], [])
    | some ci =>
      let mod? := moduleNameOf env cur
      let inAllowedStd := mod?.any isAllowedPureStdlibModule
      let inAllowedLean := mod?.any fun mn =>
        allowLean &&
        ((isLeanCompilerModule mn && !(mn.toString == "Lake" || mn.toString.startsWith "Lake.")) ||
         mn.toString == "Init.Meta" || mn.toString.startsWith "Init.Meta.")
      let inImpureStd := mod?.any isForbiddenImpureStdlibModule
      let trusted := inAllowedStd || inAllowedLean
      let viols :=
        (if isForbiddenJson cur then
          [mkViol .jsonInPureCore root.toString s!"transitively reaches forbidden JSON constant '{cur}'"]
         else []) ++
        (if isForbiddenIOMonadName cur || inImpureStd then
          [mkViol .ioInPureCore root.toString s!"transitively reaches impure/IO/debug constant '{cur}'"]
         else []) ++
        (if csimpSources.contains cur then
          [mkViol .unsafeInPureCore root.toString s!"reaches '{cur}', which a local `@[csimp]` theorem rewrites"]
         else []) ++
        (if ci.isUnsafe && !trusted then
          [mkViol .unsafeInPureCore root.toString s!"reaches unsafe declaration '{cur}'"]
         else []) ++
        (if !trusted && Lean.isExtern env cur then
          [mkViol .unsafeInPureCore root.toString s!"reaches local/unauthorized @[extern] declaration '{cur}'"]
         else []) ++
        (match Lean.Compiler.getImplementedBy? env cur with
         | some impl =>
           if trusted then []
           else [mkViol .unsafeInPureCore root.toString s!"reaches @[implemented_by {impl}] override on '{cur}'"]
         | none => [])
      (viols, if trusted || inImpureStd then [] else usedConstants ci)
  directViols ++ walkConstants env marked seeds visit fun (root, _) cur =>
    mkViol .unresolvedConstant root.toString s!"purity traversal exceeded environment size at '{cur}'"

/-- Inspect all declarations belonging to pure library modules in `env` in `O(V + E)` time. -/
def checkEnvironment (env : Environment) (domainPureMods : List NonEmptyText)
    (inspectionPureMods : List NonEmptyText) (allowedValuesPrefixes : List NonEmptyText) : DoctrineReport :=
  let constMap := envConstMap env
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
          | .inductInfo indVal => checkInductiveTypeDiscipline env constMap allowedValuesPrefixes nm indVal
          | _ => []
        (decls', thms', (nm, ci, allowLean) :: pureDecls, nm :: axiomRoots, sorryViols ++ axiomViols ++ typeViols ++ viols)
  let (d, t, p, a, v) := foldConstants env ([], [], [], [], []) step
  { checkedDeclarations := d
    checkedTheorems := t
    violations := v ++ csimpInModulesViolations env allPureSet "pure" ++
      checkTransitivePureSafetyBatch env p ++ checkReachableAxiomsBatch env a }

/-- Enforce subprocess confinement (`IO.Process.*`, `Lean.findSysroot`) strictly to authorized
    `*.ExternalTool` modules across all shell libraries and production executables. The check is
    transitive: every non-authorized shell/exe declaration is walked through everything it uses
    (`Lake.*` and `Lean.*` included) and the walk stops only at authorized `*.ExternalTool`
    modules, pure stdlib data modules, and theorems (which cannot run). A local `@[extern]` or
    `@[implemented_by]` in such a module is refused too: it could bind a spawn primitive under
    another name. -/
def checkShellSubprocessConfinement (env : Environment) (shellAndExeMods : List NonEmptyText)
    (authorizedToolMods : List NonEmptyText) : List ViolationKind :=
  let targetSet : Std.HashSet String := shellAndExeMods.foldl (fun s m => s.insert m.raw) {}
  let authSet : Std.HashSet String := authorizedToolMods.foldl (fun s m => s.insert m.raw) {}
  let roots : List Name :=
    foldConstants env [] fun acc nm ci =>
      match ci with
      | .quotInfo _ => acc
      | _ => if isInModuleSet env targetSet nm && !isInModuleSet env authSet nm then nm :: acc else acc
  let ffiViols := roots.filterMap fun nm =>
    if Lean.isExtern env nm || (Lean.Compiler.getImplementedBy? env nm).isSome then
      some (mkViol .unauthorizedSubprocess nm.toString
        "shell/exe module declares a local `@[extern]`/`@[implemented_by]` binding (could bind a subprocess primitive)")
    else none
  let visit (root : Name) (cur : Name) (info? : Option ConstantInfo) : List ViolationKind × List Name :=
    if isInModuleSet env authSet cur then ([], [])
    else if isProcessSpawnConst cur then
      ([mkViol .unauthorizedSubprocess root.toString
          s!"reaches subprocess primitive '{cur}' outside authorized ExternalTool module"], [])
    else
      match info? with
      | none => ([], [])
      | some (.thmInfo _) => ([], [])
      | some ci =>
        if (moduleNameOf env cur).any isAllowedPureStdlibModule then ([], [])
        else ([], usedConstants ci)
  ffiViols ++ walkConstants env [] (roots.map fun r => (r, r)) visit fun root cur =>
    mkViol .unresolvedConstant root.toString s!"subprocess traversal exceeded environment size at '{cur}'"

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
  let (roots, viols) := foldConstants env ([], []) step
  viols ++ csimpInModulesViolations env targetSet "production shell/exe" ++ checkReachableAxiomsBatch env roots

/-! ### Section 4: Pure Source Command Allowlist (Zero Arbitrary Fuel) -/

/-- Closed allowlist of legal pure Lean module/declaration top-level command syntax kinds.
    `Command.in` is deliberately absent: `<cmd> in <cmd>` is inspected structurally
    (`firstDisallowedKind`), so a wrapper can never hide `#eval`, `macro`, `set_option`, ….
    `Command.eoi` is only legitimate at the true end of the file (`checkPureSourceCommands`). -/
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
  k == ``Lean.Parser.Command.moduleDoc ||
  k == ``Lean.Parser.Command.mutual ||
  k == ``Lean.Parser.Command.eoi

/-- First command kind in `stx` outside the allowlist, looking through `<cmd> in <cmd>` wrappers on
    both sides. A `missing` node (parser error recovery) is refused as well. -/
private def firstDisallowedKind : Syntax → Option SyntaxNodeKind
  | .node _ k args =>
    if k == ``Lean.Parser.Command.in then
      args.attach.findSome? fun ⟨a, _⟩ => firstDisallowedKind a
    else if isAllowedPureCommandKind k then none
    else some k
  | .atom .. => none
  | .ident .. => none
  | .missing => some `missing
decreasing_by
  have := Array.sizeOf_lt_of_mem ‹_ ∈ args›
  simp_wf
  omega

/-! #### Lexical scan (comment/string aware) for commands the parser cannot see -/

/-- Where the lexical scanner is relative to comments and literals. `depth` (a separate argument)
    is the block-comment nesting depth or the number of `#` of a raw string. -/
private inductive ScanMode where
  | code
  | lineComment
  | blockComment
  | string
  | rawString
  | charEscape

private def byteIs (bs : ByteArray) (i : Nat) (c : Char) : Bool := bs[i]? == some c.toUInt8

private def isAsciiLetter (b : UInt8) : Bool :=
  ('a'.toUInt8 ≤ b && b ≤ 'z'.toUInt8) || ('A'.toUInt8 ≤ b && b ≤ 'Z'.toUInt8)

private def isWordByte (b : UInt8) : Bool :=
  isAsciiLetter b || ('0'.toUInt8 ≤ b && b ≤ '9'.toUInt8) || b == '_'.toUInt8

/-- Bytes that continue an identifier (so a `#`/keyword right after them is not a token start). -/
private def isIdentByte (b : UInt8) : Bool :=
  isWordByte b || b == '\''.toUInt8 || b == '!'.toUInt8 || b == '?'.toUInt8 || b == '.'.toUInt8 || b ≥ 128

private def prevIsIdent (bs : ByteArray) : Nat → Bool
  | 0 => false
  | k + 1 => (bs[k]?).any isIdentByte

/-- Width of the UTF-8 sequence introduced by lead byte `b`. -/
private def utf8Width (b : UInt8) : Nat :=
  if b < 128 then 1 else if b < 0xE0 then 2 else if b < 0xF0 then 3 else 4

/-- End of the `[A-Za-z0-9_]` run starting at `i`. -/
private def wordEnd (bs : ByteArray) (i : Nat) : Nat :=
  if h : i < bs.size then
    if isWordByte bs[i] then wordEnd bs (i + 1) else i
  else i
termination_by bs.size - i

/-- Number of consecutive `#` bytes from `i`. -/
private def hashRun (bs : ByteArray) (i : Nat) : Nat :=
  if h : i < bs.size then
    if bs[i] == '#'.toUInt8 then hashRun bs (i + 1) + 1 else 0
  else 0
termination_by bs.size - i

private def wordText (bs : ByteArray) (i e : Nat) : String :=
  match String.fromUTF8? (bs.extract i e) with
  | some t => t
  | none => ""

private def isExecutingCommandWord (w : String) : Bool :=
  w == "run_cmd" || w == "run_meta" || w == "run_elab"

/-- Every `#<word>` command token (`#eval`, `#guard`, `#reduce`, `#print`, …) and every
    `run_cmd`/`run_meta`/`run_elab` token outside comments and literals, in source order (reversed
    onto `acc`). `#[`, `#v[` and bit-vector literals `5#8` are terms, not commands. Under
    `loadExts := false` the parser does not know these commands: it raises an error and its
    recovery swallows them, so the parsed command stream cannot be trusted to show them.
    Terminates because every step advances the position (zero fuel). -/
private def scanSource (bs : ByteArray) (i : Nat) (mode : ScanMode) (depth : Nat)
    (acc : List String) : List String :=
  if h : i < bs.size then
    let b := bs[i]
    match mode with
    | .lineComment =>
      if b == '\n'.toUInt8 then scanSource bs (i + 1) .code 0 acc
      else scanSource bs (i + 1) .lineComment 0 acc
    | .blockComment =>
      if byteIs bs i '-' && byteIs bs (i + 1) '/' then
        if depth ≤ 1 then scanSource bs (i + 2) .code 0 acc
        else scanSource bs (i + 2) .blockComment (depth - 1) acc
      else if byteIs bs i '/' && byteIs bs (i + 1) '-' then
        scanSource bs (i + 2) .blockComment (depth + 1) acc
      else scanSource bs (i + 1) .blockComment depth acc
    | .string =>
      if b == '\\'.toUInt8 then scanSource bs (i + 2) .string 0 acc
      else if b == '"'.toUInt8 then scanSource bs (i + 1) .code 0 acc
      else scanSource bs (i + 1) .string 0 acc
    | .rawString =>
      if b == '"'.toUInt8 && (List.range depth).all (fun k => byteIs bs (i + 1 + k) '#') then
        scanSource bs (i + 1 + depth) .code 0 acc
      else scanSource bs (i + 1) .rawString depth acc
    | .charEscape =>
      if b == '\''.toUInt8 then scanSource bs (i + 1) .code 0 acc
      else scanSource bs (i + 1) .charEscape 0 acc
    | .code =>
      if byteIs bs i '-' && byteIs bs (i + 1) '-' then scanSource bs (i + 2) .lineComment 0 acc
      else if byteIs bs i '/' && byteIs bs (i + 1) '-' then scanSource bs (i + 2) .blockComment 1 acc
      else if b == '"'.toUInt8 then scanSource bs (i + 1) .string 0 acc
      else if b == '\''.toUInt8 && !prevIsIdent bs i then
        if byteIs bs (i + 1) '\\' then scanSource bs (i + 3) .charEscape 0 acc
        else
          match bs[i + 1]? with
          | some lead =>
            if byteIs bs (i + 1 + utf8Width lead) '\'' then scanSource bs (i + 2 + utf8Width lead) .code 0 acc
            else scanSource bs (i + 1) .code 0 acc
          | none => scanSource bs (i + 1) .code 0 acc
      else if b == 'r'.toUInt8 && !prevIsIdent bs i &&
          byteIs bs (i + 1 + hashRun bs (i + 1)) '"' then
        scanSource bs (i + 2 + hashRun bs (i + 1)) .rawString (hashRun bs (i + 1)) acc
      else if b == '#'.toUInt8 && !prevIsIdent bs i then
        match bs[i + 1]? with
        | some c =>
          if isAsciiLetter c then
            let e := wordEnd bs (i + 1)
            let w := wordText bs (i + 1) e
            if w == "v" && byteIs bs e '[' then scanSource bs (i + 1) .code 0 acc
            else scanSource bs (i + 1) .code 0 (s!"#{w} (byte {i})" :: acc)
          else scanSource bs (i + 1) .code 0 acc
        | none => scanSource bs (i + 1) .code 0 acc
      else if isAsciiLetter b && !prevIsIdent bs i then
        let w := wordText bs i (wordEnd bs i)
        if isExecutingCommandWord w then scanSource bs (i + 1) .code 0 (s!"{w} (byte {i})" :: acc)
        else scanSource bs (i + 1) .code 0 acc
      else scanSource bs (i + 1) .code 0 acc
  else acc
termination_by bs.size - i

/-- Inspect every top-level command in a pure-library `.lean` source file using Lean's real parser
    (`Lean.Parser.parseCommand`) plus a lexical scan:
    - the closed pure command allowlist, applied through `<cmd> in <cmd>` wrappers on both sides;
    - `#…`, `run_cmd`, `run_meta`, `run_elab` tokens are refused wherever parser recovery put them.
      Under `loadExts := false` the parser knows neither these commands nor any `Init` notation or
      tactic (`=`, `≤`, `by omega`, …), so an `eoi` before the end of the file also arises for
      perfectly legitimate trailing declarations: premature `eoi` is NOT evidence of a hidden
      command, the comment/string-aware lexical scan is.
    Terminates structurally on remaining input bytes (zero arbitrary fuel). -/
def checkPureSourceCommands (env : Environment) (modName : NonEmptyText)
    (inputCtx : Lean.Parser.InputContext) (initState : Lean.Parser.ModuleParserState) :
    List ViolationKind :=
  let pmctx : Lean.Parser.ParserModuleContext := { env := env, options := {} }
  let bytes := inputCtx.inputString.toUTF8
  let totalBytes := bytes.size
  let lexical := (scanSource bytes 0 .code 0 []).reverse.map fun tok =>
    mkViol .evalInPureSource modName.raw
      s!"command token '{tok}' is not allowed in a pure module (evaluation, reduction or elaboration-time execution)"
  let rec go (st : Lean.Parser.ModuleParserState) (acc : List ViolationKind) : List ViolationKind :=
    if _hlt : st.pos.byteIdx < totalBytes then
      let (cmd, st', _) := Lean.Parser.parseCommand inputCtx pmctx st {}
      let found : List ViolationKind :=
        match firstDisallowedKind cmd with
        | some k =>
          [mkViol .evalInPureSource modName.raw
            s!"disallowed command '{k}' in pure module (only pure declarations and scoping allowed)"]
        | none => []
      let acc1 := found ++ acc
      if _hprog : st.pos.byteIdx < st'.pos.byteIdx then
        go st' acc1
      else
        if cmd.getKind == ``Lean.Parser.Command.eoi then acc1
        else mkViol .evalInPureSource modName.raw s!"Lean parser stalled at byte {st.pos.byteIdx}" :: acc1
    else
      acc
  termination_by totalBytes - st.pos.byteIdx
  decreasing_by omega
  (go initState []).reverse ++ lexical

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
  let (f2, v2) := foldConstants env ([], []) step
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

/-! ### Section 6: Kernel replay inputs -/

/-- What the shell needs to replay a repository's own declarations through the kernel:
    every `ConstantInfo` stored in the `.olean` of a module of `localMods`, and the (deduplicated)
    names of the external modules those modules import directly. Imports that are themselves local
    are excluded; the shell imports the external ones into a clean base environment and replays
    the constants against it (`Lean.Kernel.Environment.replay`). -/
def localReplayInputs (env : Environment) (localMods : List NonEmptyText) :
    Std.HashMap Name ConstantInfo × List Name :=
  let localSet : Std.HashSet String := localMods.foldl (fun s m => s.insert m.raw) {}
  let step (acc : Std.HashMap Name ConstantInfo × Std.HashSet Name × List Name) (mn : Name) (md : ModuleData) :=
    if !localSet.contains mn.toString then acc
    else
      let (consts, seen, exts) := acc
      let consts' := (md.constNames.zip md.constants).foldl (fun m (n, c) => m.insert n c) consts
      let (seen', exts') := md.imports.foldl (init := (seen, exts)) fun (s, es) imp =>
        if localSet.contains imp.module.toString || s.contains imp.module then (s, es)
        else (s.insert imp.module, imp.module :: es)
      (consts', seen', exts')
  let (consts, _, exts) :=
    (env.header.moduleNames.zip env.header.moduleData).foldl
      (init := (({} : Std.HashMap Name ConstantInfo), ({} : Std.HashSet Name), ([] : List Name)))
      fun acc (mn, md) => step acc mn md
  (consts, exts.reverse)

end AspergillusV2.TypeDoctrine
