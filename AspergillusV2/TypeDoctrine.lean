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
  orphanLeanFiles : List NonEmptyText := []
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

private def isDecimalNat (s : String) : Bool :=
  !s.isEmpty && s.toList.all Char.isDigit

private def optionAllowlistCheck : List (String × (String → Option String)) := [
  ("autoImplicit", fun v => if v == "false" then none else some s!"autoImplicit weakened to '{v}' (must be false)"),
  ("relaxedAutoImplicit", fun v => if v == "false" then none else some s!"relaxedAutoImplicit weakened to '{v}' (must be false)"),
  ("warningAsError", fun v => if v == "true" then none else some s!"warningAsError weakened to '{v}' (must be true)"),
  ("maxHeartbeats", fun v => if isDecimalNat v then none else some s!"maxHeartbeats must be a decimal natural number (got '{v}')"),
  ("maxRecDepth", fun v => if isDecimalNat v then none else some s!"maxRecDepth must be a decimal natural number (got '{v}')")
]

/-- Closed allowlist of safe Lean options (`INV-ARCH-08`):
    - `autoImplicit = false`, `relaxedAutoImplicit = false`, `warningAsError = true`
    - `pp.*` (pretty-printing display options only)
    - `maxHeartbeats`, `maxRecDepth` (decimal natural numbers)
    Every `weak.*`, `debug.*`, `linter.*`, `warn.*`, and unknown option is refused. -/
def optionRejectionReason (key value : String) : Option String :=
  let (name, weakPrefixed) := splitOptionName key
  if weakPrefixed then
    some s!"{name} overridden through the `weak.` namespace (forbidden)"
  else
    match optionAllowlistCheck.lookup name with
    | some check => check value
    | none =>
      if name.startsWith "pp." then none
      else some s!"option '{name}' is outside the closed safe leanOptions allowlist"

private def checkLeanArgsWeakening (scope : String) (args : List NonEmptyText) : List ViolationKind :=
  args.filterMap fun arg =>
    let raw := arg.raw
    if !raw.startsWith "-D" then
      some (mkViol .weakBuildOption scope
        s!"forbidden Lean CLI flag '{raw}' (only allowlisted `-Dkey=value` options are permitted; `--load-dynlib`/`--plugin`/`--setup` and arbitrary flags are forbidden)")
    else
      match raw.splitOn "=" with
      | k :: v :: rest =>
        let value := "=".intercalate (v :: rest)
        (optionRejectionReason k value).map fun why =>
          mkViol .weakBuildOption scope s!"forbidden Lean CLI option '{raw}' ({why})"
      | _ =>
        some (mkViol .weakBuildOption scope
          s!"malformed Lean CLI `-D` flag '{raw}' (expected `-Dkey=value`)")

private def checkTargetOptionsWeakening (scope : String) (opts : List DecodedLeanOption) : List ViolationKind :=
  opts.filterMap fun opt =>
    (optionRejectionReason opt.key.raw opt.value.raw).map fun why =>
      mkViol .weakBuildOption scope s!"leanOptions {opt.key.raw}: {why}"

private def checkRequiredPkgOption (opts : List DecodedLeanOption) (k expected : String) : List ViolationKind :=
  let matching := opts.filter (fun o => o.key.raw == k)
  match matching with
  | [] => [mkViol .weakBuildOption "lakefile.toml" s!"missing required [leanOptions] {k} = {expected}"]
  | xs =>
    if xs.all (fun o => o.value.raw == expected) then []
    else [mkViol .weakBuildOption "lakefile.toml" s!"[leanOptions] {k} must be {expected}"]

/-- Check all Lake-decoded package and target build options against the closed safe option
    allowlist and structural target invariants. -/
def checkBuildGraphSnapshot (snap : BuildGraphSnapshot) : List ViolationKind :=
  let pkgReq :=
    checkRequiredPkgOption snap.pkgLeanOptions "autoImplicit" "false" ++
    checkRequiredPkgOption snap.pkgLeanOptions "relaxedAutoImplicit" "false" ++
    checkRequiredPkgOption snap.pkgLeanOptions "warningAsError" "true" ++
    checkTargetOptionsWeakening "lakefile.toml [package]" snap.pkgLeanOptions ++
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
          (if !(te.root.raw == "Tests" || te.root.raw.startsWith "Tests.") then
            [mkViol .invalidBuildGraph "lakefile.toml"
              s!"testDriver '{td.raw}' root '{te.root.raw}' must be under the 'Tests.*' namespace"]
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
  let orphanViols := snap.orphanLeanFiles.map fun f =>
    mkViol .invalidBuildGraph f.raw
      "orphan .lean source file does not belong to any declared target or testDriver tree"
  pkgReq ++ libOptViols ++ exeOptViols ++ tdViols ++ roleViols ++ noLibViols ++ orphanViols

/-! ### Section 2: Module Graph Resolution & FCIS Import Enforcement -/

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

/-- Transitive closure of all non-sysroot modules imported by `seeds` in `env`.
    `sysrootModules` comes strictly from verified unshadowed `sysroot/lib/lean` `.olean` provenance
    (never from module-name prefix guessing). `Environment.header.moduleNames` lists every module
    after all of its imports (import post-order), so a single reverse pass is exact with zero fuel. -/
private def transitiveLocalModules (env : Environment) (sysrootModules : Std.HashSet Name)
    (seeds : List Name) : NameSet :=
  let initSet := seeds.foldl (fun s n => s.insert n) ({} : NameSet)
  (env.header.moduleNames.zip env.header.moduleData).reverse.foldl (init := initSet) fun visited (mn, data) =>
    if visited.contains mn then
      data.imports.foldl (init := visited) fun v imp =>
        if sysrootModules.contains imp.module then v else v.insert imp.module
    else visited

/-- Order-preserving deduplication of non-empty texts. -/
def dedupNonEmpty (xs : List NonEmptyText) : List NonEmptyText :=
  (xs.foldl (init := (({} : Std.HashSet String), ([] : List NonEmptyText))) fun (seen, acc) x =>
    if seen.contains x.raw then (seen, acc)
    else (seen.insert x.raw, x :: acc)).2.reverse

/-- Analyze the Lake-decoded build graph against the elaborated `Lean.Environment`:
    - Classifies every library into `domainPureLibs`, `inspectionPureLibs`, or `shellLibs`.
    - Computes the transitive non-sysroot closure of every pure and shell/exe target via
      `env.header.moduleData` and verified `sysrootModules` provenance so modules added via
      `roots`, `globs`, `srcDir`, undeclared local imports, or `Std.*`/`Batteries.*` path
      dependencies can NEVER escape inspection.
    - Enforces `INV-ARCH-01`: no pure module may import any shell module (or `Lake.*`), and no
      domain pure module may import `Lean.*`. -/
def analyzeBuildGraphFromEnv (snap : BuildGraphSnapshot) (env : Environment)
    (sysrootModules : Std.HashSet Name) : BuildGraphReport :=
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
  let domainClosure := transitiveLocalModules env sysrootModules domainSeeds
  let inspClosure := transitiveLocalModules env sysrootModules inspSeeds
  let shellAndExeClosure := transitiveLocalModules env sysrootModules shellAndExeSeeds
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
  s == "IO.RealWorld" ||
  s == "Task" || s.startsWith "Task."

private def isInitUtilModule (modName : Name) : Bool :=
  let s := modName.toString
  s == "Init.Util" || s.startsWith "Init.Util."

private def isForbiddenImpureStdlibModule (modName : Name) : Bool :=
  let s := modName.toString
  isInitUtilModule modName ||
  s == "Init.System" || s.startsWith "Init.System." ||
  s == "Init.Control.EState" || s.startsWith "Init.Control.EState." ||
  s == "Lake" || s.startsWith "Lake."

/-- Pure stdlib data/core modules whose internal `@[extern]` / `@[implemented_by]` implementations
    (such as `Nat.add`, `String.append`, `ByteArray.push`, `Std.HashMap`) are trusted pure primitives.
    Requires verified unshadowed sysroot `.olean` provenance (`sysrootModules.contains modName`) so
    no path dependency can smuggle code under `Std.Data.*` or `Init.Data.*`. -/
private def isAllowedPureStdlibModule (sysrootModules : Std.HashSet Name) (modName : Name) : Bool :=
  let s := modName.toString
  sysrootModules.contains modName &&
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
  n == ``Int || n == ``Char || n == ``Float || n == ``Float32 || n == ``Substring ||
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
      `System.FilePath.pathExists`, `System.FilePath.isDir`. -/
private def isForbiddenEscapeHatch (n : Name) : Bool :=
  n == ``System.FilePath.pathExists ||
  n == ``System.FilePath.isDir ||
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

/-- Lean emits `<f>._unsafe_rec` with `safety = .partial` for every well-founded recursive
    total `def f` (`safety = .safe`). It is a legitimate compiler-generated aux iff its parent
    `<f>` is a `.safe` `.defnInfo` (never when `<f>` is an `.opaqueInfo` from a `partial def`). -/
private def isCompilerSafeRecAux (env : Environment) (nm : Name) : Bool :=
  match nm with
  | .str parent "_unsafe_rec" =>
    match env.find? parent with
    | some (.defnInfo pdv) => pdv.safety == .safe
    | _ => false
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

/-- Local De Bruijn closure stack for reducing `letE` and applied lambdas without duplicating
    subterms or introducing arbitrary fuel. -/
private inductive ValEnv where
  | nil
  | cons (val : Expr) (valEnv : ValEnv) (rest : ValEnv)

/-- Structural weight of `e` under precomputed local-binding weights `ws`. Every `letE` entry,
    `bvar` lookup, `mdata` peel, `proj` field extraction, and application decomposition strictly
    decreases `exprWeight`. -/
private def exprWeight (ws : List Nat) : Expr → Nat
  | .bvar k => 1 + (match ws[k]? with | some w => w | none => 0)
  | .app f a => 1 + exprWeight ws f + exprWeight ws a
  | .lam _ d b _ => 1 + exprWeight ws d + exprWeight (1 :: ws) b
  | .forallE _ d b _ => 1 + exprWeight ws d + exprWeight (1 :: ws) b
  | .letE _ t v b _ =>
    let wv := exprWeight ws v
    1 + exprWeight ws t + wv + exprWeight (wv :: ws) b
  | .mdata _ e => 1 + exprWeight ws e
  | .proj _ _ s => 1 + exprWeight ws s
  | _ => 1

private def ValEnv.weights : ValEnv → List Nat
  | .nil => []
  | .cons v ve rest => exprWeight ve.weights v :: rest.weights

private def ValEnv.lookup? : ValEnv → Nat → Option (Expr × ValEnv)
  | .nil, _ => none
  | .cons v ve _, 0 => some (v, ve)
  | .cons _ _ rest, k + 1 => rest.lookup? k

private theorem ValEnv.lookup?_weight {env : ValEnv} {k : Nat} {v : Expr} {ve : ValEnv}
    (h : env.lookup? k = some (v, ve)) :
    env.weights[k]? = some (exprWeight ve.weights v) := by
  induction env generalizing k with
  | nil => simp [ValEnv.lookup?] at h
  | cons v' ve' rest _ ih_rest =>
    cases k with
    | zero =>
      simp only [ValEnv.lookup?, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl
    | succ k' =>
      simp only [ValEnv.lookup?] at h
      exact ih_rest h

private def mkAppList (fn : Expr) (args : List Expr) : Expr :=
  args.foldl Expr.app fn

private theorem exprWeight_mkAppList_lt {ws : List Nat} {f1 f2 : Expr} (args : List Expr)
    (h : exprWeight ws f1 < exprWeight ws f2) :
    exprWeight ws (mkAppList f1 args) < exprWeight ws (mkAppList f2 args) := by
  induction args generalizing f1 f2 with
  | nil => exact h
  | cons a rest ih =>
    apply ih
    simp only [exprWeight]
    omega

/-- Split an application chain into `(head, args)` while proving `mkAppList head args = expr`
    and that `head` and every argument are strictly bounded in `exprWeight`. -/
private def splitAppArgsWeighted (ws : List Nat) (expr : Expr) :
    { fn : Expr // exprWeight ws fn ≤ exprWeight ws expr } ×
    List { a : Expr // exprWeight ws a < exprWeight ws expr } :=
  let rec go (e : Expr) (acc : List { a : Expr // exprWeight ws a < exprWeight ws expr })
      (hle : exprWeight ws e ≤ exprWeight ws expr) :
      { fn : Expr // exprWeight ws fn ≤ exprWeight ws expr } ×
      List { a : Expr // exprWeight ws a < exprWeight ws expr } :=
    match e with
    | .app f a =>
      have hf : exprWeight ws f < exprWeight ws (.app f a) := by simp [exprWeight]; omega
      have ha : exprWeight ws a < exprWeight ws (.app f a) := by simp [exprWeight]; omega
      go f (⟨a, by omega⟩ :: acc) (by omega)
    | other => (⟨other, hle⟩, acc)
  go expr [] (Nat.le_refl _)

private theorem splitAppArgsWeighted_reconstruct (ws : List Nat) (expr : Expr) :
    let r := splitAppArgsWeighted ws expr
    mkAppList r.1.val (r.2.map (·.val)) = expr := by
  unfold splitAppArgsWeighted
  suffices ∀ (e : Expr) (acc : List { a : Expr // exprWeight ws a < exprWeight ws expr })
      (hle : exprWeight ws e ≤ exprWeight ws expr),
      let r := splitAppArgsWeighted.go ws expr e acc hle
      mkAppList r.1.val (r.2.map (·.val)) = mkAppList e (acc.map (·.val)) by
    exact this expr [] (Nat.le_refl _)
  intro e
  induction e with
  | app f a ihf _ =>
    intro acc hle
    simp only [splitAppArgsWeighted.go]
    exact ihf _ _
  | _ =>
    intro acc hle
    simp [splitAppArgsWeighted.go]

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

/-- Recursively check a field or parameter type expression for banned raw primitives, unfolding
    type aliases (with beta reduction), reducing structure/class projections (both bare and applied
    such as `holder.F Unit` and `Carrier.F ()`), binding `letE` and applied lambdas in a De Bruijn
    closure environment (`let b : Box := ⟨String⟩; b.T`), and inspecting `Type`-level arguments of
    applied type constructors (`Fin n` skips `n`; `Vector Nat n` and `ite Type c inst Nat Unit`
    inspect `Nat`). Terminates structurally on `(m.size - |unfolded|, exprWeight locals.weights expr)`
    with zero fuel and zero `partial`. -/
private def findBannedPrimitiveGo (m : Std.HashMap Name ConstantInfo) (unfolded : List Name)
    (hnd : unfolded.Nodup) (hsub : ∀ n ∈ unfolded, n ∈ m) (locals : ValEnv) (expr : Expr) :
    PrimSearchResult :=
  match hExpr : expr with
  | .bvar k =>
    match hlk : locals.lookup? k with
    | some (v, ve) =>
      have hwt : locals.weights[k]? = some (exprWeight ve.weights v) := ValEnv.lookup?_weight hlk
      have hlt : exprWeight ve.weights v < exprWeight locals.weights (.bvar k) := by
        simp only [exprWeight, hwt]
        omega
      findBannedPrimitiveGo m unfolded hnd hsub ve v
    | none => .clean
  | .mdata _ inner =>
    findBannedPrimitiveGo m unfolded hnd hsub locals inner
  | .letE _ ty val body _ =>
    let valRes :=
      if isTypeSortMap m ty then findBannedPrimitiveGo m unfolded hnd hsub locals val
      else .clean
    match valRes with
    | .clean => findBannedPrimitiveGo m unfolded hnd hsub (.cons val locals locals) body
    | hit => hit
  | .lam _ _ body _ =>
    findBannedPrimitiveGo m unfolded hnd hsub (.cons (.sort .zero) .nil locals) body
  | .forallE _ dom body _ =>
    match findBannedPrimitiveGo m unfolded hnd hsub locals dom with
    | .clean => findBannedPrimitiveGo m unfolded hnd hsub (.cons (.sort .zero) .nil locals) body
    | hit => hit
  | .proj structName idx s =>
    match hS : s with
    | .mdata _ inner =>
      have hlt : exprWeight locals.weights (.proj structName idx inner) <
          exprWeight locals.weights (.proj structName idx s) := by
        rw [hS]; simp [exprWeight]
      findBannedPrimitiveGo m unfolded hnd hsub locals (.proj structName idx inner)
    | .bvar k =>
      match hlk : locals.lookup? k with
      | some (v, ve) =>
        have hwt : locals.weights[k]? = some (exprWeight ve.weights v) := ValEnv.lookup?_weight hlk
        have hlt : exprWeight ve.weights (.proj structName idx v) <
            exprWeight locals.weights (.proj structName idx s) := by
          rw [hS]; simp only [exprWeight, hwt]; omega
        findBannedPrimitiveGo m unfolded hnd hsub ve (.proj structName idx v)
      | none => .clean
    | .letE _ ty val body _ =>
      have hltVal : exprWeight locals.weights val <
          exprWeight locals.weights (.proj structName idx s) := by
        rw [hS]; simp [exprWeight]; omega
      have hltBody : exprWeight (ValEnv.cons val locals locals).weights (.proj structName idx body) <
          exprWeight locals.weights (.proj structName idx s) := by
        rw [hS]; simp [exprWeight, ValEnv.weights]; omega
      let valRes :=
        if isTypeSortMap m ty then findBannedPrimitiveGo m unfolded hnd hsub locals val
        else .clean
      match valRes with
      | .clean => findBannedPrimitiveGo m unfolded hnd hsub (.cons val locals locals) (.proj structName idx body)
      | hit => hit
    | _ =>
      have hltS : exprWeight locals.weights s < exprWeight locals.weights (.proj structName idx s) := by
        simp [exprWeight]
      let (⟨sFn, _⟩, sArgs) := splitAppArgsWeighted locals.weights s
      match sFn with
      | .const c _ =>
        match hfind : m[c]? with
        | none => .unresolved c
        | some (.ctorInfo cv) =>
          match sArgs[cv.numParams + idx]? with
          | some ⟨fieldArg, hlt⟩ =>
            have hltF : exprWeight locals.weights fieldArg < exprWeight locals.weights (.proj structName idx s) := by
              omega
            findBannedPrimitiveGo m unfolded hnd hsub locals fieldArg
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
            findBannedPrimitiveGo m (c :: unfolded) hnd' hsub' locals (.proj structName idx s')
          else .clean
        | some _ => findBannedPrimitiveGo m unfolded hnd hsub locals s
      | _ => findBannedPrimitiveGo m unfolded hnd hsub locals s
  | other =>
    let splitRes := splitAppArgsWeighted locals.weights other
    have hRec : mkAppList splitRes.1.val (splitRes.2.map (·.val)) = other :=
      splitAppArgsWeighted_reconstruct locals.weights other
    let fn := splitRes.1.val
    let args := splitRes.2
    match hFn : fn with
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
                findBannedPrimitiveGo m (nm :: unfolded) hnd' hsub' locals reduced
              else .clean
            | _ => .clean
          match aliasRes with
          | .clean =>
            (filterTypeArgs m args cinfo.type).foldl (init := .clean) fun acc ⟨a, hlt⟩ =>
              match acc with
              | .clean => findBannedPrimitiveGo m unfolded hnd hsub locals a
              | hit => hit
          | hit => hit
    | .mdata _ inner =>
      have hltFn : exprWeight locals.weights inner < exprWeight locals.weights fn := by
        rw [hFn]; simp [exprWeight]
      have hltApp : exprWeight locals.weights (mkAppList inner (args.map (·.val))) <
          exprWeight locals.weights other :=
        calc exprWeight locals.weights (mkAppList inner (args.map (·.val)))
            < exprWeight locals.weights (mkAppList fn (args.map (·.val))) :=
              exprWeight_mkAppList_lt (args.map (·.val)) hltFn
          _ = exprWeight locals.weights other := congrArg (exprWeight locals.weights) hRec
      findBannedPrimitiveGo m unfolded hnd hsub locals (mkAppList inner (args.map (·.val)))
    | .proj structName idx s =>
      let (⟨sFn, _⟩, sArgs) := splitAppArgsWeighted locals.weights s
      match sFn with
      | .const c _ =>
        match hfind : m[c]? with
        | none => .unresolved c
        | some (.ctorInfo cv) =>
          match sArgs[cv.numParams + idx]? with
          | some ⟨fieldArg, hltField⟩ =>
            have hltFn : exprWeight locals.weights fieldArg < exprWeight locals.weights fn := by
              rw [hFn]; simp only [exprWeight]; omega
            have hltApp : exprWeight locals.weights (mkAppList fieldArg (args.map (·.val))) <
                exprWeight locals.weights other :=
              calc exprWeight locals.weights (mkAppList fieldArg (args.map (·.val)))
                  < exprWeight locals.weights (mkAppList fn (args.map (·.val))) :=
                    exprWeight_mkAppList_lt (args.map (·.val)) hltFn
                _ = exprWeight locals.weights other := congrArg (exprWeight locals.weights) hRec
            findBannedPrimitiveGo m unfolded hnd hsub locals (mkAppList fieldArg (args.map (·.val)))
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
            findBannedPrimitiveGo m (c :: unfolded) hnd' hsub' locals
              (mkAppList (.proj structName idx s') (args.map (·.val)))
          else .clean
        | some _ =>
          if hlt : exprWeight locals.weights fn < exprWeight locals.weights other then
            findBannedPrimitiveGo m unfolded hnd hsub locals fn
          else .clean
      | _ =>
        if hlt : exprWeight locals.weights fn < exprWeight locals.weights other then
          findBannedPrimitiveGo m unfolded hnd hsub locals fn
        else .clean
    | .lam _ dom body _ =>
      match args with
      | [] => .clean
      | ⟨a, ha⟩ :: rest =>
        let argRes :=
          if isTypeSortMap m dom then findBannedPrimitiveGo m unfolded hnd hsub locals a
          else .clean
        match argRes with
        | .clean =>
          let nextEnv := ValEnv.cons a locals locals
          let nextExpr := mkAppList body (rest.map (·.val))
          if hlt : exprWeight nextEnv.weights nextExpr < exprWeight locals.weights other then
            findBannedPrimitiveGo m unfolded hnd hsub nextEnv nextExpr
          else if hltFn : exprWeight locals.weights fn < exprWeight locals.weights other then
            findBannedPrimitiveGo m unfolded hnd hsub locals fn
          else .clean
        | hit => hit
    | .letE _ _ _ _ _ =>
      if hlt : exprWeight locals.weights fn < exprWeight locals.weights other then
        findBannedPrimitiveGo m unfolded hnd hsub locals fn
      else .clean
    | .bvar _ =>
      if hlt : exprWeight locals.weights fn < exprWeight locals.weights other then
        findBannedPrimitiveGo m unfolded hnd hsub locals fn
      else .clean
    | _ => .clean
termination_by (m.size - unfolded.length, exprWeight locals.weights expr)
decreasing_by
  all_goals simp_wf
  all_goals first
    | exact Prod.Lex.left _ _ (unfold_measure_lt hnd hsub ‹_› ‹_›)
    | exact Prod.Lex.right _ ‹_›
    | exact Prod.Lex.right _ (by simp_all [exprWeight, ValEnv.weights]; try omega)

private def findBannedPrimitive (m : Std.HashMap Name ConstantInfo) (e : Expr) : PrimSearchResult :=
  findBannedPrimitiveGo m [] List.nodup_nil (fun _ h => nomatch h) .nil e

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

/-- One unfolding step of a non-sysroot `Prop`-valued helper definition applied in `e`. -/
private def unfoldPropHelper? (env : Environment) (sysrootModules : Std.HashSet Name) (e : Expr) :
    Option Expr :=
  match e.getAppFn with
  | .const c lvls =>
    match env.find? c, moduleNameOf env c with
    | some (.defnInfo dv), some mn =>
      if resultIsProp dv.type && !sysrootModules.contains mn then
        some ((dv.value.instantiateLevelParams dv.levelParams lvls).beta e.getAppArgs)
      else none
    | _, _ => none
  | _ => none

/-- Unfold every non-sysroot `Prop` helper application in `e`, round by round, to a fixed point. Each
    productive round expands at least one definition, so `rounds = |constants|` is exact. -/
private def unfoldPropHelpers (env : Environment) (sysrootModules : Std.HashSet Name) :
    Nat → Expr → Expr
  | 0, e => e
  | rounds + 1, e =>
    let e' := e.replace (unfoldPropHelper? env sysrootModules)
    if e'.eqv e then e else unfoldPropHelpers env sysrootModules rounds e'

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

/-- Atomic contradiction shapes: `a ≠ a`, `a < a`, `a > a`, `n < 0` on `Nat`, `a + k ≤ a`. -/
private def isAtomicContradictionShape (e : Expr) : Bool :=
  match e.getAppFn, e.getAppArgs.toList with
  | .const nm _, [_, a, b] => nm == ``Ne && a.eqv b
  | .const nm _, [t, _, a, b] =>
    if nm == ``LT.lt then a.eqv b || (t.isConstOf ``Nat && natLiteral? b == some 0) || isSuccessorOf b a
    else if nm == ``GT.gt then a.eqv b || (t.isConstOf ``Nat && natLiteral? a == some 0) || isSuccessorOf a b
    else if nm == ``LE.le then isSuccessorOf b a
    else if nm == ``GE.ge then isSuccessorOf a b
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

private def isFalseConst : Expr → Bool
  | .mdata _ b => isFalseConst b
  | .const nm _ => nm == ``False
  | _ => false

mutual
  /-- The proposition carries no information: `True`, an atomic tautology, `¬ <contradiction>`
      (such as `¬ (raw ≠ raw)` or `(raw ≠ raw) → False`), `P ∧ True`/`True ∧ P`, an excluded-middle
      disjunction, or a `∀`/`∧`/`∨`/`↔` built only from such parts. Helper definitions must
      already be unfolded (`unfoldPropHelpers`). -/
  private def isTrivialProp : Expr → Bool
    | .mdata _ b => isTrivialProp b
    | .forallE _ dom b _ => isTrivialProp b || isContradictionProp dom
    | .app (.const nm _) p =>
      if nm == ``Not then isContradictionProp p
      else isTautologyShape (.app (.const nm []) p)
    | e@(.app (.app (.const nm _) p) q) =>
      if nm == ``And then isTrueConst p || isTrueConst q || (isTrivialProp p && isTrivialProp q)
      else if nm == ``Or then
        isTrivialProp p || isTrivialProp q ||
        (negatedStatement? q).any (·.eqv p) || (negatedStatement? p).any (·.eqv q)
      else if nm == ``Iff then
        p.eqv q || (isTrivialProp p && isTrivialProp q) || (isContradictionProp p && isContradictionProp q)
      else isTautologyShape e
    | e => isTrueConst e || isTautologyShape e

  /-- The proposition is trivially unsatisfiable (`False`, `a ≠ a`, `a < a`, `¬ <tautology>`, etc.). -/
  private def isContradictionProp : Expr → Bool
    | .mdata _ b => isContradictionProp b
    | .app (.const nm _) p =>
      if nm == ``Not then isTrivialProp p
      else isAtomicContradictionShape (.app (.const nm []) p)
    | e@(.app (.app (.const nm _) p) q) =>
      if nm == ``And then
        isContradictionProp p || isContradictionProp q ||
        (negatedStatement? q).any (·.eqv p) || (negatedStatement? p).any (·.eqv q)
      else if nm == ``Or then
        isContradictionProp p && isContradictionProp q
      else isAtomicContradictionShape e
    | e => isFalseConst e || isAtomicContradictionShape e
end

/-- Constructor fields in order: `(is a carrier, is a Prop invariant, field type with helper defs
    unfolded)`. A carrier is a data field that is not itself a type. -/
private def valueFieldRoles (env : Environment) (sysrootModules : Std.HashSet Name)
    (m : Std.HashMap Name ConstantInfo) : Expr → List (Bool × Bool × Expr)
  | .forallE _ dom body _ =>
    let isData := isDataFieldType m dom
    (isData && !isTypeFormerDomain dom, !isData, unfoldPropHelpers env sysrootModules (constantCount env) dom) ::
      valueFieldRoles env sysrootModules m body
  | .mdata _ inner => valueFieldRoles env sysrootModules m inner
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

private def checkInductiveTypeDiscipline (env : Environment) (sysrootModules : Std.HashSet Name)
    (m : Std.HashMap Name ConstantInfo) (allowedValuesPrefixes : List NonEmptyText)
    (indName : Name) (indVal : InductiveVal) : List ViolationKind :=
  if isTypeSortMap m indVal.type then
    let inValuesMod := isValuesWrapperModule allowedValuesPrefixes env indName
    -- Raw-primitive type parameters/indices are refused EVERYWHERE, including `<Lib>.Types.Values`
    -- (so `structure ParamOnly (raw : String) where` can never smuggle an unvalidated raw carrier).
    let binderViols := checkTypeBinders m indName indVal.type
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
          let fields := valueFieldRoles env sysrootModules m fieldExpr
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

/-- Non-standard axioms, `sorryAx` (direct or inherited through ANY imported non-sysroot module),
    and unresolved constants reachable from `roots`, attributed to their root.
    When `stopAtMods` is non-empty (used for shell/exe non-theorem definitions that legitimately
    call `Lake.*`), recursion stops upon entering a verified sysroot module — except `sorryAx`,
    `Lean.ofReduceBool`, and `Lean.trustCompiler`, which are ALWAYS refused. -/
private def checkReachableAxiomsBatch (env : Environment) (roots : List Name)
    (stopAtMods : Std.HashSet Name := {}) : List ViolationKind :=
  let visit (root : Name) (cur : Name) (info? : Option ConstantInfo) : List ViolationKind × List Name :=
    match info? with
    | none => ([mkViol .unresolvedConstant root.toString s!"unresolved constant '{cur}' in axiom walk"], [])
    | some (.axiomInfo _) =>
      if isStandardAxiom cur then ([], [])
      else if cur == ``sorryAx then
        ([mkViol .sorryInDeclaration root.toString "depends on `sorry` (`sorryAx`)"], [])
      else if cur == `Lean.ofReduceBool || cur == `Lean.trustCompiler then
        ([mkViol .nonStandardAxiom root.toString s!"depends on compiler-trusted axiom '{cur}'"], [])
      else if !stopAtMods.isEmpty && (moduleNameOf env cur).any (stopAtMods.contains ·) then
        ([], [])
      else
        ([mkViol .nonStandardAxiom root.toString s!"depends on non-standard axiom '{cur}'"], [])
    | some ci =>
      if !stopAtMods.isEmpty && (moduleNameOf env cur).any (stopAtMods.contains ·) then
        ([], [])
      else
        ([], usedConstants ci)
  walkConstants env [] (roots.map fun r => (r, r)) visit fun root cur =>
    mkViol .unresolvedConstant root.toString s!"axiom traversal exceeded environment size at '{cur}'"

/-! ### `@[csimp]` and compiler macro/elaborator extensions (`.olean` module entries) -/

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

/-- A `@[csimp]` theorem in a checked module makes the compiler swap one definition for another, so
    the executed code is no longer the verified code. Refused in every module of `mods`. -/
private def csimpInModulesViolations (env : Environment) (mods : Std.HashSet String) (kind : String) :
    List ViolationKind :=
  (allCsimpEntries env).filterMap fun (mn, e) =>
    if mods.contains mn.toString then
      some (mkViol .unsafeInPureCore e.thmName.toString
        s!"{kind} module '{mn}' declares `@[csimp]` rewriting '{e.fromDeclName}' to '{e.toDeclName}'")
    else none

/-- Definitions rewritten by a `@[csimp]` theorem of a non-sysroot module. -/
private def untrustedCsimpSources (env : Environment) (sysrootModules : Std.HashSet Name) :
    Std.HashSet Name :=
  (allCsimpEntries env).foldl (init := {}) fun s (mn, e) =>
    if sysrootModules.contains mn then s else s.insert e.fromDeclName

/-- Module entries of a `KeyedDeclsAttribute` (`@[macro]`, `@[term_elab]`, `@[command_elab]`,
    `@[tactic]`) read directly from `.olean` module entries (populated under `loadExts := false`). -/
private def keyedAttrModuleEntries {γ : Type} (attr : Lean.KeyedDeclsAttribute γ)
    (env : Environment) (modIdx : Nat) : List Lean.KeyedDeclsAttribute.OLeanEntry :=
  (attr.ext.ext.getModuleEntries env modIdx).toList.map fun
    | .global e => e
    | .scoped _ e => e

/-- Refuse any pure or production module that registers compiler macros or elaborators
    (`@[macro]`, `@[term_elab]`, `@[command_elab]`, `@[tactic]`) in its `.olean`. -/
private def compilerExtViolationsInModules (env : Environment) (mods : Std.HashSet String)
    (kind : String) : List ViolationKind :=
  let checkAttr {γ : Type} (label : String) (attr : Lean.KeyedDeclsAttribute γ) : List ViolationKind :=
    env.header.moduleNames.toList.zipIdx.flatMap fun (mn, idx) =>
      if mods.contains mn.toString then
        (keyedAttrModuleEntries attr env idx).map fun e =>
          mkViol .evalInPureSource e.declName.toString
            s!"{kind} module '{mn}' registers compiler {label} extension for syntax '{e.key}'"
      else []
  checkAttr "@[macro]" Lean.Elab.macroAttribute ++
  checkAttr "@[term_elab]" Lean.Elab.Term.termElabAttribute ++
  checkAttr "@[command_elab]" Lean.Elab.Command.commandElabAttribute ++
  checkAttr "@[tactic]" Lean.Elab.Tactic.tacticElabAttribute

/-- Direct purity checks of one pure declaration: `unsafe`, `partial`/`opaque` (`.opaqueInfo` and
    non-safe `.defnInfo`), `@[extern]`, `@[implemented_by]` and every directly used escape-hatch /
    JSON / IO / `Task` constant. -/
private def directPurityViolations (env : Environment) (root : Name) (info : ConstantInfo) :
    List ViolationKind :=
  let attrViols :=
    (if info.isUnsafe then [mkViol .unsafeInPureCore root.toString "declaration is marked `unsafe`"] else []) ++
    (match info with
     | .opaqueInfo _ =>
       [mkViol .unsafeInPureCore root.toString "pure declaration is `partial` or `opaque` (`.opaqueInfo`)"]
     | .defnInfo dv =>
       if dv.safety == .partial && !isCompilerSafeRecAux env root then
         [mkViol .unsafeInPureCore root.toString "pure declaration has `partial` definition safety"]
       else []
     | _ => []) ++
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
      [mkViol .ioInPureCore root.toString s!"reaches impure/IO/Task/debug constant '{c}'"]
     else [])
  attrViols ++ usedViols

/-- Transitive structural purity walk over all pure declarations (each constant visited once):
    fails closed on unresolved constants and reports any transitively reached `unsafe`, `partial`/
    `opaque`, foreign `@[extern]`/`@[implemented_by]`, `IO`/`Task`/`Init.Util`/`Init.System`, or
    `Lean.Json` constant with its exact pure root. Trusting a module requires verified unshadowed
    sysroot `.olean` provenance (`sysrootModules`). -/
private def checkTransitivePureSafetyBatch (env : Environment) (sysrootModules : Std.HashSet Name)
    (pureDecls : List (Name × ConstantInfo × Bool)) : List ViolationKind :=
  let directViols := pureDecls.flatMap fun (root, info, _) => directPurityViolations env root info
  let csimpSources := untrustedCsimpSources env sysrootModules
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
      let inAllowedStd := mod?.any (isAllowedPureStdlibModule sysrootModules)
      let inAllowedLean := mod?.any fun mn =>
        sysrootModules.contains mn && allowLean &&
        ((isLeanCompilerModule mn && !(mn.toString == "Lake" || mn.toString.startsWith "Lake.")) ||
         mn.toString == "Init.Meta" || mn.toString.startsWith "Init.Meta.")
      let inImpureStd := mod?.any isForbiddenImpureStdlibModule
      let trusted := inAllowedStd || inAllowedLean
      let viols :=
        (if isForbiddenJson cur then
          [mkViol .jsonInPureCore root.toString s!"transitively reaches forbidden JSON constant '{cur}'"]
         else []) ++
        (if isForbiddenIOMonadName cur || inImpureStd then
          [mkViol .ioInPureCore root.toString s!"transitively reaches impure/IO/Task/debug constant '{cur}'"]
         else []) ++
        (if csimpSources.contains cur then
          [mkViol .unsafeInPureCore root.toString s!"reaches '{cur}', which a non-sysroot `@[csimp]` theorem rewrites"]
         else []) ++
        (if ci.isUnsafe && !trusted then
          [mkViol .unsafeInPureCore root.toString s!"reaches unsafe declaration '{cur}'"]
         else []) ++
        (if !trusted then
           match ci with
           | .opaqueInfo _ =>
             [mkViol .unsafeInPureCore root.toString s!"reaches partial/opaque declaration '{cur}'"]
           | .defnInfo dv =>
             if dv.safety == .partial && !isCompilerSafeRecAux env cur then
               [mkViol .unsafeInPureCore root.toString s!"reaches partial declaration '{cur}'"]
             else []
           | _ => []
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
def checkEnvironment (env : Environment) (sysrootModules : Std.HashSet Name)
    (domainPureMods : List NonEmptyText) (inspectionPureMods : List NonEmptyText)
    (allowedValuesPrefixes : List NonEmptyText) : DoctrineReport :=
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
        let (thms', axiomViols) :=
          match ci with
          | .thmInfo _ => (nameNE :: thms, [])
          | .axiomInfo _ => (thms, [mkViol .nonStandardAxiom nm.toString "custom `axiom` declared inside pure core"])
          | _ => (thms, [])
        let typeViols :=
          match ci with
          | .inductInfo indVal =>
            checkInductiveTypeDiscipline env sysrootModules constMap allowedValuesPrefixes nm indVal
          | _ => []
        (decls', thms', (nm, ci, allowLean) :: pureDecls, nm :: axiomRoots, axiomViols ++ typeViols ++ viols)
  let (d, t, p, a, v) := foldConstants env ([], [], [], [], []) step
  { checkedDeclarations := d
    checkedTheorems := t
    violations := v ++
      csimpInModulesViolations env allPureSet "pure" ++
      compilerExtViolationsInModules env allPureSet "pure" ++
      checkTransitivePureSafetyBatch env sysrootModules p ++
      checkReachableAxiomsBatch env a }

/-- Enforce subprocess confinement (`IO.Process.*`, `Lean.findSysroot`) strictly to authorized
    `*.ExternalTool` modules across all shell libraries and production executables. The check is
    transitive: every non-authorized shell/exe declaration is walked through everything it uses
    (`Lake.*` and `Lean.*` included) and the walk stops only at authorized `*.ExternalTool`
    modules, verified sysroot pure stdlib modules, and theorems (which cannot run). A local
    `@[extern]` or `@[implemented_by]` in such a module is refused too: it could bind a spawn
    primitive under another name. -/
def checkShellSubprocessConfinement (env : Environment) (sysrootModules : Std.HashSet Name)
    (shellAndExeMods : List NonEmptyText) (authorizedToolMods : List NonEmptyText) :
    List ViolationKind :=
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
        if (moduleNameOf env cur).any (isAllowedPureStdlibModule sysrootModules) then ([], [])
        else ([], usedConstants ci)
  ffiViols ++ walkConstants env [] (roots.map fun r => (r, r)) visit fun root cur =>
    mkViol .unresolvedConstant root.toString s!"subprocess traversal exceeded environment size at '{cur}'"

/-- Enforce production safety (`sorry`, `unsafe`, `partial`/`opaque` outside `@[extern]` in
    authorized `ExternalTool` modules, non-standard axioms, `Init.Util` debug trace escapes,
    compiler extensions, and structural `!`/`getD`/panic/`pathExists`/`isDir` escape hatches)
    across all shell libraries and production executables in `O(V + E)` time. -/
def checkProdSafety (env : Environment) (sysrootModules : Std.HashSet Name)
    (shellAndExeMods : List NonEmptyText) (authorizedToolMods : List NonEmptyText) :
    List ViolationKind :=
  let targetSet : Std.HashSet String := shellAndExeMods.foldl (fun s m => s.insert m.raw) {}
  let authSet : Std.HashSet String := authorizedToolMods.foldl (fun s m => s.insert m.raw) {}
  let step (acc : List Name × List Name × List ViolationKind) (nm : Name) (ci : ConstantInfo) :
      (List Name × List Name × List ViolationKind) :=
    if !isInModuleSet env targetSet nm then acc
    else
      match ci with
      | .quotInfo _ => acc
      | _ =>
        let (thmRoots, defRoots, viols) := acc
        let used := ci.getUsedConstantsAsSet
        let vUnsafe :=
          (if ci.isUnsafe then
            [mkViol .unsafeInPureCore nm.toString "production declaration is marked `unsafe`"]
           else []) ++
          (match ci with
           | .opaqueInfo _ =>
             if Lean.isExtern env nm && isInModuleSet env authSet nm then []
             else [mkViol .unsafeInPureCore nm.toString
               "production shell/exe declaration is `partial` or unauthorized `opaque` (only `@[extern] opaque` in authorized ExternalTool is allowed)"]
           | .defnInfo dv =>
             if dv.safety == .partial && !isCompilerSafeRecAux env nm then
               [mkViol .unsafeInPureCore nm.toString "production shell/exe declaration has `partial` definition safety"]
             else []
           | _ => [])
        let vAxiom :=
          match ci with
          | .axiomInfo _ => [mkViol .nonStandardAxiom nm.toString "custom `axiom` in production shell/exe"]
          | _ => []
        let (thmRoots', defRoots') :=
          match ci with
          | .thmInfo _ => (nm :: thmRoots, defRoots)
          | _ => (thmRoots, nm :: defRoots)
        let vEsc := used.foldl (init := []) fun a c =>
          if isForbiddenEscapeHatch c then
            mkViol .forbiddenEscapeHatch nm.toString s!"uses forbidden escape hatch / partial / fallback '{c}'" :: a
          else if (moduleNameOf env c).any isInitUtilModule then
            mkViol .forbiddenEscapeHatch nm.toString s!"uses forbidden Init.Util debug/escape primitive '{c}'" :: a
          else a
        (thmRoots', defRoots', vUnsafe ++ vAxiom ++ vEsc ++ viols)
  let (thmRoots, defRoots, viols) := foldConstants env ([], [], []) step
  viols ++
    csimpInModulesViolations env targetSet "production shell/exe" ++
    compilerExtViolationsInModules env targetSet "production shell/exe" ++
    checkReachableAxiomsBatch env thmRoots ++
    checkReachableAxiomsBatch env defRoots sysrootModules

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
    is the block-comment nesting depth or the number of `#` of a raw string. `interpStack` tracks
    nested `{...}` brace depths inside active interpolated strings (`s!"..."`, `m!"..."`, etc.)
    so `s!"{'"'}"`, `s!"{"nested"}"`, and nested interpolated strings can NEVER desync the scanner. -/
private inductive ScanMode where
  | code
  | lineComment
  | blockComment
  | string
  | interpString
  | rawString
  | charEscape

private def byteIs (bs : ByteArray) (i : Nat) (c : Char) : Bool := bs[i]? == some c.toUInt8

private def isAsciiLetter (b : UInt8) : Bool :=
  ('a'.toUInt8 ≤ b && b ≤ 'z'.toUInt8) || ('A'.toUInt8 ≤ b && b ≤ 'Z'.toUInt8)

private def isWordByte (b : UInt8) : Bool :=
  isAsciiLetter b || ('0'.toUInt8 ≤ b && b ≤ '9'.toUInt8) || b == '_'.toUInt8

/-- Bytes that continue an identifier (so a keyword right after them is not a token start). -/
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
  w == "run_cmd" || w == "run_meta" || w == "run_elab" || w == "run_tac" ||
  w == "set_option" || w == "macro" || w == "macro_rules" ||
  w == "elab" || w == "elab_rules" || w == "initialize" || w == "builtin_initialize"

/-- Classification of a single leading byte in `.code` mode for `scanSource` (closed sum, avoiding
    raw-scalar `if`/`else if` chains). -/
private inductive CodeByteKind where
  | dash
  | slash
  | backslash
  | lbrace
  | rbrace
  | bang
  | dquote
  | squote
  | rawPrefix
  | hash
  | alpha
  | other

private def codeByteTable : List (UInt8 × CodeByteKind) := [
  ('-'.toUInt8, .dash),
  ('/'.toUInt8, .slash),
  ('\\'.toUInt8, .backslash),
  ('{'.toUInt8, .lbrace),
  ('}'.toUInt8, .rbrace),
  ('!'.toUInt8, .bang),
  ('"'.toUInt8, .dquote),
  ('\''.toUInt8, .squote),
  ('r'.toUInt8, .rawPrefix),
  ('#'.toUInt8, .hash)
]

private def classifyCodeByte (b : UInt8) : CodeByteKind :=
  match codeByteTable.lookup b with
  | some k => k
  | none => if isAsciiLetter b then .alpha else .other

/-- Every `#<word>` command token (`#eval`, `#guard`, `#reduce`, `#print`, … — even immediately
    after an identifier like `Unit.unit#guard`!) and every `run_cmd`/`run_meta`/`run_elab`/
    `run_tac`/`set_option`/`macro`/`elab`/`initialize` token outside comments and literals, in
    source order (reversed onto `acc`). Tracks interpolated-string `{...}` brace depth via
    `interpStack` so `s!"{'"'}"` can never desync the scanner.
    `#[`, `#v[` and bit-vector literals `5#8` are terms, not commands.
    Terminates because every step advances the position (zero fuel). -/
private def scanSource (bs : ByteArray) (i : Nat) (mode : ScanMode) (depth : Nat)
    (interpStack : List Nat) (acc : List String) : List String :=
  if h : i < bs.size then
    let b := bs[i]
    match mode with
    | .lineComment =>
      if b == '\n'.toUInt8 then scanSource bs (i + 1) .code 0 interpStack acc
      else scanSource bs (i + 1) .lineComment 0 interpStack acc
    | .blockComment =>
      if byteIs bs i '-' && byteIs bs (i + 1) '/' then
        if depth ≤ 1 then scanSource bs (i + 2) .code 0 interpStack acc
        else scanSource bs (i + 2) .blockComment (depth - 1) interpStack acc
      else if byteIs bs i '/' && byteIs bs (i + 1) '-' then
        scanSource bs (i + 2) .blockComment (depth + 1) interpStack acc
      else scanSource bs (i + 1) .blockComment depth interpStack acc
    | .string =>
      match classifyCodeByte b with
      | .backslash => scanSource bs (i + 2) .string 0 interpStack acc
      | .dquote => scanSource bs (i + 1) .code 0 interpStack acc
      | _ => scanSource bs (i + 1) .string 0 interpStack acc
    | .interpString =>
      match classifyCodeByte b with
      | .backslash => scanSource bs (i + 2) .interpString 0 interpStack acc
      | .dquote => scanSource bs (i + 1) .code 0 interpStack acc
      | .lbrace => scanSource bs (i + 1) .code 0 (0 :: interpStack) acc
      | _ => scanSource bs (i + 1) .interpString 0 interpStack acc
    | .rawString =>
      if b == '"'.toUInt8 && (List.range depth).all (fun k => byteIs bs (i + 1 + k) '#') then
        scanSource bs (i + 1 + depth) .code 0 interpStack acc
      else scanSource bs (i + 1) .rawString depth interpStack acc
    | .charEscape =>
      if b == '\''.toUInt8 then scanSource bs (i + 1) .code 0 interpStack acc
      else scanSource bs (i + 1) .charEscape 0 interpStack acc
    | .code =>
      match classifyCodeByte b with
      | .dash =>
        if byteIs bs (i + 1) '-' then scanSource bs (i + 2) .lineComment 0 interpStack acc
        else scanSource bs (i + 1) .code 0 interpStack acc
      | .slash =>
        if byteIs bs (i + 1) '-' then scanSource bs (i + 2) .blockComment 1 interpStack acc
        else scanSource bs (i + 1) .code 0 interpStack acc
      | .backslash =>
        scanSource bs (i + 1) .code 0 interpStack acc
      | .lbrace =>
        match interpStack with
        | d :: rest => scanSource bs (i + 1) .code 0 ((d + 1) :: rest) acc
        | [] => scanSource bs (i + 1) .code 0 [] acc
      | .rbrace =>
        match interpStack with
        | 0 :: rest => scanSource bs (i + 1) .interpString 0 rest acc
        | (d + 1) :: rest => scanSource bs (i + 1) .code 0 (d :: rest) acc
        | [] => scanSource bs (i + 1) .code 0 [] acc
      | .bang =>
        if byteIs bs (i + 1) '"' then scanSource bs (i + 2) .interpString 0 interpStack acc
        else scanSource bs (i + 1) .code 0 interpStack acc
      | .dquote =>
        scanSource bs (i + 1) .string 0 interpStack acc
      | .squote =>
        if !prevIsIdent bs i then
          if byteIs bs (i + 1) '\\' then scanSource bs (i + 3) .charEscape 0 interpStack acc
          else
            match bs[i + 1]? with
            | some lead =>
              if byteIs bs (i + 1 + utf8Width lead) '\'' then
                scanSource bs (i + 2 + utf8Width lead) .code 0 interpStack acc
              else scanSource bs (i + 1) .code 0 interpStack acc
            | none => scanSource bs (i + 1) .code 0 interpStack acc
        else scanSource bs (i + 1) .code 0 interpStack acc
      | .rawPrefix =>
        if !prevIsIdent bs i && byteIs bs (i + 1 + hashRun bs (i + 1)) '"' then
          scanSource bs (i + 2 + hashRun bs (i + 1)) .rawString (hashRun bs (i + 1)) interpStack acc
        else if !prevIsIdent bs i then
          let w := wordText bs i (wordEnd bs i)
          if isExecutingCommandWord w then
            scanSource bs (i + 1) .code 0 interpStack (s!"{w} (byte {i})" :: acc)
          else scanSource bs (i + 1) .code 0 interpStack acc
        else scanSource bs (i + 1) .code 0 interpStack acc
      | .hash =>
        match bs[i + 1]? with
        | some c =>
          if isAsciiLetter c then
            let e := wordEnd bs (i + 1)
            let w := wordText bs (i + 1) e
            if w == "v" && byteIs bs e '[' then scanSource bs (i + 1) .code 0 interpStack acc
            else scanSource bs (i + 1) .code 0 interpStack (s!"#{w} (byte {i})" :: acc)
          else scanSource bs (i + 1) .code 0 interpStack acc
        | none => scanSource bs (i + 1) .code 0 interpStack acc
      | .alpha =>
        if !prevIsIdent bs i then
          let w := wordText bs i (wordEnd bs i)
          if isExecutingCommandWord w then
            scanSource bs (i + 1) .code 0 interpStack (s!"{w} (byte {i})" :: acc)
          else scanSource bs (i + 1) .code 0 interpStack acc
        else scanSource bs (i + 1) .code 0 interpStack acc
      | .other =>
        scanSource bs (i + 1) .code 0 interpStack acc
  else acc
termination_by bs.size - i

/-- Inspect every top-level command in a production `.lean` source file (pure, shell, or exe)
    using Lean's real parser (`Lean.Parser.parseCommand`) plus a comment/string/interpolation-aware
    lexical scan:
    - closed production command allowlist applied through `<cmd> in <cmd>` wrappers on both sides
      (for cleanly parsed commands without `loadExts := false` syntax-error recovery distortion);
    - `#…`, `run_cmd`, `run_meta`, `run_elab`, `run_tac`, `set_option`, `macro`, `macro_rules`,
      `elab`, `elab_rules`, `initialize`, and `builtin_initialize` tokens are refused uniformly
      across pure, shell, and exe modules even after `loadExts := false` parser recovery.
    Terminates structurally on remaining input bytes (zero arbitrary fuel). -/
def checkProdSourceCommands (env : Environment) (modName : NonEmptyText)
    (inputCtx : Lean.Parser.InputContext) (initState : Lean.Parser.ModuleParserState) :
    List ViolationKind :=
  let pmctx : Lean.Parser.ParserModuleContext := { env := env, options := {} }
  let bytes := inputCtx.inputString.toUTF8
  let totalBytes := bytes.size
  let lexical := (scanSource bytes 0 .code 0 [] []).reverse.map fun tok =>
    mkViol .evalInPureSource modName.raw
      s!"command token '{tok}' is not allowed in a production module (evaluation, option override, macro/elab, or elaboration-time execution)"
  let rec go (st : Lean.Parser.ModuleParserState) (acc : List ViolationKind) : List ViolationKind :=
    if _hlt : st.pos.byteIdx < totalBytes then
      let (cmd, st', msgs) := Lean.Parser.parseCommand inputCtx pmctx st {}
      let found : List ViolationKind :=
        if msgs.hasErrors || cmd.hasMissing then []
        else
          match firstDisallowedKind cmd with
          | some k =>
            [mkViol .evalInPureSource modName.raw
              s!"disallowed command '{k}' in production module (only declarations and scoping allowed)"]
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

/-- Alias of `checkProdSourceCommands` for pure-module callers. -/
def checkPureSourceCommands (env : Environment) (modName : NonEmptyText)
    (inputCtx : Lean.Parser.InputContext) (initState : Lean.Parser.ModuleParserState) :
    List ViolationKind :=
  checkProdSourceCommands env modName inputCtx initState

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

/-- What the shell needs to replay every non-sysroot declaration through the kernel:
    every `ConstantInfo` stored in the `.olean` of ANY non-sysroot module (including declared
    repo modules, undeclared transitive local modules, `Batteries.*`, and all `[[require]]` deps),
    paired with the deduplicated names of the verified sysroot modules they import directly.
    The shell imports strictly those verified sysroot modules into a clean base environment and
    replays every non-sysroot constant against it (`Lean.Kernel.Environment.replay`). -/
def localReplayInputs (env : Environment) (sysrootModules : Std.HashSet Name)
    (localMods : List NonEmptyText) :
    Std.HashMap Name ConstantInfo × List Name :=
  let localSet : Std.HashSet String := localMods.foldl (fun s m => s.insert m.raw) {}
  let isReplayed (mn : Name) : Bool :=
    !sysrootModules.contains mn || localSet.contains mn.toString
  let step (acc : Std.HashMap Name ConstantInfo × Std.HashSet Name × List Name) (mn : Name) (md : ModuleData) :=
    if !isReplayed mn then acc
    else
      let (consts, seen, exts) := acc
      let consts' := (md.constNames.zip md.constants).foldl (fun m (n, c) => m.insert n c) consts
      let (seen', exts') := md.imports.foldl (init := (seen, exts)) fun (s, es) imp =>
        if isReplayed imp.module || s.contains imp.module then (s, es)
        else (s.insert imp.module, imp.module :: es)
      (consts', seen', exts')
  let (consts, _, exts) :=
    (env.header.moduleNames.zip env.header.moduleData).foldl
      (init := (({} : Std.HashMap Name ConstantInfo), ({} : Std.HashSet Name), ([] : List Name)))
      fun acc (mn, md) => step acc mn md
  (consts, exts.reverse)

end AspergillusV2.TypeDoctrine
