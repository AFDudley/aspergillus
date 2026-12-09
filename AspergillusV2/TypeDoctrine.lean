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
  s.startsWith "IO.Process.Child." || s == "Lean.findSysroot" ||
  s == "Lean.loadDynlib" || s == "Lean.loadPlugin" ||
  s == "Lean.Dynlib" || s.startsWith "Lean.Dynlib."

private def isPartialFixpointConst (n : Name) : Bool :=
  n == `Lean.Order.fix || n == `Lean.Order.fix_eq || n == `Lean.Order.MonoBind

private def isEmptyPluginArray (e : Expr) : Bool :=
  match e with
  | .mdata _ inner => isEmptyPluginArray inner
  | _ =>
    match e.getAppFn, e.getAppArgs.toList with
    | .const nm _, [_, xs] =>
      nm == ``List.toArray && xs.getAppFn.isConstOf ``List.nil
    | .const nm _, [xs] =>
      nm == ``Array.mk && xs.getAppFn.isConstOf ``List.nil
    | .const nm _, _ =>
      nm == ``Array.empty || nm == ``Array.emptyWithCapacity ||
      nm == ``EmptyCollection.emptyCollection
    | _, _ => false

mutual
  /-- True iff every occurrence of `Lean.importModules` in `e` is a direct call supplying a
      syntactically empty `plugins` array (`#[]`), so `Lean.loadPlugin` cannot run through it. -/
  private def allImportModulesCallsArePluginFree : Expr → Bool
    | e@(.app f a) =>
      let headOk :=
        if e.getAppFn.isConstOf ``Lean.importModules then
          match e.getAppArgs[3]? with
          | some pluginsArg => isEmptyPluginArray pluginsArg
          | none => false
        else true
      headOk && allImportModulesSpinePluginFree f && allImportModulesCallsArePluginFree a
    | .const nm _ => nm != ``Lean.importModules
    | .mdata _ inner => allImportModulesCallsArePluginFree inner
    | .lam _ d b _ => allImportModulesCallsArePluginFree d && allImportModulesCallsArePluginFree b
    | .forallE _ d b _ => allImportModulesCallsArePluginFree d && allImportModulesCallsArePluginFree b
    | .letE _ t v b _ =>
      allImportModulesCallsArePluginFree t && allImportModulesCallsArePluginFree v &&
      allImportModulesCallsArePluginFree b
    | .proj _ _ s => allImportModulesCallsArePluginFree s
    | _ => true

  private def allImportModulesSpinePluginFree : Expr → Bool
    | .app f a => allImportModulesSpinePluginFree f && allImportModulesCallsArePluginFree a
    | .mdata _ inner => allImportModulesSpinePluginFree inner
    | .const _ _ => true
    | other => allImportModulesCallsArePluginFree other
end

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

/-- Local De Bruijn closure stack for reducing `letE`, applied lambdas, and type binders
    without duplicating subterms or introducing arbitrary fuel. -/
private inductive ValEnv where
  | nil
  | val    (v : Expr) (ve : ValEnv) (rest : ValEnv)
  | binder (ty : Expr) (te : ValEnv) (rest : ValEnv)

/-- Structural weight of `e` under precomputed local-binding weights `ws`. Every `app`, `proj`,
    `letE` entry, `bvar` lookup, `mdata` peel, and `lam`/`forallE` entry strictly decreases total
    weight. -/
private def exprWeight (ws : List Nat) : Expr → Nat
  | .bvar k => 1 + (match ws[k]? with | some w => w | none => 0)
  | .app f a => 2 + exprWeight ws f + exprWeight ws a
  | .lam _ d b _ => 2 + exprWeight ws d + exprWeight (1 :: ws) b
  | .forallE _ d b _ => 2 + exprWeight ws d + exprWeight (1 :: ws) b
  | .letE _ t v b _ =>
    let wv := exprWeight ws v
    2 + exprWeight ws t + wv + exprWeight (wv :: ws) b
  | .mdata _ e => 1 + exprWeight ws e
  | .proj _ _ s => 2 + exprWeight ws s
  | _ => 1

private def ValEnv.weights : ValEnv → List Nat
  | .nil => []
  | .val v ve rest => exprWeight ve.weights v :: rest.weights
  | .binder _ _ rest => 1 :: rest.weights

private def ValEnv.binderDepth : ValEnv → Nat
  | .nil => 0
  | .val _ _ rest => rest.binderDepth
  | .binder _ _ rest => rest.binderDepth + 1

private inductive ValLookup where
  | boundVal    (v : Expr) (ve : ValEnv)
  | boundBinder (ty : Expr) (te : ValEnv) (tail : ValEnv)
  | freeVar

private def ValEnv.lookup : ValEnv → Nat → ValLookup
  | .nil, _ => .freeVar
  | .val v ve _, 0 => .boundVal v ve
  | .binder ty te rest, 0 => .boundBinder ty te rest
  | .val _ _ rest, k + 1 => rest.lookup k
  | .binder _ _ rest, k + 1 => rest.lookup k

private def ValEnv.freeOffset : ValEnv → Nat → Nat
  | .nil, k => k
  | .val _ _ rest, k + 1 => rest.freeOffset k
  | .binder _ _ rest, k + 1 => rest.freeOffset k
  | _, 0 => 0

private theorem ValEnv.lookup_val_weight {env : ValEnv} {k : Nat} {v : Expr} {ve : ValEnv}
    (h : env.lookup k = .boundVal v ve) :
    env.weights[k]? = some (exprWeight ve.weights v) := by
  induction env generalizing k with
  | nil => simp [ValEnv.lookup] at h
  | val v' ve' rest _ ih_rest =>
    cases k with
    | zero =>
      simp only [ValEnv.lookup, ValLookup.boundVal.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl
    | succ k' =>
      simp only [ValEnv.lookup] at h
      exact ih_rest h
  | binder _ _ rest _ ih_rest =>
    cases k with
    | zero => simp [ValEnv.lookup] at h
    | succ k' =>
      simp only [ValEnv.lookup] at h
      exact ih_rest h

/-- Krivine elimination frame: either an application argument closure or a structure projection
    (`.num structName idx`, carrying zero raw primitives). -/
private inductive ElimFrame where
  | app  (arg : Expr) (argEnv : ValEnv)
  | proj (tag : Name)

private def frameWeight : ElimFrame → Nat
  | .app a ae => 1 + exprWeight ae.weights a
  | .proj _ => 1

private def stackWeight : List ElimFrame → Nat
  | [] => 0
  | f :: rest => frameWeight f + stackWeight rest

private def totalWeight (locals : ValEnv) (expr : Expr) (stack : List ElimFrame) : Nat :=
  exprWeight locals.weights expr + stackWeight stack

private def splitLeadingApps (stack : List ElimFrame) :
    List (Expr × ValEnv) × List ElimFrame :=
  match stack with
  | .app a ae :: rest =>
    let (apps, tail) := splitLeadingApps rest
    ((a, ae) :: apps, tail)
  | other => ([], other)

private def appsWeight : List (Expr × ValEnv) → Nat
  | [] => 0
  | (a, ae) :: rest => 1 + exprWeight ae.weights a + appsWeight rest

private theorem splitLeadingApps_weight (stack : List ElimFrame) :
    appsWeight (splitLeadingApps stack).1 + stackWeight (splitLeadingApps stack).2 = stackWeight stack := by
  induction stack with
  | nil => rfl
  | cons f rest ih =>
    cases f with
    | app a ae =>
      simp only [splitLeadingApps, appsWeight, stackWeight, frameWeight]
      omega
    | proj tag =>
      simp only [splitLeadingApps, appsWeight, stackWeight, frameWeight]
      omega

private theorem mem_appsWeight_lt {apps : List (Expr × ValEnv)} {a : Expr} {ae : ValEnv}
    (h : (a, ae) ∈ apps) : exprWeight ae.weights a < appsWeight apps := by
  induction apps with
  | nil => cases h
  | cons hd tl ih =>
    simp only [appsWeight]
    rcases List.mem_cons.mp h with rfl | htl
    · dsimp only; omega
    · have := ih htl; omega

private def levelIsProp : Level → Bool
  | .zero => true
  | .imax _ v => levelIsProp v
  | .max u v => levelIsProp u && levelIsProp v
  | .mvar _ => false
  | .param _ => false
  | .succ _ => false

/-- Type of field `idx` of a single-constructor structure `structName` (the domain of the
    `(numParams + idx)`-th `forallE` binder of its constructor). -/
private def structFieldType? (m : Std.HashMap Name ConstantInfo) (structName : Name) (idx : Nat) :
    Option Expr :=
  match m[structName]? with
  | some (.inductInfo iv) =>
    match iv.ctors with
    | [ctorName] =>
      match m[ctorName]? with
      | some (.ctorInfo cv) =>
        let rec nthDom : Nat → Expr → Option Expr
          | 0, .forallE _ dom _ _ => some dom
          | k + 1, .forallE _ _ body _ => nthDom k body
          | k, .mdata _ inner => nthDom k inner
          | _, _ => none
        nthDom (cv.numParams + idx) cv.type
      | _ => none
    | _ => none
  | _ => none

/-- Determine whether `(expr, locals)` applied to `stack` reduces to a sort (`Sort u`; when
    `includeProp = false`, strictly `Type`-level sorts `u ≠ 0`; when `includeProp = true`, any
    sort including `Prop`). Instantiates `forallE` and `lam` arguments from `stack`, resolves
    `bvar`/`letE`/`proj` via `ValEnv`, and unfolds `.defnInfo` constants without duplicating work.
    Terminates structurally on `(m.size - |unfolded|, totalWeight locals expr stack)`. -/
private def isSortGo (includeProp : Bool) (m : Std.HashMap Name ConstantInfo) (unfolded : List Name)
    (hnd : unfolded.Nodup) (hsub : ∀ n ∈ unfolded, n ∈ m)
    (locals : ValEnv) (expr : Expr) (stack : List ElimFrame) : Bool :=
  match expr with
  | .sort u => includeProp || !levelIsProp u
  | .mdata _ inner =>
    isSortGo includeProp m unfolded hnd hsub locals inner stack
  | .app f a =>
    isSortGo includeProp m unfolded hnd hsub locals f (.app a locals :: stack)
  | .proj structName idx s =>
    isSortGo includeProp m unfolded hnd hsub locals s (.proj (.num structName idx) :: stack)
  | .letE _ _ val body _ =>
    isSortGo includeProp m unfolded hnd hsub (.val val locals locals) body stack
  | .bvar k =>
    match hlk : locals.lookup k with
    | .boundVal v ve =>
      have hwt : locals.weights[k]? = some (exprWeight ve.weights v) := ValEnv.lookup_val_weight hlk
      have hlt : totalWeight ve v stack < totalWeight locals (.bvar k) stack := by
        simp only [totalWeight, exprWeight, hwt]; omega
      isSortGo includeProp m unfolded hnd hsub ve v stack
    | .boundBinder _ _ _ | .freeVar => false
  | .lam _ dom body _ =>
    match stack with
    | .app a ae :: rest =>
      let nextEnv := ValEnv.val a ae locals
      if hlt : totalWeight nextEnv body rest < totalWeight locals (.lam .anonymous dom body .default) (.app a ae :: rest) then
        isSortGo includeProp m unfolded hnd hsub nextEnv body rest
      else
        isSortGo includeProp m unfolded hnd hsub (.binder dom locals locals) body rest
    | [] =>
      isSortGo includeProp m unfolded hnd hsub (.binder dom locals locals) body []
    | .proj _ :: _ => false
  | .forallE _ dom body _ =>
    match stack with
    | .app a ae :: rest =>
      let nextEnv := ValEnv.val a ae locals
      if hlt : totalWeight nextEnv body rest < totalWeight locals (.forallE .anonymous dom body .default) (.app a ae :: rest) then
        isSortGo includeProp m unfolded hnd hsub nextEnv body rest
      else
        isSortGo includeProp m unfolded hnd hsub (.binder dom locals locals) body rest
    | [] =>
      isSortGo includeProp m unfolded hnd hsub (.binder dom locals locals) body []
    | .proj _ :: _ => false
  | .const nm _ =>
    match hfind : m[nm]? with
    | some (.ctorInfo cv) =>
      let hsw := splitLeadingApps_weight stack
      match hsp : splitLeadingApps stack with
      | (apps, .proj (.num _ idx) :: afterProj) =>
        match hget : apps[cv.numParams + idx]? with
        | some (fa, fe) =>
          have hmem : (fa, fe) ∈ apps := List.mem_of_getElem? hget
          have hfa : exprWeight fe.weights fa < appsWeight apps := mem_appsWeight_lt hmem
          have hlt : totalWeight fe fa afterProj < totalWeight locals (.const nm []) stack := by
            rw [hsp] at hsw
            simp only [totalWeight, exprWeight, stackWeight, frameWeight] at hsw ⊢
            omega
          isSortGo includeProp m unfolded hnd hsub fe fa afterProj
        | none => false
      | _ => false
    | some (.defnInfo dv) =>
      if hnot : nm ∉ unfolded then
        have hmem : nm ∈ m := (Std.HashMap.getElem?_eq_some_iff.mp hfind).1
        have hnd' : (nm :: unfolded).Nodup := List.nodup_cons.mpr ⟨hnot, hnd⟩
        have hsub' : ∀ n ∈ nm :: unfolded, n ∈ m := fun n hn =>
          match List.mem_cons.mp hn with
          | .inl h => h ▸ hmem
          | .inr h => hsub n h
        isSortGo includeProp m (nm :: unfolded) hnd' hsub' .nil dv.value stack
      else false
    | _ => false
  | _ => false
termination_by (m.size - unfolded.length, totalWeight locals expr stack)
decreasing_by
  all_goals simp_wf
  all_goals first
    | exact Prod.Lex.left _ _ (unfold_measure_lt hnd hsub ‹_› ‹_›)
    | exact Prod.Lex.right _ ‹_›
    | exact Prod.Lex.right _ (by simp_all [totalWeight, exprWeight, stackWeight, frameWeight, ValEnv.weights]; try omega)

private def isTypeSortInEnv (m : Std.HashMap Name ConstantInfo) (locals : ValEnv) (e : Expr)
    (stack : List ElimFrame := []) : Bool :=
  isSortGo false m [] List.nodup_nil (fun _ h => nomatch h) locals e stack

private def isTypeSortMap (m : Std.HashMap Name ConstantInfo) (e : Expr) : Bool :=
  isTypeSortInEnv m .nil e []

private def isTypeFormerDomainInEnv (m : Std.HashMap Name ConstantInfo) (locals : ValEnv) (dom : Expr) : Bool :=
  isSortGo true m [] List.nodup_nil (fun _ h => nomatch h) locals dom []

/-- Reduce `(expr, locals)` with `stack` to expose its leading `forallE` binder `(dom, body, bodyEnv)`.
    Used by `filterStackByType` to inspect parameter domains through type aliases and projections. -/
private def whnfForallGo (m : Std.HashMap Name ConstantInfo) (unfolded : List Name)
    (hnd : unfolded.Nodup) (hsub : ∀ n ∈ unfolded, n ∈ m)
    (locals : ValEnv) (expr : Expr) (stack : List ElimFrame) : Option (Expr × Expr × ValEnv) :=
  match expr with
  | .forallE _ dom body _ =>
    match stack with
    | [] => some (dom, body, locals)
    | .app a ae :: rest =>
      let nextEnv := ValEnv.val a ae locals
      if hlt : totalWeight nextEnv body rest < totalWeight locals (.forallE .anonymous dom body .default) (.app a ae :: rest) then
        whnfForallGo m unfolded hnd hsub nextEnv body rest
      else
        whnfForallGo m unfolded hnd hsub (.binder dom locals locals) body rest
    | .proj _ :: _ => none
  | .mdata _ inner => whnfForallGo m unfolded hnd hsub locals inner stack
  | .app f a => whnfForallGo m unfolded hnd hsub locals f (.app a locals :: stack)
  | .proj structName idx s =>
    whnfForallGo m unfolded hnd hsub locals s (.proj (.num structName idx) :: stack)
  | .letE _ _ val body _ =>
    whnfForallGo m unfolded hnd hsub (.val val locals locals) body stack
  | .bvar k =>
    match hlk : locals.lookup k with
    | .boundVal v ve =>
      have hwt : locals.weights[k]? = some (exprWeight ve.weights v) := ValEnv.lookup_val_weight hlk
      have hlt : totalWeight ve v stack < totalWeight locals (.bvar k) stack := by
        simp only [totalWeight, exprWeight, hwt]; omega
      whnfForallGo m unfolded hnd hsub ve v stack
    | .boundBinder _ _ _ | .freeVar => none
  | .lam _ dom body _ =>
    match stack with
    | .app a ae :: rest =>
      let nextEnv := ValEnv.val a ae locals
      if hlt : totalWeight nextEnv body rest < totalWeight locals (.lam .anonymous dom body .default) (.app a ae :: rest) then
        whnfForallGo m unfolded hnd hsub nextEnv body rest
      else
        whnfForallGo m unfolded hnd hsub (.binder dom locals locals) body rest
    | _ => none
  | .const nm _ =>
    match hfind : m[nm]? with
    | some (.ctorInfo cv) =>
      let hsw := splitLeadingApps_weight stack
      match hsp : splitLeadingApps stack with
      | (apps, .proj (.num _ idx) :: afterProj) =>
        match hget : apps[cv.numParams + idx]? with
        | some (fa, fe) =>
          have hmem : (fa, fe) ∈ apps := List.mem_of_getElem? hget
          have hfa : exprWeight fe.weights fa < appsWeight apps := mem_appsWeight_lt hmem
          have hlt : totalWeight fe fa afterProj < totalWeight locals (.const nm []) stack := by
            rw [hsp] at hsw
            simp only [totalWeight, exprWeight, stackWeight, frameWeight] at hsw ⊢
            omega
          whnfForallGo m unfolded hnd hsub fe fa afterProj
        | none => none
      | _ => none
    | some (.defnInfo dv) =>
      if hnot : nm ∉ unfolded then
        have hmem : nm ∈ m := (Std.HashMap.getElem?_eq_some_iff.mp hfind).1
        have hnd' : (nm :: unfolded).Nodup := List.nodup_cons.mpr ⟨hnot, hnd⟩
        have hsub' : ∀ n ∈ nm :: unfolded, n ∈ m := fun n hn =>
          match List.mem_cons.mp hn with
          | .inl h => h ▸ hmem
          | .inr h => hsub n h
        whnfForallGo m (nm :: unfolded) hnd' hsub' .nil dv.value stack
      else none
    | _ => none
  | _ => none
termination_by (m.size - unfolded.length, totalWeight locals expr stack)
decreasing_by
  all_goals simp_wf
  all_goals first
    | exact Prod.Lex.left _ _ (unfold_measure_lt hnd hsub ‹_› ‹_›)
    | exact Prod.Lex.right _ ‹_›
    | exact Prod.Lex.right _ (by simp_all [totalWeight, exprWeight, stackWeight, frameWeight, ValEnv.weights]; try omega)

private def whnfForall? (m : Std.HashMap Name ConstantInfo) (locals : ValEnv) (e : Expr) :
    Option (Expr × Expr × ValEnv) :=
  whnfForallGo m [] List.nodup_nil (fun _ h => nomatch h) locals e []

/-- Determine whether `(expr, locals)` applied to `stack` is a `Type`-level type (a data field)
    rather than a proposition (`Prop`). Instantiates application arguments into polymorphic
    `forallE` binders via `ValEnv`, so `id String` is classified as `Type` (`true`) while
    `Function.const String True raw` is classified as `Prop` (`false`). -/
private def isDataFieldTypeGo (m : Std.HashMap Name ConstantInfo) (unfolded : List Name)
    (hnd : unfolded.Nodup) (hsub : ∀ n ∈ unfolded, n ∈ m)
    (locals : ValEnv) (expr : Expr) (stack : List ElimFrame) : Bool :=
  match expr with
  | .sort _ => true
  | .mdata _ inner => isDataFieldTypeGo m unfolded hnd hsub locals inner stack
  | .app f a => isDataFieldTypeGo m unfolded hnd hsub locals f (.app a locals :: stack)
  | .proj structName idx s =>
    isDataFieldTypeGo m unfolded hnd hsub locals s (.proj (.num structName idx) :: stack)
  | .letE _ _ val body _ =>
    isDataFieldTypeGo m unfolded hnd hsub (.val val locals locals) body stack
  | .forallE _ dom body _ =>
    match stack with
    | [] => isDataFieldTypeGo m unfolded hnd hsub (.binder dom locals locals) body []
    | _ => true
  | .lam _ dom body _ =>
    match stack with
    | .app a ae :: rest =>
      let nextEnv := ValEnv.val a ae locals
      if hlt : totalWeight nextEnv body rest < totalWeight locals (.lam .anonymous dom body .default) (.app a ae :: rest) then
        isDataFieldTypeGo m unfolded hnd hsub nextEnv body rest
      else
        isDataFieldTypeGo m unfolded hnd hsub (.binder dom locals locals) body rest
    | _ => true
  | .bvar k =>
    match hlk : locals.lookup k with
    | .boundVal v ve =>
      have hwt : locals.weights[k]? = some (exprWeight ve.weights v) := ValEnv.lookup_val_weight hlk
      have hlt : totalWeight ve v stack < totalWeight locals (.bvar k) stack := by
        simp only [totalWeight, exprWeight, hwt]; omega
      isDataFieldTypeGo m unfolded hnd hsub ve v stack
    | .boundBinder ty te _ =>
      match splitLeadingApps stack with
      | (_, .proj (.num structName idx) :: afterProj) =>
        match structFieldType? m structName idx with
        | some fty => isTypeSortInEnv m .nil fty afterProj
        | none => true
      | _ => isTypeSortInEnv m te ty stack
    | .freeVar => true
  | .const nm _ =>
    let hsw := splitLeadingApps_weight stack
    match hsp : splitLeadingApps stack with
    | (apps, .proj (.num structName idx) :: afterProj) =>
      match hfind : m[nm]? with
      | some (.ctorInfo cv) =>
        match hget : apps[cv.numParams + idx]? with
        | some (fa, fe) =>
          have hmem : (fa, fe) ∈ apps := List.mem_of_getElem? hget
          have hfa : exprWeight fe.weights fa < appsWeight apps := mem_appsWeight_lt hmem
          have hlt : totalWeight fe fa afterProj < totalWeight locals (.const nm []) stack := by
            rw [hsp] at hsw
            simp only [totalWeight, exprWeight, stackWeight, frameWeight] at hsw ⊢
            omega
          isDataFieldTypeGo m unfolded hnd hsub fe fa afterProj
        | none => true
      | some (.defnInfo dv) =>
        if hnot : nm ∉ unfolded then
          have hmem : nm ∈ m := (Std.HashMap.getElem?_eq_some_iff.mp hfind).1
          have hnd' : (nm :: unfolded).Nodup := List.nodup_cons.mpr ⟨hnot, hnd⟩
          have hsub' : ∀ n ∈ nm :: unfolded, n ∈ m := fun n hn =>
            match List.mem_cons.mp hn with
            | .inl h => h ▸ hmem
            | .inr h => hsub n h
          isDataFieldTypeGo m (nm :: unfolded) hnd' hsub' .nil dv.value stack
        else true
      | _ =>
        match structFieldType? m structName idx with
        | some fty => isTypeSortInEnv m .nil fty afterProj
        | none => true
    | (_, _) =>
      match m[nm]? with
      | some ci => isTypeSortInEnv m .nil ci.type stack
      | none => true
  | _ => true
termination_by (m.size - unfolded.length, totalWeight locals expr stack)
decreasing_by
  all_goals simp_wf
  all_goals first
    | exact Prod.Lex.left _ _ (unfold_measure_lt hnd hsub ‹_› ‹_›)
    | exact Prod.Lex.right _ ‹_›
    | exact Prod.Lex.right _ (by simp_all [totalWeight, exprWeight, stackWeight, frameWeight, ValEnv.weights]; try omega)

private def isDataFieldTypeInEnv (m : Std.HashMap Name ConstantInfo) (locals : ValEnv) (e : Expr) : Bool :=
  isDataFieldTypeGo m [] List.nodup_nil (fun _ h => nomatch h) locals e []

private def isDataFieldType (m : Std.HashMap Name ConstantInfo) (e : Expr) : Bool :=
  isDataFieldTypeInEnv m .nil e

/-- Outcome of primitive search in a domain type expression (fail-closed on unresolved constants). -/
private inductive PrimSearchResult where
  | clean
  | bannedPrimitive (prim : Name)
  | unresolved      (constName : Name)

/-- Retain `.app` arguments from `stack` whose instantiated parameter domain in `(ty, tyEnv)` is a
    `Type`-level sort (skipping value indices like `Fin 5` while keeping `Type`-level arguments of
    `Vector Nat n`, `EvilHK id`, `F String`, `h.F String`, `ite`, and `casesOn`). -/
private def filterStackByType (m : Std.HashMap Name ConstantInfo) :
    List ElimFrame → Expr → ValEnv → List (Expr × ValEnv)
  | [], _, _ => []
  | .app a ae :: rest, ty, tyEnv =>
    match whnfForall? m tyEnv ty with
    | some (dom, body, bodyEnv) =>
      let restKeep := filterStackByType m rest body (.val a ae bodyEnv)
      if isTypeSortInEnv m bodyEnv dom then (a, ae) :: restKeep else restKeep
    | none =>
      let restKeep := filterStackByType m rest ty tyEnv
      if isTypeSortInEnv m ae a then (a, ae) :: restKeep else restKeep
  | .proj tag :: rest, _, _ =>
    match tag with
    | .num structName idx =>
      match structFieldType? m structName idx with
      | some fty => filterStackByType m rest fty .nil
      | none => []
    | _ => []

private theorem mem_filterStackByType_lt {m : Std.HashMap Name ConstantInfo}
    {stack : List ElimFrame} {ty : Expr} {tyEnv : ValEnv} {a : Expr} {ae : ValEnv}
    (h : (a, ae) ∈ filterStackByType m stack ty tyEnv) :
    exprWeight ae.weights a < stackWeight stack := by
  induction stack generalizing ty tyEnv with
  | nil => simp [filterStackByType] at h
  | cons f rest ih =>
    cases f with
    | app a' ae' =>
      simp only [filterStackByType, stackWeight, frameWeight] at h ⊢
      split at h
      · split at h
        · rcases List.mem_cons.mp h with heq | htl
          · cases heq; omega
          · have := ih htl; omega
        · have := ih h; omega
      · split at h
        · rcases List.mem_cons.mp h with heq | htl
          · cases heq; omega
          · have := ih htl; omega
        · have := ih h; omega
    | proj tag =>
      simp only [filterStackByType, stackWeight, frameWeight] at h ⊢
      cases tag with
      | num sn idx =>
        cases hsf : structFieldType? m sn idx with
        | some fty =>
          simp only [hsf] at h
          have := ih h; omega
        | none =>
          simp only [hsf] at h
          cases h
      | _ => cases h

/-- Recursively check a field or parameter type expression for banned raw primitives using a
    Krivine elimination stack `stack : List ElimFrame` so `.app`, `.proj`, `.bvar`, `.letE`,
    `.lam`, `.const`, and `.mdata` NEVER drop arguments or projections. Terminates structurally
    on `(m.size - |unfolded|, totalWeight locals expr stack)` with zero fuel and zero `partial`. -/
private def findBannedPrimitiveGo (m : Std.HashMap Name ConstantInfo) (unfolded : List Name)
    (hnd : unfolded.Nodup) (hsub : ∀ n ∈ unfolded, n ∈ m)
    (locals : ValEnv) (expr : Expr) (stack : List ElimFrame) :
    PrimSearchResult :=
  let checkFiltered (items : List (Expr × ValEnv))
      (hltAll : ∀ p ∈ items, exprWeight p.2.weights p.1 < totalWeight locals expr stack) :
      PrimSearchResult :=
    items.attach.foldl (init := .clean) fun acc ⟨(a, ae), hmem⟩ =>
      match acc with
      | .clean =>
        have hlt : totalWeight ae a [] < totalWeight locals expr stack := by
          have h1 := hltAll (a, ae) hmem
          dsimp only at h1
          simp only [totalWeight, stackWeight] at h1 ⊢
          omega
        findBannedPrimitiveGo m unfolded hnd hsub ae a []
      | hit => hit
  match hExpr : expr with
  | .mdata _ inner =>
    findBannedPrimitiveGo m unfolded hnd hsub locals inner stack
  | .app f a =>
    findBannedPrimitiveGo m unfolded hnd hsub locals f (.app a locals :: stack)
  | .proj structName idx s =>
    findBannedPrimitiveGo m unfolded hnd hsub locals s (.proj (.num structName idx) :: stack)
  | .letE _ ty val body _ =>
    let valRes :=
      if isTypeSortInEnv m locals ty then findBannedPrimitiveGo m unfolded hnd hsub locals val []
      else .clean
    match valRes with
    | .clean => findBannedPrimitiveGo m unfolded hnd hsub (.val val locals locals) body stack
    | hit => hit
  | .bvar k =>
    match hlk : locals.lookup k with
    | .boundVal v ve =>
      have hwt : locals.weights[k]? = some (exprWeight ve.weights v) := ValEnv.lookup_val_weight hlk
      have hlt : totalWeight ve v stack < totalWeight locals (.bvar k) stack := by
        simp only [totalWeight, exprWeight, hwt]; omega
      findBannedPrimitiveGo m unfolded hnd hsub ve v stack
    | .boundBinder ty te _ =>
      let kept := filterStackByType m stack ty te
      checkFiltered kept fun ⟨a, ae⟩ hmem => by
        have hlt := mem_filterStackByType_lt hmem
        simp only [totalWeight, hExpr, exprWeight]
        omega
    | .freeVar => .clean
  | .lam _ dom body _ =>
    match stack with
    | [] =>
      findBannedPrimitiveGo m unfolded hnd hsub (.binder dom locals locals) body []
    | .app a ae :: rest =>
      let argRes :=
        if isTypeSortInEnv m locals dom then findBannedPrimitiveGo m unfolded hnd hsub ae a []
        else .clean
      match argRes with
      | .clean =>
        let nextEnv := ValEnv.val a ae locals
        if hlt : totalWeight nextEnv body rest < totalWeight locals (.lam .anonymous dom body .default) (.app a ae :: rest) then
          findBannedPrimitiveGo m unfolded hnd hsub nextEnv body rest
        else
          match findBannedPrimitiveGo m unfolded hnd hsub ae a [] with
          | .clean => findBannedPrimitiveGo m unfolded hnd hsub (.binder dom locals locals) body rest
          | hit => hit
      | hit => hit
    | .proj _ :: _ => .clean
  | .forallE _ dom body _ =>
    match findBannedPrimitiveGo m unfolded hnd hsub locals dom [] with
    | .clean => findBannedPrimitiveGo m unfolded hnd hsub (.binder dom locals locals) body []
    | hit => hit
  | .const nm _ =>
    if isBannedDomainPrimitive nm then
      .bannedPrimitive nm
    else
      match hfind : m[nm]? with
      | none => .unresolved nm
      | some (.ctorInfo cv) =>
        let hsw := splitLeadingApps_weight stack
        match hsp : splitLeadingApps stack with
        | (apps, .proj (.num _ idx) :: afterProj) =>
          match hget : apps[cv.numParams + idx]? with
          | some (fa, fe) =>
            have hmem : (fa, fe) ∈ apps := List.mem_of_getElem? hget
            have hfa : exprWeight fe.weights fa < appsWeight apps := mem_appsWeight_lt hmem
            have hlt : totalWeight fe fa afterProj < totalWeight locals (.const nm []) stack := by
              rw [hsp] at hsw
              simp only [totalWeight, exprWeight, stackWeight, frameWeight] at hsw ⊢
              omega
            findBannedPrimitiveGo m unfolded hnd hsub fe fa afterProj
          | none => .clean
        | _ =>
          let kept := filterStackByType m stack cv.type .nil
          checkFiltered kept fun ⟨a, ae⟩ hmem => by
            have hlt := mem_filterStackByType_lt hmem
            simp only [totalWeight, hExpr, exprWeight]
            omega
      | some (.defnInfo dv) =>
        if hnot : nm ∉ unfolded then
          have hmem : nm ∈ m := (Std.HashMap.getElem?_eq_some_iff.mp hfind).1
          have hnd' : (nm :: unfolded).Nodup := List.nodup_cons.mpr ⟨hnot, hnd⟩
          have hsub' : ∀ n ∈ nm :: unfolded, n ∈ m := fun n hn =>
            match List.mem_cons.mp hn with
            | .inl h => h ▸ hmem
            | .inr h => hsub n h
          findBannedPrimitiveGo m (nm :: unfolded) hnd' hsub' .nil dv.value stack
        else
          let kept := filterStackByType m stack dv.type .nil
          checkFiltered kept fun ⟨a, ae⟩ hmem => by
            have hlt := mem_filterStackByType_lt hmem
            simp only [totalWeight, hExpr, exprWeight]
            omega
      | some cinfo =>
        let kept := filterStackByType m stack cinfo.type .nil
        checkFiltered kept fun ⟨a, ae⟩ hmem => by
          have hlt := mem_filterStackByType_lt hmem
          simp only [totalWeight, hExpr, exprWeight]
          omega
  | _ => .clean
termination_by (m.size - unfolded.length, totalWeight locals expr stack)
decreasing_by
  all_goals simp_wf
  all_goals first
    | exact Prod.Lex.left _ _ (unfold_measure_lt hnd hsub ‹_› ‹_›)
    | exact Prod.Lex.right _ ‹_›
    | exact Prod.Lex.right _ (by simp_all [totalWeight, exprWeight, stackWeight, frameWeight, ValEnv.weights]; try omega)

private def findBannedPrimitiveInEnv (m : Std.HashMap Name ConstantInfo) (locals : ValEnv) (e : Expr) :
    PrimSearchResult :=
  findBannedPrimitiveGo m [] List.nodup_nil (fun _ h => nomatch h) locals e []

/-! #### Value-wrapper invariants and binder discipline (`INV-ARCH-03`) -/

/-- Substitute all `ValEnv` value bindings into `e` at output binder depth `outDepth` without
    unfolding constants, preserving loose `.bvar` indices for enclosing constructor carrier fields.
    Terminates strictly on `exprWeight locals.weights e`. -/
private def materializeExpr (outDepth : Nat) (locals : ValEnv) (e : Expr) : Expr :=
  match e with
  | .bvar k =>
    match hlk : locals.lookup k with
    | .boundVal v ve =>
      have hwt : locals.weights[k]? = some (exprWeight ve.weights v) := ValEnv.lookup_val_weight hlk
      have hlt : exprWeight ve.weights v < exprWeight locals.weights (.bvar k) := by
        simp only [exprWeight, hwt]; omega
      materializeExpr outDepth ve v
    | .boundBinder _ _ tail => .bvar (outDepth - 1 - tail.binderDepth)
    | .freeVar => .bvar (outDepth + locals.freeOffset k)
  | .mdata _ inner => materializeExpr outDepth locals inner
  | .letE _ _ val body _ => materializeExpr outDepth (.val val locals locals) body
  | .app f a => .app (materializeExpr outDepth locals f) (materializeExpr outDepth locals a)
  | .lam n d b bi =>
    .lam n (materializeExpr outDepth locals d)
      (materializeExpr (outDepth + 1) (.binder d locals locals) b) bi
  | .forallE n d b bi =>
    .forallE n (materializeExpr outDepth locals d)
      (materializeExpr (outDepth + 1) (.binder d locals locals) b) bi
  | .proj sn idx s => .proj sn idx (materializeExpr outDepth locals s)
  | other => other
termination_by exprWeight locals.weights e
decreasing_by
  all_goals simp_wf
  all_goals first
    | exact ‹_›
    | (simp_all [exprWeight, ValEnv.weights]; try omega)

private def applyMaterializedStack (outDepth : Nat) (head : Expr) : List ElimFrame → Expr
  | [] => head
  | .app a ae :: rest =>
    applyMaterializedStack outDepth (.app head (materializeExpr outDepth ae a)) rest
  | .proj (.num sn idx) :: rest =>
    applyMaterializedStack outDepth (.proj sn idx head) rest
  | .proj _ :: rest =>
    applyMaterializedStack outDepth head rest

/-- Logical and order connectives recognized structurally by `isTrivialProp` / `isTautologyShape`
    that must remain visible rather than being unfolded into lower-level definitions. -/
private def isProtectedPropHead (nm : Name) : Bool :=
  nm == ``Eq || nm == ``Ne || nm == ``Not || nm == ``And || nm == ``Or || nm == ``Iff ||
  nm == ``True || nm == ``False || nm == ``Exists ||
  nm == ``LE.le || nm == ``LT.lt || nm == ``GE.ge || nm == ``GT.gt

/-- Reduce a `Prop` expression via `ValEnv` + `ElimFrame` (unfolding polymorphic/helper
    definitions such as `Function.const`, `id`, `Function.comp`, and local `Prop` wrappers,
    beta-reducing lambdas, resolving `letE` and constructor projections, and recursively reducing
    logical connectives `And`/`Or`/`Iff`/`Not`/`forallE`) while preserving loose `.bvar` indices
    for enclosing carrier fields. Terminates structurally on `(m.size - |unfolded|, totalWeight)`
    with zero fuel and zero `partial`. -/
private def reducePropGo (m : Std.HashMap Name ConstantInfo) (unfolded : List Name)
    (hnd : unfolded.Nodup) (hsub : ∀ n ∈ unfolded, n ∈ m)
    (outDepth : Nat) (locals : ValEnv) (expr : Expr) (stack : List ElimFrame) : Expr :=
  match expr with
  | .mdata _ inner =>
    reducePropGo m unfolded hnd hsub outDepth locals inner stack
  | .app f a =>
    reducePropGo m unfolded hnd hsub outDepth locals f (.app a locals :: stack)
  | .proj structName idx s =>
    reducePropGo m unfolded hnd hsub outDepth locals s (.proj (.num structName idx) :: stack)
  | .letE _ _ val body _ =>
    reducePropGo m unfolded hnd hsub outDepth (.val val locals locals) body stack
  | .bvar k =>
    match hlk : locals.lookup k with
    | .boundVal v ve =>
      have hwt : locals.weights[k]? = some (exprWeight ve.weights v) := ValEnv.lookup_val_weight hlk
      have hlt : totalWeight ve v stack < totalWeight locals (.bvar k) stack := by
        simp only [totalWeight, exprWeight, hwt]; omega
      reducePropGo m unfolded hnd hsub outDepth ve v stack
    | .boundBinder _ _ tail =>
      applyMaterializedStack outDepth (.bvar (outDepth - 1 - tail.binderDepth)) stack
    | .freeVar =>
      applyMaterializedStack outDepth (.bvar (outDepth + locals.freeOffset k)) stack
  | .lam n dom body bi =>
    match stack with
    | .app a ae :: rest =>
      let nextEnv := ValEnv.val a ae locals
      if hlt : totalWeight nextEnv body rest < totalWeight locals (.lam n dom body bi) (.app a ae :: rest) then
        reducePropGo m unfolded hnd hsub outDepth nextEnv body rest
      else
        applyMaterializedStack outDepth (materializeExpr outDepth locals (.lam n dom body bi)) (.app a ae :: rest)
    | _ =>
      applyMaterializedStack outDepth (materializeExpr outDepth locals (.lam n dom body bi)) stack
  | .forallE n dom body bi =>
    let dom' :=
      if !isDataFieldTypeInEnv m locals dom then
        reducePropGo m unfolded hnd hsub outDepth locals dom []
      else
        materializeExpr outDepth locals dom
    let body' := reducePropGo m unfolded hnd hsub (outDepth + 1) (.binder dom locals locals) body []
    applyMaterializedStack outDepth (.forallE n dom' body' bi) stack
  | .const nm lvls =>
    if isProtectedPropHead nm then
      match stack with
      | [.app p pe] =>
        if nm == ``Not then
          .app (.const nm lvls) (reducePropGo m unfolded hnd hsub outDepth pe p [])
        else
          applyMaterializedStack outDepth (.const nm lvls) stack
      | [.app p pe, .app q qe] =>
        if nm == ``And || nm == ``Or || nm == ``Iff then
          let p' := reducePropGo m unfolded hnd hsub outDepth pe p []
          let q' := reducePropGo m unfolded hnd hsub outDepth qe q []
          .app (.app (.const nm lvls) p') q'
        else
          applyMaterializedStack outDepth (.const nm lvls) stack
      | _ =>
        applyMaterializedStack outDepth (.const nm lvls) stack
    else
      match hfind : m[nm]? with
      | some (.ctorInfo cv) =>
        let hsw := splitLeadingApps_weight stack
        match hsp : splitLeadingApps stack with
        | (apps, .proj (.num _ idx) :: afterProj) =>
          match hget : apps[cv.numParams + idx]? with
          | some (fa, fe) =>
            have hmem : (fa, fe) ∈ apps := List.mem_of_getElem? hget
            have hfa : exprWeight fe.weights fa < appsWeight apps := mem_appsWeight_lt hmem
            have hlt : totalWeight fe fa afterProj < totalWeight locals (.const nm lvls) stack := by
              rw [hsp] at hsw
              simp only [totalWeight, exprWeight, stackWeight, frameWeight] at hsw ⊢
              omega
            reducePropGo m unfolded hnd hsub outDepth fe fa afterProj
          | none => applyMaterializedStack outDepth (.const nm lvls) stack
        | _ => applyMaterializedStack outDepth (.const nm lvls) stack
      | some (.defnInfo dv) =>
        if hnot : nm ∉ unfolded then
          have hmem : nm ∈ m := (Std.HashMap.getElem?_eq_some_iff.mp hfind).1
          have hnd' : (nm :: unfolded).Nodup := List.nodup_cons.mpr ⟨hnot, hnd⟩
          have hsub' : ∀ n ∈ nm :: unfolded, n ∈ m := fun n hn =>
            match List.mem_cons.mp hn with
            | .inl h => h ▸ hmem
            | .inr h => hsub n h
          reducePropGo m (nm :: unfolded) hnd' hsub' outDepth .nil dv.value stack
        else
          applyMaterializedStack outDepth (.const nm lvls) stack
      | _ => applyMaterializedStack outDepth (.const nm lvls) stack
  | other =>
    applyMaterializedStack outDepth (materializeExpr outDepth locals other) stack
termination_by (m.size - unfolded.length, totalWeight locals expr stack)
decreasing_by
  all_goals simp_wf
  all_goals first
    | exact Prod.Lex.left _ _ (unfold_measure_lt hnd hsub ‹_› ‹_›)
    | exact Prod.Lex.right _ ‹_›
    | exact Prod.Lex.right _ (by simp_all [totalWeight, exprWeight, stackWeight, frameWeight, ValEnv.weights]; try omega)

private def reducePropExpr (m : Std.HashMap Name ConstantInfo) (e : Expr) : Expr :=
  reducePropGo m [] List.nodup_nil (fun _ h => nomatch h) 0 .nil e []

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

/-- Constructor fields in order: `(is a carrier, is a Prop invariant, reduced field type)`.
    A carrier is a data field that is not itself a type former. -/
private def valueFieldRoles (m : Std.HashMap Name ConstantInfo) (locals : ValEnv) :
    Expr → List (Bool × Bool × Expr)
  | .forallE _ dom body _ =>
    let isData := isDataFieldTypeInEnv m locals dom
    (isData && !isTypeFormerDomainInEnv m locals dom, !isData, reducePropExpr m dom) ::
      valueFieldRoles m (.binder dom locals locals) body
  | .mdata _ inner => valueFieldRoles m locals inner
  | _ => []

/-- Indices of carrier fields that no non-trivial `Prop` invariant field mentions. -/
private def unreferencedCarriers (fields : List (Bool × Bool × Expr)) : List Nat :=
  let indexed := fields.zipIdx
  (indexed.filter fun ((carrier, _, _), k) =>
    carrier && !(indexed.any fun ((_, invariant, dom), j) =>
      invariant && k < j && !isTrivialProp dom && dom.hasLooseBVar (j - 1 - k))).map (·.2)

private def primitiveViolations (m : Std.HashMap Name ConstantInfo) (locals : ValEnv)
    (indName : Name) (what : String) (dom : Expr) :
    List ViolationKind :=
  match findBannedPrimitiveInEnv m locals dom with
  | .clean => []
  | .bannedPrimitive prim =>
    [mkViol .rawPrimitiveInDomainType indName.toString s!"{what} carries raw primitive '{prim}'"]
  | .unresolved nm =>
    [mkViol .unresolvedConstant indName.toString s!"unresolved type constant '{nm}' while checking {what}"]

/-- Value parameters and indices of an inductive (`structure S (n : Nat)`, `inductive S : Nat → Type`)
    are domain data too; type parameters (`α : Type`) stay polymorphic. -/
private def checkTypeBinders (m : Std.HashMap Name ConstantInfo) (locals : ValEnv) (indName : Name) :
    Expr → List ViolationKind
  | .forallE binderName dom body _ =>
    (if !isTypeFormerDomainInEnv m locals dom && isDataFieldTypeInEnv m locals dom then
      primitiveViolations m locals indName s!"parameter/index '{binderName}' of '{indName}'" dom
     else []) ++ checkTypeBinders m (.binder dom locals locals) indName body
  | .mdata _ inner => checkTypeBinders m locals indName inner
  | _ => []

private def checkInductiveTypeDiscipline (env : Environment)
    (m : Std.HashMap Name ConstantInfo) (allowedValuesPrefixes : List NonEmptyText)
    (indName : Name) (indVal : InductiveVal) : List ViolationKind :=
  if isTypeSortMap m indVal.type then
    let inValuesMod := isValuesWrapperModule allowedValuesPrefixes env indName
    -- Raw-primitive type parameters/indices are refused EVERYWHERE, including `<Lib>.Types.Values`
    -- (so `structure ParamOnly (raw : String) where` can never smuggle an unvalidated raw carrier).
    let binderViols := checkTypeBinders m .nil indName indVal.type
    let checkCtor (ctorName : Name) : List ViolationKind :=
      match m[ctorName]? with
      | none =>
        [mkViol .unresolvedConstant indName.toString s!"constructor '{ctorName}' missing from Lean.Environment"]
      | some cinfo =>
        let rec stripParamsWithEnv (k : Nat) (locals : ValEnv) (e : Expr) : ValEnv × Expr :=
          match k, e with
          | 0, e => (locals, e)
          | k' + 1, .forallE _ dom body _ =>
            stripParamsWithEnv k' (.binder dom locals locals) body
          | k', .mdata _ inner => stripParamsWithEnv k' locals inner
          | _, e => (locals, e)
        let (paramLocals, fieldExpr) := stripParamsWithEnv indVal.numParams .nil cinfo.type
        if inValuesMod then
          -- Private constructor + every carrier referenced by a non-trivial `Prop` invariant field
          let fields := valueFieldRoles m paramLocals fieldExpr
          if fields.any (·.1) && (!Lean.isPrivateName ctorName || !(unreferencedCarriers fields).isEmpty) then
            [mkViol .unvalidatedValueWrapper indName.toString
              s!"value wrapper '{indName}' in <Lib>.Types.Values must use `private mk ::` and give every carrier field a non-trivial `Prop` invariant field that mentions it"]
          else []
        else
          -- Domain type outside declared <Lib>.Types.Values: zero raw primitives in non-Prop fields
          let rec checkFields (idx : Nat) (locals : ValEnv) : Expr → List ViolationKind
            | .forallE binderName dom body _ =>
              (if isDataFieldTypeInEnv m locals dom then
                primitiveViolations m locals indName s!"field '{binderName}' (#{idx}) of constructor '{ctorName}'" dom
               else []) ++ checkFields (idx + 1) (.binder dom locals locals) body
            | .mdata _ inner => checkFields idx locals inner
            | _ => []
          checkFields 0 paramLocals fieldExpr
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

/-- Refuse any pure or production module that registers compiler macros, elaborators,
    simprocs/dsimprocs, or `@[init]`/`@[builtin_init]` hooks in its `.olean` module entries
    (populated under `loadExts := false`). -/
private def compilerExtViolationsInModules (env : Environment) (mods : Std.HashSet String)
    (kind : String) : List ViolationKind :=
  let checkAttr {γ : Type} (label : String) (attr : Lean.KeyedDeclsAttribute γ) : List ViolationKind :=
    env.header.moduleNames.toList.zipIdx.flatMap fun (mn, idx) =>
      if mods.contains mn.toString then
        (keyedAttrModuleEntries attr env idx).map fun e =>
          mkViol .evalInPureSource e.declName.toString
            s!"{kind} module '{mn}' registers compiler {label} extension for syntax '{e.key}'"
      else []
  let checkScopedSimproc (label : String) (ext : Lean.Meta.Simp.SimprocExtension) : List ViolationKind :=
    env.header.moduleNames.toList.zipIdx.flatMap fun (mn, idx) =>
      if mods.contains mn.toString then
        (ext.ext.getModuleEntries env idx).toList.map fun se =>
          let e := match se with | .global x => x | .scoped _ x => x
          mkViol .evalInPureSource e.declName.toString
            s!"{kind} module '{mn}' registers compiler {label} extension"
      else []
  let checkSimprocDecls : List ViolationKind :=
    env.header.moduleNames.toList.zipIdx.flatMap fun (mn, idx) =>
      if mods.contains mn.toString then
        (Lean.Meta.Simp.simprocDeclExt.getModuleEntries env idx).toList.map fun e =>
          mkViol .evalInPureSource e.declName.toString
            s!"{kind} module '{mn}' declares compiler simproc/dsimproc '{e.declName}'"
      else []
  let checkCbvSimprocDecls : List ViolationKind :=
    env.header.moduleNames.toList.zipIdx.flatMap fun (mn, idx) =>
      if mods.contains mn.toString then
        (Lean.Meta.Tactic.Cbv.cbvSimprocDeclExt.getModuleEntries env idx).toList.map fun e =>
          mkViol .evalInPureSource e.declName.toString
            s!"{kind} module '{mn}' declares compiler cbv_simproc '{e.declName}'"
      else []
  let checkCbvSimprocExt : List ViolationKind :=
    env.header.moduleNames.toList.zipIdx.flatMap fun (mn, idx) =>
      if mods.contains mn.toString then
        (Lean.Meta.Tactic.Cbv.cbvSimprocExtension.ext.getModuleEntries env idx).toList.map fun se =>
          let e := match se with | .global x => x | .scoped _ x => x
          mkViol .evalInPureSource e.declName.toString
            s!"{kind} module '{mn}' registers compiler @[cbv_simproc] extension"
      else []
  let checkInitAttr (label : String) (attr : Lean.ParametricAttribute Name) : List ViolationKind :=
    env.header.moduleNames.toList.zipIdx.flatMap fun (mn, idx) =>
      if mods.contains mn.toString then
        (attr.ext.getModuleEntries env idx).toList.map fun (declName, initFn) =>
          mkViol .evalInPureSource declName.toString
            s!"{kind} module '{mn}' registers {label} initializer (initFn='{initFn}')"
      else []
  checkAttr "@[macro]" Lean.Elab.macroAttribute ++
  checkAttr "@[term_elab]" Lean.Elab.Term.termElabAttribute ++
  checkAttr "@[command_elab]" Lean.Elab.Command.commandElabAttribute ++
  checkAttr "@[tactic]" Lean.Elab.Tactic.tacticElabAttribute ++
  checkSimprocDecls ++
  checkScopedSimproc "@[simproc]/@[dsimproc]" Lean.Meta.Simp.simprocExtension ++
  checkScopedSimproc "@[seval]" Lean.Meta.Simp.simprocSEvalExtension ++
  checkCbvSimprocDecls ++
  checkCbvSimprocExt ++
  checkInitAttr "@[init]" Lean.regularInitAttr ++
  checkInitAttr "@[builtin_init]" Lean.builtinInitAttr

/-- Direct purity checks of one pure declaration: `unsafe`, `partial`/`opaque` (`.opaqueInfo` and
    non-safe `.defnInfo`), `noncomputable` computational `def`, `partial_fixpoint`
    (`Lean.Order.fix` / `fix_eq` / `MonoBind`), `@[extern]`, `@[implemented_by]` and every directly
    used escape-hatch / JSON / IO / `Task` constant. -/
private def directPurityViolations (env : Environment) (constMap : Std.HashMap Name ConstantInfo)
    (root : Name) (info : ConstantInfo) :
    List ViolationKind :=
  let attrViols :=
    (if info.isUnsafe then [mkViol .unsafeInPureCore root.toString "declaration is marked `unsafe`"] else []) ++
    (match info with
     | .opaqueInfo _ =>
       [mkViol .unsafeInPureCore root.toString "pure declaration is `partial` or `opaque` (`.opaqueInfo`)"]
     | .defnInfo dv =>
       (if dv.safety == .partial && !isCompilerSafeRecAux env root then
         [mkViol .unsafeInPureCore root.toString "pure declaration has `partial` definition safety"]
        else []) ++
       (if Lean.isNoncomputable env root && isDataFieldType constMap dv.type then
         [mkViol .unsafeInPureCore root.toString "pure computational declaration is `noncomputable`"]
        else [])
     | _ => []) ++
    (if Lean.isExtern env root then [mkViol .unsafeInPureCore root.toString "pure declaration uses `@[extern]`"]
     else []) ++
    (match Lean.Compiler.getImplementedBy? env root with
     | some impl => [mkViol .unsafeInPureCore root.toString s!"pure declaration uses `@[implemented_by {impl}]`"]
     | none => [])
  let usedViols := (usedConstants info).flatMap fun c =>
    (if isPartialFixpointConst c then
      [mkViol .unsafeInPureCore root.toString s!"pure declaration uses partial_fixpoint constant '{c}'"]
     else []) ++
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
    `opaque`, `noncomputable` computational `def`, `partial_fixpoint`, foreign `@[extern]`/
    `@[implemented_by]`, `IO`/`Task`/`Init.Util`/`Init.System`, or `Lean.Json` constant with its
    exact pure root. Trusting a module requires verified unshadowed sysroot `.olean` provenance
    (`sysrootModules`). -/
private def checkTransitivePureSafetyBatch (env : Environment) (constMap : Std.HashMap Name ConstantInfo)
    (sysrootModules : Std.HashSet Name)
    (pureDecls : List (Name × ConstantInfo × Bool)) : List ViolationKind :=
  let directViols := pureDecls.flatMap fun (root, info, _) => directPurityViolations env constMap root info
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
        (if isPartialFixpointConst cur then
          [mkViol .unsafeInPureCore root.toString s!"transitively reaches partial_fixpoint constant '{cur}'"]
         else []) ++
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
             (if dv.safety == .partial && !isCompilerSafeRecAux env cur then
               [mkViol .unsafeInPureCore root.toString s!"reaches partial declaration '{cur}'"]
              else []) ++
             (if Lean.isNoncomputable env cur && isDataFieldType constMap dv.type then
               [mkViol .unsafeInPureCore root.toString s!"reaches noncomputable computational declaration '{cur}'"]
              else [])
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
            checkInductiveTypeDiscipline env constMap allowedValuesPrefixes nm indVal
          | _ => []
        (decls', thms', (nm, ci, allowLean) :: pureDecls, nm :: axiomRoots, axiomViols ++ typeViols ++ viols)
  let (d, t, p, a, v) := foldConstants env ([], [], [], [], []) step
  { checkedDeclarations := d
    checkedTheorems := t
    violations := v ++
      csimpInModulesViolations env allPureSet "pure" ++
      compilerExtViolationsInModules env allPureSet "pure" ++
      checkTransitivePureSafetyBatch env constMap sysrootModules p ++
      checkReachableAxiomsBatch env a }

/-- Enforce subprocess and dynamic-library confinement (`IO.Process.*`, `Lean.findSysroot`,
    `Lean.loadDynlib`, `Lean.loadPlugin`, `Lean.Dynlib.*`) strictly to authorized
    `*.ExternalTool` modules across all shell libraries and production executables. The check is
    transitive: every non-authorized shell/exe declaration is walked through everything it uses
    (`Lake.*` and `Lean.*` included) and the walk stops only at authorized `*.ExternalTool`
    modules, verified sysroot pure stdlib modules, plugin-free `Lean.importModules` calls
    (`plugins := #[]`), and theorems (which cannot run). A local `@[extern]` or `@[implemented_by]`
    in such a module is refused too: it could bind a spawn/dlopen primitive under another name. -/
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
          s!"reaches subprocess/dynlib primitive '{cur}' outside authorized ExternalTool module"], [])
    else
      match info? with
      | none => ([], [])
      | some (.thmInfo _) => ([], [])
      | some ci =>
        if (moduleNameOf env cur).any (isAllowedPureStdlibModule sysrootModules) then ([], [])
        else
          let usedSet := ci.getUsedConstantsAsSet
          let next := usedSet.foldl (init := []) fun acc c => c :: acc
          let filtered :=
            if usedSet.contains ``Lean.importModules then
              let pluginFreeImport :=
                allImportModulesCallsArePluginFree ci.type &&
                (match ci.value? with | some v => allImportModulesCallsArePluginFree v | none => true)
              if pluginFreeImport then next.filter (· != ``Lean.importModules) else next
            else next
          ([], filtered)
  ffiViols ++ walkConstants env [] (roots.map fun r => (r, r)) visit fun root cur =>
    mkViol .unresolvedConstant root.toString s!"subprocess traversal exceeded environment size at '{cur}'"

/-- Enforce production safety (`sorry`, `unsafe`, `partial`/`opaque` outside `@[extern]` in
    authorized `ExternalTool` modules, `partial_fixpoint`, non-standard axioms, `Init.Util` debug
    trace escapes, compiler extensions, and structural `!`/`getD`/panic/`pathExists`/`isDir` escape
    hatches) across all shell libraries and production executables in `O(V + E)` time. -/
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
           | _ => []) ++
          (used.foldl (init := []) fun a c =>
            if isPartialFixpointConst c then
              mkViol .unsafeInPureCore nm.toString s!"production shell/exe declaration uses partial_fixpoint constant '{c}'" :: a
            else a)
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
  | guillemetIdent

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

/-- True iff the byte immediately preceding `i` is an ASCII identifier character (`[A-Za-z0-9_]`),
    as required for Lean interpolated-string prefixes (`s!"..."`, `m!"..."`, NOT boolean negation `!"{"`). -/
private def prevIsAsciiIdent (bs : ByteArray) : Nat → Bool
  | 0 => false
  | k + 1 => (bs[k]?).any isWordByte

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
  w == "elab" || w == "elab_rules" || w == "initialize" || w == "builtin_initialize" ||
  w == "simproc" || w == "dsimproc" || w == "simproc_decl" || w == "dsimproc_decl" ||
  w == "builtin_simproc" || w == "builtin_dsimproc" ||
  w == "cbv_simproc" || w == "builtin_cbv_simproc"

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
  | utf8C2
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
  ('#'.toUInt8, .hash),
  (0xC2, .utf8C2)
]

private def classifyCodeByte (b : UInt8) : CodeByteKind :=
  match codeByteTable.lookup b with
  | some k => k
  | none => if isAsciiLetter b then .alpha else .other

/-- Every `#<word>` command token (`#eval`, `#guard`, `#reduce`, `#print`, … — even immediately
    after an identifier like `Unit.unit#guard`!) and every `run_cmd`/`run_meta`/`run_elab`/
    `run_tac`/`set_option`/`macro`/`elab`/`initialize`/`simproc`/`dsimproc` token outside comments,
    literals, and guillemet-escaped identifiers (`«...»`), in source order (reversed onto `acc`).
    Tracks interpolated-string `{...}` brace depth via `interpStack` (entering `.interpString` only
    when `!"` is preceded by an ASCII identifier byte, so `!"{"` never desyncs).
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
    | .guillemetIdent =>
      if b == 0xC2 && bs[i + 1]? == some 0xBB then
        scanSource bs (i + 2) .code 0 interpStack acc
      else scanSource bs (i + 1) .guillemetIdent 0 interpStack acc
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
        if prevIsAsciiIdent bs i && byteIs bs (i + 1) '"' then
          scanSource bs (i + 2) .interpString 0 interpStack acc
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
      | .utf8C2 =>
        if bs[i + 1]? == some 0xAB then
          scanSource bs (i + 2) .guillemetIdent 0 interpStack acc
        else scanSource bs (i + 1) .code 0 interpStack acc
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
