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
    3. Structural escape-hatch ban across all production libraries & executables:
       - Unconditional escape hatches (`isUnconditionalEscapeHatch`): any constant whose last name
         component contains `!` (`head!`, `get!Internal`, `getElem!`, `panic!`, `unreachable!`, ...)
         plus `panic`/`panicCore`/`panicWithPos`/`panicWithPosWithDecl`/`outOfBounds`/
         `System.FilePath.pathExists`/`System.FilePath.isDir` — unconditionally forbidden EVERYWHERE.
       - Benign total-fallback helpers (`isBenignTotalFallback`): any constant whose last name
         component equals `getD`, plus `List.headD`/`List.getLastD`/`Option.getDM` — forbidden across
         all unproved pure core, inspection libs, shell, metaLib, and executables; relaxed ONLY on
         `coreLib` target functions structurally proved by a standard-axiom `CoreObligation`
         certificate theorem (`StrictDecoderCert`, `ExactLookupCert`, `FailClosedMachineCert`,
         `SoundCheckerCert`) in the same compiled `Lean.Environment`.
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
  | shellBypassesRegion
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
  -- Metaprogramming, source-budget, and surface-anchoring doctrine classes.
  | stringSplicedCodegen
  | budgetOverrideInSource
  | unanchoredEmitter
  | deadParallelSurface
  -- Test-suite doctrine classes (`INV-TEST-01..07`, Lean `INV-LIFT-01`), detected by `AspergillusV2.TestDoctrine`.
  | testBypassesHarness
  | pureLogicInRuntimeTest
  | duplicateViolationWitness
  | subsumedByKernelProof
  | untestedBoundaryConstructor
  -- Prescriptive module-role declaration/form allowlist (`AspergillusV2.ModuleRoleAllowlist`).
  | disallowedFormForModuleRole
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
  | .shellBypassesRegion      => "shellBypassesRegion"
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
  | .stringSplicedCodegen            => "stringSplicedCodegen"
  | .budgetOverrideInSource          => "budgetOverrideInSource"
  | .unanchoredEmitter               => "unanchoredEmitter"
  | .deadParallelSurface             => "deadParallelSurface"
  | .testBypassesHarness             => "testBypassesHarness"
  | .pureLogicInRuntimeTest          => "pureLogicInRuntimeTest"
  | .duplicateViolationWitness       => "duplicateViolationWitness"
  | .subsumedByKernelProof           => "subsumedByKernelProof"
  | .untestedBoundaryConstructor     => "untestedBoundaryConstructor"
  | .disallowedFormForModuleRole     => "disallowedFormForModuleRole"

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
  .shellBypassesRegion,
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
  .manualBitBlastOrMissingSimpApi,
  .stringSplicedCodegen,
  .budgetOverrideInSource,
  .unanchoredEmitter,
  .deadParallelSurface,
  .testBypassesHarness,
  .pureLogicInRuntimeTest,
  .duplicateViolationWitness,
  .subsumedByKernelProof,
  .untestedBoundaryConstructor,
  .disallowedFormForModuleRole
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

def shellBypassesRegion (declName : NonEmptyText) (detail : NonEmptyText) : ViolationKind :=
  { tag := .shellBypassesRegion, target := declName, detail := detail }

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

@[simp] theorem mkViol_tag (tag : ViolationTag) (target detail : String) :
    (mkViol tag target detail).tag = tag := rfl

/-- One decoded Lean option key/value pair from Lake's TOML config. -/
structure DecodedLeanOption where
  key   : NonEmptyText
  value : NonEmptyText
  deriving Repr, BEq

/-- Closed precompile mode decoded from Lake's `precompileModules` / `precompileLibrary` /
    `precompileImports` configuration flags (zero raw `Bool` in pure records). -/
inductive PrecompileMode where
  | disabled
  | enabled
  deriving Repr, BEq, DecidableEq

/-- Closed optional module name declared in `[exophial]` (replaces raw `Option String`). -/
inductive OptionalModuleName where
  | none
  | some (modName : NonEmptyText)
  deriving Repr, BEq, DecidableEq

/-- Closed bundle of C compiler and linker flags decoded from a Lake `LeanConfig`
    (package, library, or executable target; zero raw primitives). -/
structure NativeBuildFlags where
  moreLeancArgs : List NonEmptyText := []
  weakLeancArgs : List NonEmptyText := []
  moreLinkArgs  : List NonEmptyText := []
  weakLinkArgs  : List NonEmptyText := []
  deriving Repr, BEq

namespace NativeBuildFlags

def empty : NativeBuildFlags := {}

def allFlags (flags : NativeBuildFlags) : List NonEmptyText :=
  flags.moreLeancArgs ++ flags.weakLeancArgs ++ flags.moreLinkArgs ++ flags.weakLinkArgs

def isEmpty (flags : NativeBuildFlags) : Bool :=
  flags.moreLeancArgs.isEmpty && flags.weakLeancArgs.isEmpty &&
  flags.moreLinkArgs.isEmpty && flags.weakLinkArgs.isEmpty

end NativeBuildFlags

/-- One decoded `[[lean_lib]]` target from Lake's TOML config + resolved modules under `srcDir`. -/
structure LibTargetSnapshot where
  name            : NonEmptyText
  roots           : List NonEmptyText
  modules         : List NonEmptyText
  leanOptions     : List DecodedLeanOption
  moreLeanArgs    : List NonEmptyText
  weakLeanArgs    : List NonEmptyText
  nativeFlags     : NativeBuildFlags := {}
  precompileMode  : PrecompileMode := .disabled
  extraDepTargets : List NonEmptyText := []
  nativeExtras    : List NonEmptyText := []
  deriving Repr, BEq

/-- One decoded `[[lean_exe]]` target from Lake's TOML config + resolved modules under `srcDir`. -/
structure ExeTargetSnapshot where
  name           : NonEmptyText
  root           : NonEmptyText
  modules        : List NonEmptyText
  leanOptions    : List DecodedLeanOption
  moreLeanArgs   : List NonEmptyText
  weakLeanArgs   : List NonEmptyText
  nativeFlags    : NativeBuildFlags := {}
  precompileMode : PrecompileMode := .disabled
  nativeExtras   : List NonEmptyText := []
  deriving Repr, BEq

/-- Closed snapshot of `lakefile.toml` decoded strictly by Lake's own config decoders. -/
structure BuildGraphSnapshot where
  packageName        : PackageName
  defaultTargets     : List NonEmptyText
  testDriver         : PackageName
  inspectionLib      : PackageName
  shellLib           : PackageName
  pkgLeanOptions     : List DecodedLeanOption
  pkgMoreLeanArgs    : List NonEmptyText
  pkgWeakLeanArgs    : List NonEmptyText
  libs               : List LibTargetSnapshot
  exes               : List ExeTargetSnapshot
  orphanLeanFiles    : List NonEmptyText := []
  depShellRoots      : List NonEmptyText := []
  depShellModules    : List NonEmptyText := []
  nativeFlags        : NativeBuildFlags := {}
  pkgPrecompileMode  : PrecompileMode := .disabled
  pkgExtraDepTargets : List NonEmptyText := []
  pkgNativeExtras    : List NonEmptyText := []
  externLibs         : List NonEmptyText := []
  chartModule        : OptionalModuleName := .none
  trampolineModule   : OptionalModuleName := .none
  metaLib                     : PackageName := .unnamed
  testLib                     : PackageName := .unnamed
  emitterLibs                 : List NonEmptyText := []
  testHarnessModule           : OptionalModuleName := .none
  canonicalCounterexampleDecl : OptionalModuleName := .none
  boundaryEnums               : List NonEmptyText := []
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
  metaLibs              : List LibTargetSnapshot := []
  testLibs              : List LibTargetSnapshot := []
  metaModules           : List NonEmptyText := []
  testModules           : List NonEmptyText := []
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

private def checkForbiddenNativeFlagList (scope : String) (fieldName : String)
    (items : List NonEmptyText) : List ViolationKind :=
  items.map fun item =>
    mkViol .weakBuildOption scope
      s!"forbidden C/native build configuration `{fieldName}` entry '{item.raw}' (INV-ARCH-02/08)"

private def checkForbiddenNativeBuildFlags (scope : String) (flags : NativeBuildFlags) :
    List ViolationKind :=
  checkForbiddenNativeFlagList scope "moreLeancArgs" flags.moreLeancArgs ++
  checkForbiddenNativeFlagList scope "weakLeancArgs" flags.weakLeancArgs ++
  checkForbiddenNativeFlagList scope "moreLinkArgs" flags.moreLinkArgs ++
  checkForbiddenNativeFlagList scope "weakLinkArgs" flags.weakLinkArgs

private def hostLocalPathPrefixes : List String :=
  ["/usr/", "/home/", "/Users/", "/Volumes/"]

private def isAsciiSpace (c : Char) : Bool :=
  c == ' ' || c == '\t' || c == '\n' || c == '\r'

private def trimAsciiChars (s : String) : List Char :=
  ((s.toList.dropWhile isAsciiSpace).reverse.dropWhile isAsciiSpace).reverse

private def isHostLocalChars (cs : List Char) : Bool :=
  hostLocalPathPrefixes.any fun pfx => pfx.toList.isPrefixOf cs

private def isSingleTokenSmuggledNativeFlag (flag : NonEmptyText) : Bool :=
  let cs := trimAsciiChars flag.raw
  "-include".toList.isPrefixOf cs ||
  "--include".toList.isPrefixOf cs ||
  "-idirafter".toList.isPrefixOf cs ||
  "-isystem".toList.isPrefixOf cs ||
  ("-I".toList.isPrefixOf cs && isHostLocalChars (cs.drop 2)) ||
  ("-L".toList.isPrefixOf cs && isHostLocalChars (cs.drop 2))

private def isTwoTokenHostPathFlag (flag next : NonEmptyText) : Bool :=
  let cs := trimAsciiChars flag.raw
  (cs == "-I".toList || cs == "-L".toList) && isHostLocalChars (trimAsciiChars next.raw)

private def isAsciiShimChar (c : Char) : Bool :=
  ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z') || ('0' ≤ c && c ≤ '9') || c == '_' || c == '-'

/-- Closed allowlist for `[[lean_exe]]` `moreLinkArgs` entries when `[exophial].shellLib` is declared:
    only `-l<shim>` library flags whose name consists of ASCII alphanumeric, `'_'`, or `'-'`
    characters are permitted (zero path separators, zero `-L`, zero `-include`/`-idirafter`/`-isystem`). -/
def isSafeExeShimLinkFlag (flag : NonEmptyText) : Bool :=
  let cs := trimAsciiChars flag.raw
  if "-l".toList.isPrefixOf cs then
    let rest := cs.drop 2
    !rest.isEmpty && rest.all isAsciiShimChar
  else false

private def checkNativeFlagListWith (scope fieldName : String)
    (onNonSmuggled : NonEmptyText → Option ViolationKind) :
    List NonEmptyText → List ViolationKind
  | [] => []
  | [flag] =>
    if isSingleTokenSmuggledNativeFlag flag then
      [mkViol .weakBuildOption scope
        s!"forbidden compiler/linker flag in `{fieldName}`: '{flag.raw}' (INV-ARCH-24)"]
    else
      (onNonSmuggled flag).toList
  | flag :: next :: rest =>
    if isTwoTokenHostPathFlag flag next then
      mkViol .weakBuildOption scope
        s!"forbidden compiler/linker flag in `{fieldName}`: '{flag.raw} {next.raw}' (INV-ARCH-24)" ::
        checkNativeFlagListWith scope fieldName onNonSmuggled rest
    else if isSingleTokenSmuggledNativeFlag flag then
      mkViol .weakBuildOption scope
        s!"forbidden compiler/linker flag in `{fieldName}`: '{flag.raw}' (INV-ARCH-24)" ::
        checkNativeFlagListWith scope fieldName onNonSmuggled (next :: rest)
    else
      (onNonSmuggled flag).toList ++
        checkNativeFlagListWith scope fieldName onNonSmuggled (next :: rest)

/-- Refuse smuggled C compiler/linker flags (`INV-ARCH-24`): forced includes (`-include`,
    `--include`), hidden include search directories (`-idirafter`, `-isystem`), and host-local
    `-I`/`-L` paths (`/usr/`, `/home/`, `/Users/`, `/Volumes/`, both single-token and two-token). -/
def checkSmuggledNativeFlagList (scope fieldName : String) (flags : List NonEmptyText) :
    List ViolationKind :=
  checkNativeFlagListWith scope fieldName (fun _ => none) flags

/-- Apply `checkSmuggledNativeFlagList` across all four fields of a `NativeBuildFlags` bundle. -/
def checkSmuggledNativeBuildFlags (scope : String) (flags : NativeBuildFlags) :
    List ViolationKind :=
  checkSmuggledNativeFlagList scope "moreLeancArgs" flags.moreLeancArgs ++
  checkSmuggledNativeFlagList scope "weakLeancArgs" flags.weakLeancArgs ++
  checkSmuggledNativeFlagList scope "moreLinkArgs" flags.moreLinkArgs ++
  checkSmuggledNativeFlagList scope "weakLinkArgs" flags.weakLinkArgs

/-- Check `[[lean_exe]]` `moreLinkArgs` when `[exophial].shellLib` is declared: refuse smuggled
    compiler/linker flags (`INV-ARCH-24`) and any non-smuggled entry outside `isSafeExeShimLinkFlag`. -/
def checkExeShimMoreLinkArgs (scope : String) (flags : List NonEmptyText) :
    List ViolationKind :=
  checkNativeFlagListWith scope "moreLinkArgs" (fun item =>
    if isSafeExeShimLinkFlag item then none
    else some (mkViol .weakBuildOption scope
      s!"forbidden executable `moreLinkArgs` entry '{item.raw}' (only `-l<shim>` library flags are permitted when [exophial].shellLib is declared; INV-ARCH-24)")) flags

@[simp] theorem checkSmuggledNativeBuildFlags_empty (scope : String) :
    checkSmuggledNativeBuildFlags scope NativeBuildFlags.empty = [] := rfl

theorem checkSmuggledNativeBuildFlags_include_rejected (scope : String)
    (rest : List NonEmptyText) :
    ∃ v ∈ checkSmuggledNativeBuildFlags scope
        { moreLeancArgs := NonEmptyText.ofLiteral "-include" :: rest },
      v.tag = .weakBuildOption := by
  have hSmug : isSingleTokenSmuggledNativeFlag (NonEmptyText.ofLiteral "-include") = true := by decide
  have hNotI : (trimAsciiChars (NonEmptyText.ofLiteral "-include").raw == "-I".toList ||
      trimAsciiChars (NonEmptyText.ofLiteral "-include").raw == "-L".toList) = false := by decide
  cases rest with
  | nil =>
    refine ⟨mkViol .weakBuildOption scope
      "forbidden compiler/linker flag in `moreLeancArgs`: '-include' (INV-ARCH-24)", ?_, rfl⟩
    simp only [checkSmuggledNativeBuildFlags, checkSmuggledNativeFlagList, checkNativeFlagListWith,
      hSmug, ↓reduceIte, List.append_nil, List.mem_singleton]
    rfl
  | cons next tail =>
    have hTwo : isTwoTokenHostPathFlag (NonEmptyText.ofLiteral "-include") next = false := by
      unfold isTwoTokenHostPathFlag
      simp only [hNotI, Bool.false_and]
    refine ⟨mkViol .weakBuildOption scope
      "forbidden compiler/linker flag in `moreLeancArgs`: '-include' (INV-ARCH-24)", ?_, rfl⟩
    simp only [checkSmuggledNativeBuildFlags, checkSmuggledNativeFlagList, checkNativeFlagListWith,
      hTwo, Bool.false_eq_true, ↓reduceIte, hSmug, List.append_nil, List.mem_cons]
    left; rfl

theorem checkSmuggledNativeBuildFlags_twoToken_hostInclude_rejected (scope : String)
    (rest : List NonEmptyText) :
    ∃ v ∈ checkSmuggledNativeBuildFlags scope
        { moreLeancArgs := NonEmptyText.ofLiteral "-I" :: NonEmptyText.ofLiteral "/usr/include" :: rest },
      v.tag = .weakBuildOption := by
  have hTwo : isTwoTokenHostPathFlag (NonEmptyText.ofLiteral "-I") (NonEmptyText.ofLiteral "/usr/include") = true := by
    decide
  refine ⟨mkViol .weakBuildOption scope
    "forbidden compiler/linker flag in `moreLeancArgs`: '-I /usr/include' (INV-ARCH-24)", ?_, rfl⟩
  simp only [checkSmuggledNativeBuildFlags, checkSmuggledNativeFlagList, checkNativeFlagListWith,
    hTwo, ↓reduceIte, List.append_nil, List.mem_cons]
  left; rfl

theorem checkExeShimMoreLinkArgs_exophialSys_clean (scope : String) :
    checkExeShimMoreLinkArgs scope [NonEmptyText.ofLiteral "-lexophial_sys"] = [] := by
  have hSmug : isSingleTokenSmuggledNativeFlag (NonEmptyText.ofLiteral "-lexophial_sys") = false := by decide
  have hSafe : isSafeExeShimLinkFlag (NonEmptyText.ofLiteral "-lexophial_sys") = true := by decide
  simp [checkExeShimMoreLinkArgs, checkNativeFlagListWith, hSmug, hSafe]

private def checkForbiddenPrecompile (scope : String) (mode : PrecompileMode) : List ViolationKind :=
  match mode with
  | .disabled => []
  | .enabled =>
    [mkViol .weakBuildOption scope
      "forbidden `precompileModules`/`precompileLibrary`/`precompileImports = true` (loads compiled native code during elaboration; INV-ARCH-02/08)"]

def rootsOverlap (a b : String) : Bool :=
  a == b || a.startsWith (b ++ ".") || b.startsWith (a ++ ".")

/-- Check all Lake-decoded package and target build options against the closed safe option
    allowlist and structural target invariants. -/
def checkBuildGraphSnapshot (snap : BuildGraphSnapshot) : List ViolationKind :=
  let isShellLib (l : LibTargetSnapshot) : Bool :=
    match snap.shellLib with
    | .named s => l.name == s
    | .unnamed => false
  let isMetaLib (l : LibTargetSnapshot) : Bool :=
    match snap.metaLib with
    | .named m => l.name == m
    | .unnamed => false
  let isTestLib (l : LibTargetSnapshot) : Bool :=
    match snap.testLib with
    | .named t => l.name == t
    | .unnamed => false
  let shellLibs := snap.libs.filter isShellLib
  let metaLibs := snap.libs.filter (fun l => isMetaLib l && !isShellLib l)
  let testLibs := snap.libs.filter (fun l => isTestLib l && !isShellLib l && !isMetaLib l)
  let pureLibs := snap.libs.filter (fun l => !isShellLib l && !isMetaLib l && !isTestLib l)
  let prodExes :=
    match snap.testDriver with
    | .unnamed => snap.exes
    | .named td => snap.exes.filter (fun e => e.name != td)
  let pkgReq :=
    checkRequiredPkgOption snap.pkgLeanOptions "autoImplicit" "false" ++
    checkRequiredPkgOption snap.pkgLeanOptions "relaxedAutoImplicit" "false" ++
    checkRequiredPkgOption snap.pkgLeanOptions "warningAsError" "true" ++
    checkTargetOptionsWeakening "lakefile.toml [package]" snap.pkgLeanOptions ++
    checkLeanArgsWeakening "lakefile.toml [package]" (snap.pkgMoreLeanArgs ++ snap.pkgWeakLeanArgs) ++
    checkForbiddenNativeBuildFlags "lakefile.toml [package]" snap.nativeFlags ++
    checkForbiddenPrecompile "lakefile.toml [package]" snap.pkgPrecompileMode ++
    checkForbiddenNativeFlagList "lakefile.toml [package]" "extraDepTargets" snap.pkgExtraDepTargets ++
    checkForbiddenNativeFlagList "lakefile.toml [package]" "native/plugin/dynlib" snap.pkgNativeExtras
  let libOptViols := snap.libs.foldl (init := []) fun acc l =>
    let scope := s!"[[lean_lib]] {l.name.raw}"
    let baseViols :=
      checkTargetOptionsWeakening scope l.leanOptions ++
      checkLeanArgsWeakening scope (l.moreLeanArgs ++ l.weakLeanArgs) ++
      checkForbiddenPrecompile scope l.precompileMode
    let nativeViols :=
      if isShellLib l then
        -- Shell libraries may link controlled C shims (`moreLeancArgs` / `moreLinkArgs` / `extern_lib`),
        -- while smuggled compiler/linker flags (INV-ARCH-24) and compiler plugins remain forbidden.
        checkSmuggledNativeBuildFlags scope l.nativeFlags ++
        (l.nativeExtras.filter fun x => x.raw.startsWith "plugins:").map fun item =>
          mkViol .weakBuildOption scope s!"forbidden compiler plugin '{item.raw}' on shell library (INV-ARCH-08)"
      else
        checkForbiddenNativeBuildFlags scope l.nativeFlags ++
        checkForbiddenNativeFlagList scope "extraDepTargets" l.extraDepTargets ++
        checkForbiddenNativeFlagList scope "native/plugin/dynlib" l.nativeExtras
    acc ++ baseViols ++ nativeViols
  let exeOptViols := snap.exes.foldl (init := []) fun acc e =>
    let scope := s!"[[lean_exe]] {e.name.raw}"
    let exeNativeViols :=
      match snap.shellLib with
      | .unnamed => checkForbiddenNativeBuildFlags scope e.nativeFlags
      | .named _ =>
        checkForbiddenNativeFlagList scope "moreLeancArgs" e.nativeFlags.moreLeancArgs ++
        checkForbiddenNativeFlagList scope "weakLeancArgs" e.nativeFlags.weakLeancArgs ++
        checkExeShimMoreLinkArgs scope e.nativeFlags.moreLinkArgs ++
        checkForbiddenNativeFlagList scope "weakLinkArgs" e.nativeFlags.weakLinkArgs
    acc ++ checkTargetOptionsWeakening scope e.leanOptions
        ++ checkLeanArgsWeakening scope (e.moreLeanArgs ++ e.weakLeanArgs)
        ++ exeNativeViols
        ++ checkForbiddenPrecompile scope e.precompileMode
        ++ checkForbiddenNativeFlagList scope "native/plugin/dynlib" e.nativeExtras
  let externLibViols :=
    let shellDepSet : Std.HashSet String :=
      shellLibs.foldl (init := {}) fun s l =>
        (l.extraDepTargets ++ l.nativeExtras).foldl (fun s2 x => s2.insert x.raw) s
    snap.externLibs.flatMap fun ex =>
      match snap.shellLib with
      | .unnamed =>
        [mkViol .weakBuildOption s!"[[extern_lib]] {ex.raw}"
          "extern_lib is forbidden without a declared [exophial].shellLib boundary (INV-ARCH-02/08)"]
      | .named _ =>
        if shellDepSet.contains ex.raw ||
           shellLibs.any (fun l => l.nativeExtras.any fun x => x.raw.endsWith (":" ++ ex.raw)) then []
        else
          [mkViol .weakBuildOption s!"[[extern_lib]] {ex.raw}"
            "extern_lib must be scoped explicitly to [exophial].shellLib and cannot link into pure targets (INV-ARCH-02/08)"]
  let libNames := snap.libs.map (·.name.raw)
  let exeNames := snap.exes.map (·.name.raw)
  let tdViols :=
    match snap.testDriver with
    | .unnamed => []
    | .named td =>
      let missingExe :=
        if exeNames.contains td.raw then []
        else [mkViol .invalidBuildGraph "lakefile.toml" s!"testDriver '{td.raw}' does not match any declared [[lean_exe]]"]
      let tdProdExes := snap.exes.filter (fun e => e.name.raw != td.raw)
      let soleExe :=
        if !snap.exes.isEmpty && tdProdExes.isEmpty then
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
    (match snap.metaLib with
     | .unnamed => []
     | .named nm =>
       if libNames.contains nm.raw then []
       else [mkViol .invalidBuildGraph "lakefile.toml" s!"[exophial].metaLib '{nm.raw}' is not a declared [[lean_lib]]"]) ++
    (match snap.testLib with
     | .unnamed => []
     | .named nm =>
       if libNames.contains nm.raw then []
       else [mkViol .invalidBuildGraph "lakefile.toml" s!"[exophial].testLib '{nm.raw}' is not a declared [[lean_lib]]"]) ++
    (let allLibModNames : Std.HashSet String :=
       snap.libs.foldl (init := {}) fun s l => l.modules.foldl (fun s2 m => s2.insert m.raw) s
     snap.emitterLibs.filterMap fun e =>
       if libNames.contains e.raw || allLibModNames.contains e.raw then none
       else some (mkViol .invalidBuildGraph "lakefile.toml"
         s!"[exophial].emitterLibs entry '{e.raw}' is not a declared [[lean_lib]] or module")) ++
    (match snap.inspectionLib, snap.shellLib with
     | .named i, .named s =>
       if i == s then
         [mkViol .invalidBuildGraph "lakefile.toml" s!"[exophial].inspectionLib and shellLib cannot both be '{i.raw}'"]
       else []
     | _, _ => []) ++
    (match snap.metaLib, snap.inspectionLib with
     | .named m, .named i =>
       if m == i then
         [mkViol .invalidBuildGraph "lakefile.toml" s!"[exophial].metaLib and inspectionLib cannot both be '{m.raw}'"]
       else []
     | _, _ => []) ++
    (match snap.metaLib, snap.shellLib with
     | .named m, .named s =>
       if m == s then
         [mkViol .invalidBuildGraph "lakefile.toml" s!"[exophial].metaLib and shellLib cannot both be '{m.raw}'"]
       else []
     | _, _ => []) ++
    (match snap.metaLib, snap.testLib with
     | .named m, .named t =>
       if m == t then
         [mkViol .invalidBuildGraph "lakefile.toml" s!"[exophial].metaLib and testLib cannot both be '{m.raw}'"]
       else []
     | _, _ => []) ++
    (match snap.testLib, snap.inspectionLib with
     | .named t, .named i =>
       if t == i then
         [mkViol .invalidBuildGraph "lakefile.toml" s!"[exophial].testLib and inspectionLib cannot both be '{t.raw}'"]
       else []
     | _, _ => []) ++
    (match snap.testLib, snap.shellLib with
     | .named t, .named s =>
       if t == s then
         [mkViol .invalidBuildGraph "lakefile.toml" s!"[exophial].testLib and shellLib cannot both be '{t.raw}'"]
       else []
     | _, _ => []) ++
    (match snap.testLib, snap.testDriver with
     | .named t, .named td =>
       if t == td then
         [mkViol .invalidBuildGraph "lakefile.toml" s!"[exophial].testLib and testDriver cannot both be '{t.raw}'"]
       else []
     | _, _ => []) ++
    (match snap.chartModule, snap.trampolineModule with
     | .none, .none => []
     | .some cm, .none =>
       [mkViol .invalidBuildGraph "lakefile.toml"
         s!"[exophial].chartModule '{cm.raw}' requires paired [exophial].trampolineModule"]
     | .none, .some tm =>
       [mkViol .invalidBuildGraph "lakefile.toml"
         s!"[exophial].trampolineModule '{tm.raw}' requires paired [exophial].chartModule"]
     | .some cm, .some tm =>
       let needShell :=
         match snap.shellLib with
         | .named _ => []
         | .unnamed =>
           [mkViol .invalidBuildGraph "lakefile.toml"
             s!"[exophial].trampolineModule '{tm.raw}' requires [exophial].shellLib"]
       let shellModSet : Std.HashSet String :=
         shellLibs.foldl (init := {}) fun s l => l.modules.foldl (fun s2 m => s2.insert m.raw) s
       let pureModSet : Std.HashSet String :=
         pureLibs.foldl (init := {}) fun s l => l.modules.foldl (fun s2 m => s2.insert m.raw) s
       let chartInShell :=
         if shellModSet.contains cm.raw then
           [mkViol .invalidBuildGraph cm.raw
             s!"[exophial].chartModule '{cm.raw}' belongs to shellLib instead of pure core"]
         else []
       let trampInPure :=
         if pureModSet.contains tm.raw then
           [mkViol .invalidBuildGraph tm.raw
             s!"[exophial].trampolineModule '{tm.raw}' belongs to pure core instead of shellLib"]
         else []
       let sameMod :=
         if cm == tm then
           [mkViol .invalidBuildGraph "lakefile.toml"
             s!"[exophial].chartModule and trampolineModule cannot both be '{cm.raw}'"]
         else []
       needShell ++ chartInShell ++ trampInPure ++ sameMod)
  let noLibViols :=
    if snap.libs.isEmpty then
      [mkViol .invalidBuildGraph "lakefile.toml" "must declare at least one pure [[lean_lib]] target"]
    else if pureLibs.isEmpty || pureLibs.all (·.modules.isEmpty) then
      [mkViol .invalidBuildGraph "lakefile.toml"
        "emptyPureCore: must declare at least one non-empty pure [[lean_lib]] target (cannot evade inspection with zero pure modules)"]
    else []
  let overlapViols :=
    let shellAndExeModSet : Std.HashSet String :=
      let s1 := shellLibs.foldl (init := {}) fun s l => l.modules.foldl (fun s2 m => s2.insert m.raw) s
      prodExes.foldl (init := s1) fun s e => e.modules.foldl (fun s2 m => s2.insert m.raw) s
    let shellAndExeRoots : List String :=
      (shellLibs.flatMap fun l => l.roots.map (·.raw)) ++ (prodExes.map (·.root.raw))
    let pureVsShellViols := pureLibs.flatMap fun l =>
      let modOverlaps := l.modules.filterMap fun m =>
        if shellAndExeModSet.contains m.raw then
          some (mkViol .invalidBuildGraph l.name.raw
            s!"overlappingLibRoots: pure library '{l.name.raw}' module '{m.raw}' overlaps shell/executable target (INV-ARCH-02/03/08)")
        else none
      let rootOverlaps := l.roots.flatMap fun r =>
        shellAndExeRoots.filterMap fun sr =>
          if rootsOverlap r.raw sr then
            some (mkViol .invalidBuildGraph l.name.raw
              s!"overlappingLibRoots: pure library '{l.name.raw}' root '{r.raw}' overlaps shell/executable root '{sr}' (INV-ARCH-02/03/08)")
          else none
      modOverlaps ++ rootOverlaps
    let (_, crossLibViols) :=
      snap.libs.foldl (init := (({} : Std.HashMap String String), ([] : List ViolationKind))) fun (owner, vs) l =>
        l.modules.foldl (init := (owner, vs)) fun (own, acc) m =>
          match own.get? m.raw with
          | some firstLib =>
            if firstLib == l.name.raw then (own, acc)
            else
              (own, mkViol .invalidBuildGraph l.name.raw
                s!"overlappingLibRoots: module '{m.raw}' belongs to multiple [[lean_lib]] targets ('{firstLib}' and '{l.name.raw}') (INV-ARCH-02/03/08)" :: acc)
          | none => (own.insert m.raw l.name.raw, acc)
    let metaOverlapViols := metaLibs.flatMap fun ml =>
      let otherLibRootOverlaps := (snap.libs.filter (fun ol => ol.name != ml.name)).flatMap fun ol =>
        ml.roots.flatMap fun r =>
          ol.roots.filterMap fun or_ =>
            if rootsOverlap r.raw or_.raw then
              some (mkViol .invalidBuildGraph ml.name.raw
                s!"overlappingLibRoots: metaLib '{ml.name.raw}' root '{r.raw}' overlaps library '{ol.name.raw}' root '{or_.raw}' (INV-ARCH-02/03/08)")
            else none
      let exeOverlaps := snap.exes.flatMap fun e =>
        let rOv := ml.roots.filterMap fun r =>
          if rootsOverlap r.raw e.root.raw then
            some (mkViol .invalidBuildGraph ml.name.raw
              s!"overlappingLibRoots: metaLib '{ml.name.raw}' root '{r.raw}' overlaps executable '{e.name.raw}' root '{e.root.raw}' (INV-ARCH-02/03/08)")
          else none
        let eModSet : Std.HashSet String := e.modules.foldl (fun s m => s.insert m.raw) {}
        let mOv := ml.modules.filterMap fun m =>
          if eModSet.contains m.raw then
            some (mkViol .invalidBuildGraph ml.name.raw
              s!"overlappingLibRoots: metaLib '{ml.name.raw}' module '{m.raw}' overlaps executable '{e.name.raw}' (INV-ARCH-02/03/08)")
          else none
        rOv ++ mOv
      otherLibRootOverlaps ++ exeOverlaps
    let testLibOverlapViols := testLibs.flatMap fun tl =>
      let prodNonMetaLibs := pureLibs ++ shellLibs
      let prodLibRootOverlaps := prodNonMetaLibs.flatMap fun pl =>
        tl.roots.flatMap fun r =>
          pl.roots.filterMap fun pr =>
            if rootsOverlap r.raw pr.raw then
              some (mkViol .invalidBuildGraph tl.name.raw
                s!"overlappingLibRoots: testLib '{tl.name.raw}' root '{r.raw}' overlaps production library '{pl.name.raw}' root '{pr.raw}' (INV-ARCH-02/03/08)")
            else none
      let prodExeOverlaps := prodExes.flatMap fun e =>
        let rOv := tl.roots.filterMap fun r =>
          if rootsOverlap r.raw e.root.raw then
            some (mkViol .invalidBuildGraph tl.name.raw
              s!"overlappingLibRoots: testLib '{tl.name.raw}' root '{r.raw}' overlaps production executable '{e.name.raw}' root '{e.root.raw}' (INV-ARCH-02/03/08)")
          else none
        let eModSet : Std.HashSet String := e.modules.foldl (fun s m => s.insert m.raw) {}
        let mOv := tl.modules.filterMap fun m =>
          if eModSet.contains m.raw then
            some (mkViol .invalidBuildGraph tl.name.raw
              s!"overlappingLibRoots: testLib '{tl.name.raw}' module '{m.raw}' overlaps production executable '{e.name.raw}' (INV-ARCH-02/03/08)")
          else none
        rOv ++ mOv
      prodLibRootOverlaps ++ prodExeOverlaps
    pureVsShellViols ++ metaOverlapViols ++ testLibOverlapViols ++ crossLibViols.reverse
  let orphanViols := snap.orphanLeanFiles.map fun f =>
    mkViol .invalidBuildGraph f.raw
      "orphan .lean source file does not belong to any declared target or testDriver tree"
  pkgReq ++ libOptViols ++ exeOptViols ++ externLibViols ++ tdViols ++ roleViols ++ noLibViols ++ overlapViols ++ orphanViols

private theorem nonEmptyText_beq_self (a : NonEmptyText) : (a == a) = true :=
  beq_self_eq_true a.raw

private theorem nonEmptyText_beq_eq_false {a b : NonEmptyText} (h : a ≠ b) : (a == b) = false := by
  change (a.raw == b.raw) = false
  apply beq_eq_false_iff_ne.mpr
  intro hr
  apply h
  cases a; cases b; cases hr; rfl

/-- Every `BuildGraphSnapshot` whose `[exophial].metaLib` names an undeclared library
    produces an `.invalidBuildGraph` violation. -/
theorem checkBuildGraphSnapshot_unknown_metaLib (snap : BuildGraphSnapshot) (nm : NonEmptyText)
    (hMeta : snap.metaLib = .named nm)
    (hMissing : ∀ l ∈ snap.libs, l.name.raw ≠ nm.raw) :
    ∃ v ∈ checkBuildGraphSnapshot snap, v.tag = .invalidBuildGraph := by
  refine ⟨mkViol .invalidBuildGraph "lakefile.toml"
      s!"[exophial].metaLib '{nm.raw}' is not a declared [[lean_lib]]", ?_, rfl⟩
  simp only [checkBuildGraphSnapshot, List.mem_append]
  left; left; left; right
  left; left; left; left; left; left; left; left; left; left; right
  simp [hMeta]
  exact hMissing

/-- Every `BuildGraphSnapshot` whose `[exophial].testLib` names an undeclared library
    produces an `.invalidBuildGraph` violation. -/
theorem checkBuildGraphSnapshot_unknown_testLib (snap : BuildGraphSnapshot) (nm : NonEmptyText)
    (hTest : snap.testLib = .named nm)
    (hMissing : ∀ l ∈ snap.libs, l.name.raw ≠ nm.raw) :
    ∃ v ∈ checkBuildGraphSnapshot snap, v.tag = .invalidBuildGraph := by
  refine ⟨mkViol .invalidBuildGraph "lakefile.toml"
      s!"[exophial].testLib '{nm.raw}' is not a declared [[lean_lib]]", ?_, rfl⟩
  simp only [checkBuildGraphSnapshot, List.mem_append]
  left; left; left; right
  left; left; left; left; left; left; left; left; left; right
  simp [hTest]
  exact hMissing

/-- Every `BuildGraphSnapshot` where `[exophial].metaLib` collides with `[exophial].shellLib`
    produces an `.invalidBuildGraph` violation. -/
theorem checkBuildGraphSnapshot_metaLib_eq_shellLib (snap : BuildGraphSnapshot) (nm : NonEmptyText)
    (hMeta : snap.metaLib = .named nm) (hShell : snap.shellLib = .named nm) :
    ∃ v ∈ checkBuildGraphSnapshot snap, v.tag = .invalidBuildGraph := by
  refine ⟨mkViol .invalidBuildGraph "lakefile.toml"
      s!"[exophial].metaLib and shellLib cannot both be '{nm.raw}'", ?_, rfl⟩
  simp only [checkBuildGraphSnapshot, List.mem_append]
  left; left; left; right
  left; left; left; left; left; right
  simp [hMeta, hShell, nonEmptyText_beq_self]

/-- Every `BuildGraphSnapshot` where `[exophial].testLib` collides with `[exophial].metaLib`
    produces an `.invalidBuildGraph` violation. -/
theorem checkBuildGraphSnapshot_testLib_eq_metaLib (snap : BuildGraphSnapshot) (nm : NonEmptyText)
    (hMeta : snap.metaLib = .named nm) (hTest : snap.testLib = .named nm) :
    ∃ v ∈ checkBuildGraphSnapshot snap, v.tag = .invalidBuildGraph := by
  refine ⟨mkViol .invalidBuildGraph "lakefile.toml"
      s!"[exophial].metaLib and testLib cannot both be '{nm.raw}'", ?_, rfl⟩
  simp only [checkBuildGraphSnapshot, List.mem_append]
  left; left; left; right
  left; left; left; left; right
  simp [hMeta, hTest, nonEmptyText_beq_self]

/-- Every `BuildGraphSnapshot` where `[exophial].testLib` collides with `testDriver`
    produces an `.invalidBuildGraph` violation. -/
theorem checkBuildGraphSnapshot_testLib_eq_testDriver (snap : BuildGraphSnapshot) (nm : NonEmptyText)
    (hTest : snap.testLib = .named nm) (hTd : snap.testDriver = .named nm) :
    ∃ v ∈ checkBuildGraphSnapshot snap, v.tag = .invalidBuildGraph := by
  refine ⟨mkViol .invalidBuildGraph "lakefile.toml"
      s!"[exophial].testLib and testDriver cannot both be '{nm.raw}'", ?_, rfl⟩
  simp only [checkBuildGraphSnapshot, List.mem_append]
  left; left; left; right
  left; right
  simp [hTest, hTd, nonEmptyText_beq_self]

/-- Every `BuildGraphSnapshot` where a `metaLib` root overlaps any other library's root
    produces an `.invalidBuildGraph` violation. -/
theorem checkBuildGraphSnapshot_metaLib_root_overlap (snap : BuildGraphSnapshot)
    (ml ol : LibTargetSnapshot) (r or_ : NonEmptyText)
    (hMl : ml ∈ snap.libs) (hOl : ol ∈ snap.libs)
    (hMeta : snap.metaLib = .named ml.name) (hNotShell : snap.shellLib ≠ .named ml.name)
    (hDiff : ol.name ≠ ml.name) (hr : r ∈ ml.roots) (hor : or_ ∈ ol.roots)
    (hOv : rootsOverlap r.raw or_.raw = true) :
    ∃ v ∈ checkBuildGraphSnapshot snap, v.tag = .invalidBuildGraph := by
  refine ⟨mkViol .invalidBuildGraph ml.name.raw
      s!"overlappingLibRoots: metaLib '{ml.name.raw}' root '{r.raw}' overlaps library '{ol.name.raw}' root '{or_.raw}' (INV-ARCH-02/03/08)",
      ?_, rfl⟩
  have hNotShellBool : (match snap.shellLib with | .named s => ml.name == s | .unnamed => false) = false := by
    cases hs : snap.shellLib with
    | unnamed => rfl
    | named s =>
      exact nonEmptyText_beq_eq_false (fun hEq => hNotShell (by rw [hs, hEq]))
  have hOlNe : (ol.name != ml.name) = true := by
    change !(ol.name == ml.name) = true
    rw [nonEmptyText_beq_eq_false hDiff]; rfl
  simp only [checkBuildGraphSnapshot, List.mem_append, List.mem_flatMap, List.mem_filter,
    List.mem_filterMap]
  left; right
  left; left; right
  refine ⟨ml, ⟨hMl, ?_⟩, ?_⟩
  · simp [hMeta, nonEmptyText_beq_self, hNotShellBool]
  · left
    exact ⟨ol, ⟨hOl, hOlNe⟩, r, hr, or_, hor, by simp [hOv]⟩

/-- Every `BuildGraphSnapshot` where a `testLib` root overlaps any production library's root
    produces an `.invalidBuildGraph` violation. -/
theorem checkBuildGraphSnapshot_testLib_root_overlap (snap : BuildGraphSnapshot)
    (tl pl : LibTargetSnapshot) (r pr : NonEmptyText)
    (hTl : tl ∈ snap.libs) (hPl : pl ∈ snap.libs)
    (hTest : snap.testLib = .named tl.name)
    (hTlNotShell : snap.shellLib ≠ .named tl.name)
    (hTlNotMeta : snap.metaLib ≠ .named tl.name)
    (hPlNotMeta : snap.metaLib ≠ .named pl.name)
    (hPlNotTest : snap.testLib ≠ .named pl.name)
    (hr : r ∈ tl.roots) (hpr : pr ∈ pl.roots)
    (hOv : rootsOverlap r.raw pr.raw = true) :
    ∃ v ∈ checkBuildGraphSnapshot snap, v.tag = .invalidBuildGraph := by
  refine ⟨mkViol .invalidBuildGraph tl.name.raw
      s!"overlappingLibRoots: testLib '{tl.name.raw}' root '{r.raw}' overlaps production library '{pl.name.raw}' root '{pr.raw}' (INV-ARCH-02/03/08)",
      ?_, rfl⟩
  have hPkgNe : ∀ (p : PackageName) (x : NonEmptyText), p ≠ .named x →
      (match p with | .named s => x == s | .unnamed => false) = false := by
    intro p x h
    cases p with
    | unnamed => rfl
    | named s => exact nonEmptyText_beq_eq_false (fun hEq => h (by rw [hEq]))
  have hTlShell := hPkgNe snap.shellLib tl.name hTlNotShell
  have hTlMeta := hPkgNe snap.metaLib tl.name hTlNotMeta
  have hPlMeta := hPkgNe snap.metaLib pl.name hPlNotMeta
  have hPlTest := hPkgNe snap.testLib pl.name hPlNotTest
  simp only [checkBuildGraphSnapshot, List.mem_append, List.mem_flatMap, List.mem_filter,
    List.mem_filterMap]
  left; right
  left; right
  refine ⟨tl, ⟨hTl, ?_⟩, ?_⟩
  · simp [hTest, nonEmptyText_beq_self, hTlShell, hTlMeta]
  · left
    refine ⟨pl, ?_, r, hr, pr, hpr, by simp [hOv]⟩
    cases _hPlShell : (match snap.shellLib with | .named s => pl.name == s | .unnamed => false)
    · left; exact ⟨hPl, by simp [hPlMeta, hPlTest]⟩
    · right; exact ⟨hPl, rfl⟩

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
  let isMetaLib (l : LibTargetSnapshot) : Bool :=
    match snap.metaLib with
    | .named m => l.name == m
    | .unnamed => false
  let isTestLib (l : LibTargetSnapshot) : Bool :=
    match snap.testLib with
    | .named t => l.name == t
    | .unnamed => false
  let shellLibs := snap.libs.filter isShellLib
  let inspLibs := snap.libs.filter (fun l => isInspLib l && !isShellLib l)
  let metaLibs := snap.libs.filter (fun l => isMetaLib l && !isShellLib l && !isInspLib l)
  let testLibs := snap.libs.filter (fun l => isTestLib l && !isShellLib l && !isInspLib l && !isMetaLib l)
  let domainLibs := snap.libs.filter (fun l => !isShellLib l && !isInspLib l && !isMetaLib l && !isTestLib l)
  let prodExes :=
    match snap.testDriver with
    | .unnamed => snap.exes
    | .named td => snap.exes.filter (fun e => e.name != td)
  let testDriverExes : List ExeTargetSnapshot :=
    match snap.testDriver with
    | .unnamed => []
    | .named td => snap.exes.filter (fun (e : ExeTargetSnapshot) => e.name == td)
  let prodRootPrefixes : List String :=
    ((domainLibs ++ inspLibs ++ shellLibs ++ metaLibs).map (fun l => l.roots.map (·.raw))).flatten ++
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
  let testLibModSet : Std.HashSet String :=
    testLibs.foldl (init := {}) fun s l =>
      l.modules.foldl (fun s2 m => s2.insert m.raw) s
  let testLibRootPrefixes : List String :=
    (testLibs.map (fun l => l.roots.map (·.raw))).flatten
  let isTestLibModule (modStr : String) : Bool :=
    testLibModSet.contains modStr ||
    testLibRootPrefixes.any fun r => !r.isEmpty && (modStr == r || modStr.startsWith (r ++ "."))
  let isTestModule (modStr : String) : Bool :=
    isTestNamespace modStr || isTestLibModule modStr
  let shellModSet : Std.HashSet String :=
    shellLibs.foldl (init := {}) fun s l =>
      l.modules.foldl (fun s2 m => s2.insert m.raw) s
  let metaLibModSet : Std.HashSet String :=
    metaLibs.foldl (init := {}) fun s l =>
      l.modules.foldl (fun s2 m => s2.insert m.raw) s
  let metaLibRootPrefixes : List String :=
    (metaLibs.map (fun l => l.roots.map (·.raw))).flatten
  let isDeclaredMetaModule (modStr : String) : Bool :=
    metaLibModSet.contains modStr ||
    metaLibRootPrefixes.any fun r => !r.isEmpty && (modStr == r || modStr.startsWith (r ++ "."))
  let depShellModSet : Std.HashSet String :=
    snap.depShellModules.foldl (init := {}) fun s m => s.insert m.raw
  let isDepShellModule (modStr : String) : Bool :=
    depShellModSet.contains modStr ||
    snap.depShellRoots.any fun r => modStr == r.raw || modStr.startsWith (r.raw ++ ".")
  let exeModSet : Std.HashSet String :=
    prodExes.foldl (init := {}) fun s e =>
      e.modules.foldl (fun s2 m => s2.insert m.raw) s
  let domainSeeds := (domainLibs.map (·.modules)).flatten.map (fun m => m.raw.toName)
  let inspSeeds := (inspLibs.map (·.modules)).flatten.map (fun m => m.raw.toName)
  let metaSeeds := (metaLibs.map (·.modules)).flatten.map (fun m => m.raw.toName)
  let testSeeds := (testLibs.map (·.modules)).flatten.map (fun m => m.raw.toName)
  let declaredPureSeedSet : Std.HashSet String :=
    (domainSeeds ++ inspSeeds).foldl (init := {}) fun s n => s.insert n.toString
  let seedOverlapViols : List ViolationKind :=
    (domainSeeds ++ inspSeeds).filterMap fun n =>
      let s := n.toString
      if shellModSet.contains s || exeModSet.contains s || isDepShellModule s ||
         metaLibModSet.contains s || testLibModSet.contains s then
        some (mkViol .invalidBuildGraph s
          s!"overlappingLibRoots: declared pure module '{s}' also belongs to shell/meta/test/executable target (INV-ARCH-02/03/08)")
      else none
  let shellAndExeSeeds := ((shellLibs.map (·.modules)).flatten ++ (prodExes.map (·.modules)).flatten).map (fun m => m.raw.toName)
  let domainClosure := transitiveLocalModules env sysrootModules domainSeeds
  let inspClosure := transitiveLocalModules env sysrootModules inspSeeds
  let metaClosure := transitiveLocalModules env sysrootModules metaSeeds
  let shellAndExeClosure := transitiveLocalModules env sysrootModules shellAndExeSeeds
  let testClosure := transitiveLocalModules env sysrootModules testSeeds
  let isNonPureTarget (s : String) : Bool :=
    !declaredPureSeedSet.contains s &&
    (shellModSet.contains s || exeModSet.contains s || isDepShellModule s ||
     isDeclaredMetaModule s || isTestModule s)
  -- Check import boundaries on every module in domainClosure, inspClosure, metaClosure, and shellAndExeClosure
  let checkPureImport (allowLean : Bool) (modName : Name) (acc : List ViolationKind) : List ViolationKind :=
    if isNonPureTarget modName.toString then acc
    else
      match envModuleImports env modName with
      | none =>
        mkViol .unresolvedConstant modName.toString "module missing from elaborated Lean.Environment header" :: acc
      | some imps =>
        imps.foldl (init := acc) fun a imp =>
          let impStr := imp.toString
          if isDeclaredMetaModule impStr then
            mkViol .pureImportsShell modName.toString s!"INV-ARCH-01: pure module imports metaLib module '{impStr}'" :: a
          else if shellModSet.contains impStr || exeModSet.contains impStr || isDepShellModule impStr || isTestModule impStr then
            mkViol .pureImportsShell modName.toString s!"pure module imports shell/test/executable module '{impStr}' (INV-ARCH-01)" :: a
          else if !allowLean && isLeanCompilerModule imp then
            mkViol .pureImportsLeanCompiler modName.toString s!"domain pure module imports Lean/Lake compiler module '{impStr}'" :: a
          else if allowLean && (impStr == "Lake" || impStr.startsWith "Lake.") then
            mkViol .pureImportsShell modName.toString s!"inspection pure module imports Lake module '{impStr}'" :: a
          else a
  let checkShellImport (modName : Name) (acc : List ViolationKind) : List ViolationKind :=
    if domainClosure.contains modName || inspClosure.contains modName ||
       isDeclaredMetaModule modName.toString || isTestModule modName.toString then acc
    else
      match envModuleImports env modName with
      | none => acc
      | some imps =>
        imps.foldl (init := acc) fun a imp =>
          let impStr := imp.toString
          if isTestModule impStr then
            mkViol .invalidBuildGraph modName.toString
              s!"production shell/executable module imports test module '{impStr}' (INV-TEST-02)" :: a
          else a
  let checkMetaImport (modName : Name) (acc : List ViolationKind) : List ViolationKind :=
    if domainClosure.contains modName || inspClosure.contains modName || isTestModule modName.toString then acc
    else
      match envModuleImports env modName with
      | none => acc
      | some imps =>
        imps.foldl (init := acc) fun a imp =>
          let impStr := imp.toString
          if isTestModule impStr then
            mkViol .invalidBuildGraph modName.toString
              s!"metaLib module imports test module '{impStr}' (INV-TEST-02)" :: a
          else a
  let importViols :=
    metaClosure.foldl (fun acc m => checkMetaImport m acc)
      (shellAndExeClosure.foldl (fun acc m => checkShellImport m acc)
        (domainClosure.foldl (fun acc m => checkPureImport false m acc)
          (inspClosure.foldl (fun acc m => checkPureImport true m acc) [])))
  -- Declared pure seeds are NEVER silently dropped even if they overlap shell/exe targets;
  -- only non-seed shell/exe/dep-shell/meta/test modules reached strictly via an already-flagged
  -- illegal `pureImportsShell` import edge are omitted from `pureMods`.
  let nameSetToNE (ns : NameSet) : List NonEmptyText :=
    ns.foldl (init := []) fun acc n =>
      let s := n.toString
      if isNonPureTarget s then acc
      else match NonEmptyText.parse s with
        | .ok ne => ne :: acc
        | .error _ => acc
  let domainMods := dedupNonEmpty (nameSetToNE domainClosure)
  let inspMods := dedupNonEmpty (nameSetToNE inspClosure)
  let pureMods := dedupNonEmpty (domainMods ++ inspMods)
  let emptyPureViols : List ViolationKind :=
    if pureMods.isEmpty then
      [mkViol .invalidBuildGraph "lakefile.toml"
        "emptyPureCore: resolved pure core module set is empty (zero pure modules to inspect)"]
    else []
  let pureModSet : Std.HashSet String := pureMods.foldl (fun s m => s.insert m.raw) {}
  let metaTransitiveMods : List NonEmptyText :=
    metaClosure.foldl (init := []) fun acc n =>
      let s := n.toString
      if pureModSet.contains s || shellModSet.contains s || exeModSet.contains s ||
         isDepShellModule s || isTestModule s then acc
      else match NonEmptyText.parse s with
        | .ok ne => ne :: acc
        | .error _ => acc
  let metaMods := dedupNonEmpty ((metaLibs.map (·.modules)).flatten ++ metaTransitiveMods)
  let metaModSet : Std.HashSet String := metaMods.foldl (fun s m => s.insert m.raw) {}
  let shellTransitiveMods : List NonEmptyText :=
    shellAndExeClosure.foldl (init := []) fun acc n =>
      let s := n.toString
      if pureModSet.contains s || metaModSet.contains s || isTestModule s then acc
      else match NonEmptyText.parse s with
        | .ok ne => ne :: acc
        | .error _ => acc
  let shellAndExeMods := dedupNonEmpty
    ((shellLibs.map (·.modules)).flatten ++ (prodExes.map (·.modules)).flatten ++ shellTransitiveMods)
  let shellAndExeModSet : Std.HashSet String := shellAndExeMods.foldl (fun s m => s.insert m.raw) {}
  let testTransitiveMods : List NonEmptyText :=
    testClosure.foldl (init := []) fun acc n =>
      let s := n.toString
      if pureModSet.contains s || metaModSet.contains s || shellAndExeModSet.contains s then acc
      else match NonEmptyText.parse s with
        | .ok ne => ne :: acc
        | .error _ => acc
  let testMods := dedupNonEmpty ((testLibs.map (·.modules)).flatten ++ testTransitiveMods)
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
    violations            := seedOverlapViols ++ emptyPureViols ++ importViols
    metaLibs              := metaLibs
    testLibs              := testLibs
    metaModules           := metaMods
    testModules           := testMods }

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

/-- Unconditional structural escape hatches / panics / filesystem probes banned EVERYWHERE
    (pure core, inspection libs, shell, metaLib, executables — NEVER relaxed, even on
    kernel-proved `CoreObligation` targets):
    - Any constant whose last component contains `!` (`head!`, `get!`, `get!Internal`, `getElem!`,
      `pos!`, `panic!`, `unreachable!`, `assert!`, ...) — one class, not a list of spellings.
    - `panic`, `panicCore`, `panicWithPos`, `panicWithPosWithDecl`, `outOfBounds`,
      `System.FilePath.pathExists`, `System.FilePath.isDir`. -/
def isUnconditionalEscapeHatch (n : Name) : Bool :=
  n == ``System.FilePath.pathExists ||
  n == ``System.FilePath.isDir ||
  n == ``panic ||
  n == ``panicCore ||
  n == ``panicWithPos ||
  n == ``panicWithPosWithDecl ||
  n == `outOfBounds ||
  match n with
  | .str _ last => last.toList.contains '!'
  | _ => false

/-- Benign total-fallback accessors (strictly panic-free default-returning helpers):
    - Any constant whose last component is `getD` (`Option.getD`, `List.getD`, `Array.getD`,
      `Std.HashMap.getD`, ...).
    - `List.headD`, `List.getLastD`, `Option.getDM`.
    Forbidden across all unproved pure core, inspection libs, shell, metaLib, and executables;
    relaxed ONLY on `coreLib` target functions kernel-proved by a standard-axiom `CoreObligation`
    certificate theorem in the same compiled `Lean.Environment`. -/
def isBenignTotalFallback (n : Name) : Bool :=
  n == `List.headD ||
  n == `List.getLastD ||
  n == `Option.getDM ||
  match n with
  | .str _ last => last == "getD"
  | _ => false

/-- Structural escape-hatch / fallback / panic ban across ALL unproved production code:
    disjoint union of `isUnconditionalEscapeHatch` and `isBenignTotalFallback`. -/
def isForbiddenEscapeHatch (n : Name) : Bool :=
  isUnconditionalEscapeHatch n || isBenignTotalFallback n

/-- Scoped escape-hatch predicate: when `isProvedCoreTarget = true` (exclusively for
    kernel-proved `CoreObligation` targets in `coreLib`), ONLY `isBenignTotalFallback` is relaxed;
    `isUnconditionalEscapeHatch` remains unconditionally forbidden everywhere. -/
def isForbiddenEscapeHatchFor (isProvedCoreTarget : Bool) (n : Name) : Bool :=
  if isProvedCoreTarget then isUnconditionalEscapeHatch n else isForbiddenEscapeHatch n

/-- `isUnconditionalEscapeHatch` and `isBenignTotalFallback` are structurally disjoint:
    no constant can ever belong to both classes. -/
theorem isUnconditionalEscapeHatch_and_benign_disjoint (n : Name)
    (h : isUnconditionalEscapeHatch n = true) :
    isBenignTotalFallback n = false := by
  cases hB : isBenignTotalFallback n with
  | false => rfl
  | true =>
    exfalso
    unfold isBenignTotalFallback at hB
    simp only [Bool.or_eq_true, beq_iff_eq] at hB
    rcases hB with ((h1 | h2) | h3) | h4
    · subst h1
      have hF : isUnconditionalEscapeHatch `List.headD = false := rfl
      rw [hF] at h; cases h
    · subst h2
      have hF : isUnconditionalEscapeHatch `List.getLastD = false := rfl
      rw [hF] at h; cases h
    · subst h3
      have hF : isUnconditionalEscapeHatch `Option.getDM = false := rfl
      rw [hF] at h; cases h
    · cases n with
      | anonymous => cases h4
      | num _ _ => cases h4
      | str p last =>
        have hEq : last = "getD" := eq_of_beq h4
        subst hEq
        have hBang : ("getD" : String).toList.contains '!' = false := rfl
        unfold isUnconditionalEscapeHatch at h
        simp only [hBang, Bool.or_false, Bool.or_eq_true, beq_iff_eq, Name.str.injEq] at h
        rcases h with (((((⟨_, hc⟩ | ⟨_, hc⟩) | ⟨_, hc⟩) | ⟨_, hc⟩) | ⟨_, hc⟩) | ⟨_, hc⟩) | ⟨_, hc⟩ <;>
          exact absurd hc (by decide)

/-- Unconditional escape hatches (`!`, `panic*`, `outOfBounds`, `pathExists`, `isDir`) are NEVER
    relaxed, even on kernel-proved `CoreObligation` targets. -/
theorem unconditionalEscapeHatch_never_relaxed (isProved : Bool) (n : Name)
    (h : isUnconditionalEscapeHatch n = true) :
    isForbiddenEscapeHatchFor isProved n = true := by
  cases isProved <;> simp [isForbiddenEscapeHatchFor, isForbiddenEscapeHatch, h]

/-- Benign total-fallback helpers are relaxed strictly when `isProvedCoreTarget = true`. -/
theorem proved_relaxes_only_benign (n : Name)
    (h : isBenignTotalFallback n = true) :
    isForbiddenEscapeHatchFor true n = false := by
  simp only [isForbiddenEscapeHatchFor, ↓reduceIte]
  cases hU : isUnconditionalEscapeHatch n with
  | false => rfl
  | true =>
    have hDisj := isUnconditionalEscapeHatch_and_benign_disjoint n hU
    rw [h] at hDisj
    cases hDisj

/-- Soundness of scoped relaxation: any constant previously forbidden by `isForbiddenEscapeHatch`
    that is allowed by `isForbiddenEscapeHatchFor` MUST be on a kernel-proved `coreLib` target
    (`isProved = true`), MUST be a benign total fallback (`isBenignTotalFallback n = true`), and
    is NEVER an unconditional escape hatch (`isUnconditionalEscapeHatch n = false`). -/
theorem relaxed_implies_proved_and_benign (isProved : Bool) (n : Name)
    (hForb : isForbiddenEscapeHatch n = true)
    (hAllowed : isForbiddenEscapeHatchFor isProved n = false) :
    isProved = true ∧ isBenignTotalFallback n = true ∧ isUnconditionalEscapeHatch n = false := by
  cases isProved with
  | false =>
    simp [isForbiddenEscapeHatchFor, hForb] at hAllowed
  | true =>
    simp only [isForbiddenEscapeHatchFor, ↓reduceIte] at hAllowed
    unfold isForbiddenEscapeHatch at hForb
    rw [hAllowed, Bool.false_or] at hForb
    exact ⟨rfl, hForb, hAllowed⟩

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

/-- Spine-only structural weight ignoring binder domains (`dom` of `.lam`/`.forallE` and `ty` of
    `.letE`). Used by spine-only reducers (`isSortGo`, `hasHigherTypeSortGo`, `whnfForallGo`,
    `isDataFieldTypeGo`) so dead occurrences of a recursor `motive` inside earlier branch binder
    domains (such as `Option.casesOn`, `List.casesOn`, `Nat.casesOn`) never prevent instantiating
    `motive` into the live return spine `motive t`. -/
private def spineWeight (ws : List Nat) : Expr → Nat
  | .bvar k => 1 + (match ws[k]? with | some w => w | none => 0)
  | .app f a => 2 + spineWeight ws f + spineWeight ws a
  | .lam _ _ b _ => 2 + spineWeight (1 :: ws) b
  | .forallE _ _ b _ => 2 + spineWeight (1 :: ws) b
  | .letE _ _ v b _ =>
    let wv := spineWeight ws v
    2 + wv + spineWeight (wv :: ws) b
  | .mdata _ e => 1 + spineWeight ws e
  | .proj _ _ s => 2 + spineWeight ws s
  | _ => 1

private def ValEnv.spineWeights : ValEnv → List Nat
  | .nil => []
  | .val v ve rest => spineWeight ve.spineWeights v :: rest.spineWeights
  | .binder _ _ rest => 1 :: rest.spineWeights

private theorem ValEnv.lookup_val_spineWeight {env : ValEnv} {k : Nat} {v : Expr} {ve : ValEnv}
    (h : env.lookup k = .boundVal v ve) :
    env.spineWeights[k]? = some (spineWeight ve.spineWeights v) := by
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

private def spineFrameWeight : ElimFrame → Nat
  | .app a ae => 1 + spineWeight ae.spineWeights a
  | .proj _ => 1

private def spineStackWeight : List ElimFrame → Nat
  | [] => 0
  | f :: rest => spineFrameWeight f + spineStackWeight rest

private def spineTotalWeight (locals : ValEnv) (expr : Expr) (stack : List ElimFrame) : Nat :=
  spineWeight locals.spineWeights expr + spineStackWeight stack

private def spineAppsWeight : List (Expr × ValEnv) → Nat
  | [] => 0
  | (a, ae) :: rest => 1 + spineWeight ae.spineWeights a + spineAppsWeight rest

private theorem splitLeadingApps_spineWeight (stack : List ElimFrame) :
    spineAppsWeight (splitLeadingApps stack).1 + spineStackWeight (splitLeadingApps stack).2 =
      spineStackWeight stack := by
  induction stack with
  | nil => rfl
  | cons f rest ih =>
    cases f with
    | app a ae =>
      simp only [splitLeadingApps, spineAppsWeight, spineStackWeight, spineFrameWeight]
      omega
    | proj tag =>
      simp only [splitLeadingApps, spineAppsWeight, spineStackWeight, spineFrameWeight]
      omega

private theorem mem_spineAppsWeight_lt {apps : List (Expr × ValEnv)} {a : Expr} {ae : ValEnv}
    (h : (a, ae) ∈ apps) : spineWeight ae.spineWeights a < spineAppsWeight apps := by
  induction apps with
  | nil => cases h
  | cons hd tl ih =>
    simp only [spineAppsWeight]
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

/-- Lower bound on the numeric universe level of `l` (0 for `Prop` or uninstantiated params,
    1 for `Type 0`, `≥ 2` for `Type (u + 1)` where types and type-carrying inductives live). -/
private def levelMinNat : Level → Nat
  | .zero => 0
  | .succ l => levelMinNat l + 1
  | .max a b => max (levelMinNat a) (levelMinNat b)
  | .imax a b =>
    let mb := levelMinNat b
    if mb == 0 then 0 else max (levelMinNat a) mb
  | .param _ => 0
  | .mvar _ => 0

/-- Closed sort-level predicate for `isSortGo` (zero raw `Bool` flags). -/
private inductive SortPred where
  | anySort
  | nonPropSort
  | higherType

private def sortPredMatches : SortPred → Level → Bool
  | .anySort, _ => true
  | .nonPropSort, u => !levelIsProp u
  | .higherType, u => levelMinNat u ≥ 2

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

/-- Determine whether `(expr, locals)` applied to `stack` reduces to a sort matching `pred`.
    Instantiates universe level parameters when unfolding `.defnInfo`, instantiates `forallE` and
    `lam` arguments from `stack`, resolves `bvar`/`letE`/`proj` via `ValEnv`, and unfolds
    `.defnInfo` constants without duplicating work. Terminates structurally on
    `(m.size - |unfolded|, totalWeight locals expr stack)`. -/
private def isSortGo (pred : SortPred) (m : Std.HashMap Name ConstantInfo) (unfolded : List Name)
    (hnd : unfolded.Nodup) (hsub : ∀ n ∈ unfolded, n ∈ m)
    (locals : ValEnv) (expr : Expr) (stack : List ElimFrame) : Bool :=
  match expr with
  | .sort u => sortPredMatches pred u
  | .mdata _ inner =>
    isSortGo pred m unfolded hnd hsub locals inner stack
  | .app f a =>
    isSortGo pred m unfolded hnd hsub locals f (.app a locals :: stack)
  | .proj structName idx s =>
    isSortGo pred m unfolded hnd hsub locals s (.proj (.num structName idx) :: stack)
  | .letE _ _ val body _ =>
    isSortGo pred m unfolded hnd hsub (.val val locals locals) body stack
  | .bvar k =>
    match hlk : locals.lookup k with
    | .boundVal v ve =>
      have hwt : locals.spineWeights[k]? = some (spineWeight ve.spineWeights v) := ValEnv.lookup_val_spineWeight hlk
      have hlt : spineTotalWeight ve v stack < spineTotalWeight locals (.bvar k) stack := by
        simp only [spineTotalWeight, spineWeight, hwt]; omega
      isSortGo pred m unfolded hnd hsub ve v stack
    | .boundBinder _ _ _ | .freeVar => false
  | .lam _ dom body _ =>
    match stack with
    | .app a ae :: rest =>
      let nextEnv := ValEnv.val a ae locals
      if hlt : spineTotalWeight nextEnv body rest < spineTotalWeight locals (.lam .anonymous dom body .default) (.app a ae :: rest) then
        isSortGo pred m unfolded hnd hsub nextEnv body rest
      else
        isSortGo pred m unfolded hnd hsub (.binder dom locals locals) body rest
    | [] =>
      isSortGo pred m unfolded hnd hsub (.binder dom locals locals) body []
    | .proj _ :: _ => false
  | .forallE _ dom body _ =>
    match stack with
    | .app a ae :: rest =>
      let nextEnv := ValEnv.val a ae locals
      if hlt : spineTotalWeight nextEnv body rest < spineTotalWeight locals (.forallE .anonymous dom body .default) (.app a ae :: rest) then
        isSortGo pred m unfolded hnd hsub nextEnv body rest
      else
        isSortGo pred m unfolded hnd hsub (.binder dom locals locals) body rest
    | [] =>
      isSortGo pred m unfolded hnd hsub (.binder dom locals locals) body []
    | .proj _ :: _ => false
  | .const nm lvls =>
    match hfind : m[nm]? with
    | some (.ctorInfo cv) =>
      let hsw := splitLeadingApps_spineWeight stack
      match hsp : splitLeadingApps stack with
      | (apps, .proj (.num _ idx) :: afterProj) =>
        match hget : apps[cv.numParams + idx]? with
        | some (fa, fe) =>
          have hmem : (fa, fe) ∈ apps := List.mem_of_getElem? hget
          have hfa : spineWeight fe.spineWeights fa < spineAppsWeight apps := mem_spineAppsWeight_lt hmem
          have hlt : spineTotalWeight fe fa afterProj < spineTotalWeight locals (.const nm lvls) stack := by
            rw [hsp] at hsw
            simp only [spineTotalWeight, spineWeight, spineStackWeight, spineFrameWeight] at hsw ⊢
            omega
          isSortGo pred m unfolded hnd hsub fe fa afterProj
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
        isSortGo pred m (nm :: unfolded) hnd' hsub' .nil (dv.value.instantiateLevelParams dv.levelParams lvls) stack
      else false
    | _ => false
  | _ => false
termination_by (m.size - unfolded.length, spineTotalWeight locals expr stack)
decreasing_by
  all_goals simp_wf
  all_goals first
    | exact Prod.Lex.left _ _ (unfold_measure_lt hnd hsub ‹_› ‹_›)
    | exact Prod.Lex.right _ ‹_›
    | exact Prod.Lex.right _ (by simp_all [spineTotalWeight, spineWeight, spineStackWeight, spineFrameWeight, ValEnv.spineWeights]; try omega)

private def isTypeSortInEnv (m : Std.HashMap Name ConstantInfo) (locals : ValEnv) (e : Expr)
    (stack : List ElimFrame := []) : Bool :=
  isSortGo .nonPropSort m [] List.nodup_nil (fun _ h => nomatch h) locals e stack

private def isTypeSortMap (m : Std.HashMap Name ConstantInfo) (e : Expr) : Bool :=
  isTypeSortInEnv m .nil e []

private def isTypeFormerDomainInEnv (m : Std.HashMap Name ConstantInfo) (locals : ValEnv) (dom : Expr) : Bool :=
  isSortGo .anySort m [] List.nodup_nil (fun _ h => nomatch h) locals dom []

private def isHigherSortInEnv (m : Std.HashMap Name ConstantInfo) (locals : ValEnv) (e : Expr)
    (stack : List ElimFrame := []) : Bool :=
  isSortGo .higherType m [] List.nodup_nil (fun _ h => nomatch h) locals e stack

/-- Determine whether `(expr, locals)` applied to `stack` is a type living in a higher universe
    (`Sort l` with `levelMinNat l ≥ 2`, i.e., `Type 1` or higher) — the exact Lean CIC class of
    every type that can package or return a `Type` (such as `PProd Type Type`, `Prod Type Type`,
    `List Type`, `Option Type`, `Sigma (fun _ => Type)`, `Subtype (fun T : Type => ...)`, or any
    custom `structure Box where ty : Type`). Ordinary data types (`Nat`, `Bool`, `Fin 5`,
    `BEq Key`, `List Nat`) live in `Sort 1` (`Type 0`) and return `false`. -/
private def hasHigherTypeSortGo (m : Std.HashMap Name ConstantInfo) (unfolded : List Name)
    (hnd : unfolded.Nodup) (hsub : ∀ n ∈ unfolded, n ∈ m)
    (locals : ValEnv) (expr : Expr) (stack : List ElimFrame) : Bool :=
  match expr with
  | .sort u => levelMinNat u ≥ 1
  | .mdata _ inner => hasHigherTypeSortGo m unfolded hnd hsub locals inner stack
  | .app f a => hasHigherTypeSortGo m unfolded hnd hsub locals f (.app a locals :: stack)
  | .proj structName idx s =>
    hasHigherTypeSortGo m unfolded hnd hsub locals s (.proj (.num structName idx) :: stack)
  | .letE _ _ val body _ =>
    hasHigherTypeSortGo m unfolded hnd hsub (.val val locals locals) body stack
  | .forallE _ dom body _ =>
    match stack with
    | .app a ae :: rest =>
      let nextEnv := ValEnv.val a ae locals
      if hlt : spineTotalWeight nextEnv body rest < spineTotalWeight locals (.forallE .anonymous dom body .default) (.app a ae :: rest) then
        hasHigherTypeSortGo m unfolded hnd hsub nextEnv body rest
      else
        hasHigherTypeSortGo m unfolded hnd hsub (.binder dom locals locals) body rest
    | [] =>
      hasHigherTypeSortGo m unfolded hnd hsub (.binder dom locals locals) body []
    | .proj _ :: _ => false
  | .lam _ dom body _ =>
    match stack with
    | .app a ae :: rest =>
      let nextEnv := ValEnv.val a ae locals
      if hlt : spineTotalWeight nextEnv body rest < spineTotalWeight locals (.lam .anonymous dom body .default) (.app a ae :: rest) then
        hasHigherTypeSortGo m unfolded hnd hsub nextEnv body rest
      else
        hasHigherTypeSortGo m unfolded hnd hsub (.binder dom locals locals) body rest
    | [] =>
      hasHigherTypeSortGo m unfolded hnd hsub (.binder dom locals locals) body []
    | .proj _ :: _ => false
  | .bvar k =>
    match hlk : locals.lookup k with
    | .boundVal v ve =>
      have hwt : locals.spineWeights[k]? = some (spineWeight ve.spineWeights v) := ValEnv.lookup_val_spineWeight hlk
      have hlt : spineTotalWeight ve v stack < spineTotalWeight locals (.bvar k) stack := by
        simp only [spineTotalWeight, spineWeight, hwt]; omega
      hasHigherTypeSortGo m unfolded hnd hsub ve v stack
    | .boundBinder ty te _ =>
      match splitLeadingApps stack with
      | (_, .proj (.num structName idx) :: afterProj) =>
        match structFieldType? m structName idx with
        | some fty => isHigherSortInEnv m .nil fty afterProj
        | none => false
      | _ => isHigherSortInEnv m te ty stack
    | .freeVar => false
  | .const nm lvls =>
    let hsw := splitLeadingApps_spineWeight stack
    match hsp : splitLeadingApps stack with
    | (apps, .proj (.num structName idx) :: afterProj) =>
      match hfind : m[nm]? with
      | some (.ctorInfo cv) =>
        match hget : apps[cv.numParams + idx]? with
        | some (fa, fe) =>
          have hmem : (fa, fe) ∈ apps := List.mem_of_getElem? hget
          have hfa : spineWeight fe.spineWeights fa < spineAppsWeight apps := mem_spineAppsWeight_lt hmem
          have hlt : spineTotalWeight fe fa afterProj < spineTotalWeight locals (.const nm lvls) stack := by
            rw [hsp] at hsw
            simp only [spineTotalWeight, spineWeight, spineStackWeight, spineFrameWeight] at hsw ⊢
            omega
          hasHigherTypeSortGo m unfolded hnd hsub fe fa afterProj
        | none => false
      | some (.defnInfo dv) =>
        if hnot : nm ∉ unfolded then
          have hmem : nm ∈ m := (Std.HashMap.getElem?_eq_some_iff.mp hfind).1
          have hnd' : (nm :: unfolded).Nodup := List.nodup_cons.mpr ⟨hnot, hnd⟩
          have hsub' : ∀ n ∈ nm :: unfolded, n ∈ m := fun n hn =>
            match List.mem_cons.mp hn with
            | .inl h => h ▸ hmem
            | .inr h => hsub n h
          hasHigherTypeSortGo m (nm :: unfolded) hnd' hsub' .nil
            (dv.value.instantiateLevelParams dv.levelParams lvls) stack
        else false
      | _ =>
        match structFieldType? m structName idx with
        | some fty => isHigherSortInEnv m .nil fty afterProj
        | none => false
    | (_, _) =>
      match m[nm]? with
      | some ci => isHigherSortInEnv m .nil (ci.instantiateTypeLevelParams lvls) stack
      | none => false
  | _ => false
termination_by (m.size - unfolded.length, spineTotalWeight locals expr stack)
decreasing_by
  all_goals simp_wf
  all_goals first
    | exact Prod.Lex.left _ _ (unfold_measure_lt hnd hsub ‹_› ‹_›)
    | exact Prod.Lex.right _ ‹_›
    | exact Prod.Lex.right _ (by simp_all [spineTotalWeight, spineWeight, spineStackWeight, spineFrameWeight, ValEnv.spineWeights]; try omega)

private def isTypeCarryingDomainInEnv (m : Std.HashMap Name ConstantInfo) (locals : ValEnv) (dom : Expr) : Bool :=
  isTypeSortInEnv m locals dom ||
  hasHigherTypeSortGo m [] List.nodup_nil (fun _ h => nomatch h) locals dom []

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
      if hlt : spineTotalWeight nextEnv body rest < spineTotalWeight locals (.forallE .anonymous dom body .default) (.app a ae :: rest) then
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
      have hwt : locals.spineWeights[k]? = some (spineWeight ve.spineWeights v) := ValEnv.lookup_val_spineWeight hlk
      have hlt : spineTotalWeight ve v stack < spineTotalWeight locals (.bvar k) stack := by
        simp only [spineTotalWeight, spineWeight, hwt]; omega
      whnfForallGo m unfolded hnd hsub ve v stack
    | .boundBinder _ _ _ | .freeVar => none
  | .lam _ dom body _ =>
    match stack with
    | .app a ae :: rest =>
      let nextEnv := ValEnv.val a ae locals
      if hlt : spineTotalWeight nextEnv body rest < spineTotalWeight locals (.lam .anonymous dom body .default) (.app a ae :: rest) then
        whnfForallGo m unfolded hnd hsub nextEnv body rest
      else
        whnfForallGo m unfolded hnd hsub (.binder dom locals locals) body rest
    | _ => none
  | .const nm lvls =>
    match hfind : m[nm]? with
    | some (.ctorInfo cv) =>
      let hsw := splitLeadingApps_spineWeight stack
      match hsp : splitLeadingApps stack with
      | (apps, .proj (.num _ idx) :: afterProj) =>
        match hget : apps[cv.numParams + idx]? with
        | some (fa, fe) =>
          have hmem : (fa, fe) ∈ apps := List.mem_of_getElem? hget
          have hfa : spineWeight fe.spineWeights fa < spineAppsWeight apps := mem_spineAppsWeight_lt hmem
          have hlt : spineTotalWeight fe fa afterProj < spineTotalWeight locals (.const nm lvls) stack := by
            rw [hsp] at hsw
            simp only [spineTotalWeight, spineWeight, spineStackWeight, spineFrameWeight] at hsw ⊢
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
        whnfForallGo m (nm :: unfolded) hnd' hsub' .nil (dv.value.instantiateLevelParams dv.levelParams lvls) stack
      else none
    | _ => none
  | _ => none
termination_by (m.size - unfolded.length, spineTotalWeight locals expr stack)
decreasing_by
  all_goals simp_wf
  all_goals first
    | exact Prod.Lex.left _ _ (unfold_measure_lt hnd hsub ‹_› ‹_›)
    | exact Prod.Lex.right _ ‹_›
    | exact Prod.Lex.right _ (by simp_all [spineTotalWeight, spineWeight, spineStackWeight, spineFrameWeight, ValEnv.spineWeights]; try omega)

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
      if hlt : spineTotalWeight nextEnv body rest < spineTotalWeight locals (.lam .anonymous dom body .default) (.app a ae :: rest) then
        isDataFieldTypeGo m unfolded hnd hsub nextEnv body rest
      else
        isDataFieldTypeGo m unfolded hnd hsub (.binder dom locals locals) body rest
    | _ => true
  | .bvar k =>
    match hlk : locals.lookup k with
    | .boundVal v ve =>
      have hwt : locals.spineWeights[k]? = some (spineWeight ve.spineWeights v) := ValEnv.lookup_val_spineWeight hlk
      have hlt : spineTotalWeight ve v stack < spineTotalWeight locals (.bvar k) stack := by
        simp only [spineTotalWeight, spineWeight, hwt]; omega
      isDataFieldTypeGo m unfolded hnd hsub ve v stack
    | .boundBinder ty te _ =>
      match splitLeadingApps stack with
      | (_, .proj (.num structName idx) :: afterProj) =>
        match structFieldType? m structName idx with
        | some fty => isTypeSortInEnv m .nil fty afterProj
        | none => true
      | _ => isTypeSortInEnv m te ty stack
    | .freeVar => true
  | .const nm lvls =>
    let hsw := splitLeadingApps_spineWeight stack
    match hsp : splitLeadingApps stack with
    | (apps, .proj (.num structName idx) :: afterProj) =>
      match hfind : m[nm]? with
      | some (.ctorInfo cv) =>
        match hget : apps[cv.numParams + idx]? with
        | some (fa, fe) =>
          have hmem : (fa, fe) ∈ apps := List.mem_of_getElem? hget
          have hfa : spineWeight fe.spineWeights fa < spineAppsWeight apps := mem_spineAppsWeight_lt hmem
          have hlt : spineTotalWeight fe fa afterProj < spineTotalWeight locals (.const nm lvls) stack := by
            rw [hsp] at hsw
            simp only [spineTotalWeight, spineWeight, spineStackWeight, spineFrameWeight] at hsw ⊢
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
          isDataFieldTypeGo m (nm :: unfolded) hnd' hsub' .nil
            (dv.value.instantiateLevelParams dv.levelParams lvls) stack
        else true
      | _ =>
        match structFieldType? m structName idx with
        | some fty => isTypeSortInEnv m .nil fty afterProj
        | none => true
    | (_, _) =>
      match m[nm]? with
      | some ci => isTypeSortInEnv m .nil (ci.instantiateTypeLevelParams lvls) stack
      | none => true
  | _ => true
termination_by (m.size - unfolded.length, spineTotalWeight locals expr stack)
decreasing_by
  all_goals simp_wf
  all_goals first
    | exact Prod.Lex.left _ _ (unfold_measure_lt hnd hsub ‹_› ‹_›)
    | exact Prod.Lex.right _ ‹_›
    | exact Prod.Lex.right _ (by simp_all [spineTotalWeight, spineWeight, spineStackWeight, spineFrameWeight, ValEnv.spineWeights]; try omega)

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
    `Type`-level sort OR a type-carrying higher-universe inductive/function (`Sort ≥ 2`, such as
    `PProd Type Type`, `Prod Type Type`, `List Type`, `Option Type`, `Sigma (fun _ => Type)`,
    `structure Box where ty : Type`), while skipping ordinary `Type 0` value indices (`Fin 5`,
    `BEq Key`, `Nat`, `Bool`). -/
private def filterStackByType (m : Std.HashMap Name ConstantInfo) :
    List ElimFrame → Expr → ValEnv → List (Expr × ValEnv)
  | [], _, _ => []
  | .app a ae :: rest, ty, tyEnv =>
    match whnfForall? m tyEnv ty with
    | some (dom, body, bodyEnv) =>
      let restKeep := filterStackByType m rest body (.val a ae bodyEnv)
      if isTypeCarryingDomainInEnv m bodyEnv dom then (a, ae) :: restKeep else restKeep
    | none =>
      let restKeep := filterStackByType m rest ty tyEnv
      if isTypeCarryingDomainInEnv m ae a then (a, ae) :: restKeep else restKeep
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
      if isTypeCarryingDomainInEnv m locals ty then findBannedPrimitiveGo m unfolded hnd hsub locals val []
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
        if isTypeCarryingDomainInEnv m locals dom then findBannedPrimitiveGo m unfolded hnd hsub ae a []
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
  | .const nm lvls =>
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
            have hlt : totalWeight fe fa afterProj < totalWeight locals (.const nm lvls) stack := by
              rw [hsp] at hsw
              simp only [totalWeight, exprWeight, stackWeight, frameWeight] at hsw ⊢
              omega
            findBannedPrimitiveGo m unfolded hnd hsub fe fa afterProj
          | none => .clean
        | _ =>
          let kept := filterStackByType m stack (cv.type.instantiateLevelParams cv.levelParams lvls) .nil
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
          findBannedPrimitiveGo m (nm :: unfolded) hnd' hsub' .nil
            (dv.value.instantiateLevelParams dv.levelParams lvls) stack
        else
          let kept := filterStackByType m stack (dv.type.instantiateLevelParams dv.levelParams lvls) .nil
          checkFiltered kept fun ⟨a, ae⟩ hmem => by
            have hlt := mem_filterStackByType_lt hmem
            simp only [totalWeight, hExpr, exprWeight]
            omega
      | some cinfo =>
        let kept := filterStackByType m stack (cinfo.instantiateTypeLevelParams lvls) .nil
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

/-- Logical, order, and boolean-decision heads recognized structurally by
    `isTrivialProp` / `isTautologyShape` that must remain visible rather than being unfolded into
    lower-level definitions. -/
private def isProtectedPropHead (nm : Name) : Bool :=
  nm == ``Eq || nm == ``Ne || nm == ``Not || nm == ``And || nm == ``Or || nm == ``Iff ||
  nm == ``True || nm == ``False || nm == ``Exists ||
  nm == ``LE.le || nm == ``LT.lt || nm == ``GE.ge || nm == ``GT.gt ||
  nm == ``BEq.beq || nm == ``bne || nm == ``decide ||
  nm == ``Bool.true || nm == ``Bool.false || nm == ``Bool.not ||
  nm == ``Bool.and || nm == ``Bool.or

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
        if nm == ``Not || nm == ``Bool.not then
          .app (.const nm lvls) (reducePropGo m unfolded hnd hsub outDepth pe p [])
        else
          applyMaterializedStack outDepth (.const nm lvls) stack
      | [.app p pe, .app q qe] =>
        if nm == ``And || nm == ``Or || nm == ``Iff || nm == ``Bool.and || nm == ``Bool.or then
          let p' := reducePropGo m unfolded hnd hsub outDepth pe p []
          let q' := reducePropGo m unfolded hnd hsub outDepth qe q []
          .app (.app (.const nm lvls) p') q'
        else if nm == ``Exists then
          let ty' := materializeExpr outDepth pe p
          match hq : q with
          | .lam n dom body bi =>
            let body' := reducePropGo m unfolded hnd hsub (outDepth + 1) (.binder dom qe qe) body []
            .app (.app (.const nm lvls) ty') (.lam n (materializeExpr outDepth qe dom) body' bi)
          | _ =>
            let body' :=
              if hlt : totalWeight qe q [.app (.bvar 0) (.binder p pe qe)] <
                  totalWeight locals (.const nm lvls) [.app p pe, .app q qe] then
                reducePropGo m unfolded hnd hsub (outDepth + 1) qe q [.app (.bvar 0) (.binder p pe qe)]
              else
                .app (materializeExpr (outDepth + 1) qe q) (.bvar 0)
            .app (.app (.const nm lvls) ty') (.lam .anonymous ty' body' .default)
        else if nm == ``decide then
          let p' := reducePropGo m unfolded hnd hsub outDepth pe p []
          .app (.app (.const nm lvls) p') (materializeExpr outDepth qe q)
        else
          applyMaterializedStack outDepth (.const nm lvls) stack
      | [.app ty tye, .app lhs lhse, .app rhs rhse] =>
        if nm == ``Eq || nm == ``Ne then
          let ty' := materializeExpr outDepth tye ty
          let lhs' := reducePropGo m unfolded hnd hsub outDepth lhse lhs []
          let rhs' := reducePropGo m unfolded hnd hsub outDepth rhse rhs []
          .app (.app (.app (.const nm lvls) ty') lhs') rhs'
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

private def isBoolTrueConst : Expr → Bool
  | .mdata _ b => isBoolTrueConst b
  | .const nm _ => nm == ``Bool.true
  | _ => false

private def isBoolFalseConst : Expr → Bool
  | .mdata _ b => isBoolFalseConst b
  | .const nm _ => nm == ``Bool.false
  | _ => false

private def peelMData : Expr → Expr
  | .mdata _ inner => peelMData inner
  | e => e

private def isBoundVarAt (depth : Nat) (e : Expr) : Bool :=
  match peelMData e with
  | .bvar k => k == depth
  | _ => false

private def isWitnessEq (depth : Nat) (a b : Expr) : Bool :=
  (isBoundVarAt depth a && !b.hasLooseBVar depth) ||
  (isBoundVarAt depth b && !a.hasLooseBVar depth)

private def isBeqWithWitness (depth : Nat) (e : Expr) : Bool :=
  match peelMData e with
  | .app (.app (.app (.app (.const nm _) _) _) a) b =>
    nm == ``BEq.beq && isWitnessEq depth a b
  | _ => false

mutual
  /-- Boolean expressions that always evaluate to `true` structurally: `true`, `a == a`,
      `decide <tautology>`, `!<always-false>`, `a || b` with an always-true arm, or `a && b`
      with both arms always-true. -/
  private def isReflexiveBoolTrue (e : Expr) : Bool :=
    match e with
    | .mdata _ b => isReflexiveBoolTrue b
    | .const nm _ => nm == ``Bool.true
    | .app (.const nm _) x => nm == ``Bool.not && isReflexiveBoolFalse x
    | .app (.app (.const nm _) p) q =>
      if nm == ``decide then isTrivialProp p
      else if nm == ``Bool.or then isReflexiveBoolTrue p || isReflexiveBoolTrue q
      else if nm == ``Bool.and then isReflexiveBoolTrue p && isReflexiveBoolTrue q
      else false
    | .app (.app (.app (.app (.const nm _) _) _) a) b =>
      nm == ``BEq.beq && a.eqv b
    | _ => false
  termination_by (sizeOf e, 0)

  /-- Boolean expressions that always evaluate to `false` structurally: `false`, `a != a`,
      `decide <contradiction>`, `!<always-true>`, `a && b` with an always-false arm, or `a || b`
      with both arms always-false. -/
  private def isReflexiveBoolFalse (e : Expr) : Bool :=
    match e with
    | .mdata _ b => isReflexiveBoolFalse b
    | .const nm _ => nm == ``Bool.false
    | .app (.const nm _) x => nm == ``Bool.not && isReflexiveBoolTrue x
    | .app (.app (.const nm _) p) q =>
      if nm == ``decide then isContradictionProp p
      else if nm == ``Bool.and then isReflexiveBoolFalse p || isReflexiveBoolFalse q
      else if nm == ``Bool.or then isReflexiveBoolFalse p && isReflexiveBoolFalse q
      else false
    | .app (.app (.app (.app (.const nm _) _) _) a) b =>
      nm == ``bne && a.eqv b
    | _ => false
  termination_by (sizeOf e, 0)

  /-- Body of an existential `∃ x, P x` (with `x` at De Bruijn index `depth`) that is vacuously
      satisfiable for every value of the enclosing carrier fields: trivial `P`, `x = e` / `e = x`
      (with `x ∉ e`), `(x == e) = true`, `¬ (x ≠ e)`, or `∧`/`∨`/nested `∃` built trivially. -/
  private def isTrivialExistsBody (depth : Nat) (e : Expr) : Bool :=
    match he : e with
    | .mdata _ b => isTrivialExistsBody depth b
    | .app (.app (.app (.const nm _) _) a) b =>
      if nm == ``Eq then
        isWitnessEq depth a b ||
        (isBoolTrueConst b && isBeqWithWitness depth a) ||
        (isBoolTrueConst a && isBeqWithWitness depth b) ||
        isTrivialProp e
      else isTrivialProp e
    | .app (.const nm _) inner =>
      if nm == ``Not then
        let isNegWitness :=
          match inner with
          | .app (.app (.app (.const neNm _) _) a) b => neNm == ``Ne && isWitnessEq depth a b
          | _ => false
        isNegWitness || isContradictionProp inner
      else isTrivialProp e
    | .app (.app (.const nm _) p) q =>
      if nm == ``And then
        (isTrivialExistsBody depth p && isTrivialProp q) ||
        (isTrivialProp p && isTrivialExistsBody depth q) ||
        isTrivialProp e
      else if nm == ``Or then
        isTrivialExistsBody depth p || isTrivialExistsBody depth q || isTrivialProp e
      else if nm == ``Exists then
        match hq : q with
        | .lam _ _ inner _ =>
          isTrivialExistsBody 0 inner || isTrivialExistsBody (depth + 1) inner
        | _ => isTrivialProp e
      else isTrivialProp e
    | _ => isTrivialProp e
  termination_by (sizeOf e, 1)
  decreasing_by
    all_goals simp_wf
    all_goals subst he
    all_goals first
      | exact Prod.Lex.right _ (by omega)
      | exact Prod.Lex.left _ _ (by simp_all; omega)

  /-- The proposition carries no information: `True`, an atomic tautology (including `(x == x) = true`,
      `decide (x = x) = true`, `(x != x) = false`), a vacuous existential (`∃ y, y = raw`, `∃ y, True`,
      `∃ y, P` with trivial `P`), `¬ <contradiction>`, `P ∧ True`/`True ∧ P`, an excluded-middle
      disjunction, or a `∀`/`∧`/`∨`/`↔` built only from such parts. -/
  private def isTrivialProp (e : Expr) : Bool :=
    match e with
    | .mdata _ b => isTrivialProp b
    | .forallE _ dom b _ => isTrivialProp b || isContradictionProp dom
    | .app (.const nm _) p =>
      if nm == ``Not then isContradictionProp p
      else isTautologyShape (.app (.const nm []) p)
    | .app (.app (.const nm _) p) q =>
      if nm == ``And then isTrueConst p || isTrueConst q || (isTrivialProp p && isTrivialProp q)
      else if nm == ``Or then
        isTrivialProp p || isTrivialProp q ||
        (negatedStatement? q).any (·.eqv p) || (negatedStatement? p).any (·.eqv q)
      else if nm == ``Iff then
        p.eqv q || (isTrivialProp p && isTrivialProp q) || (isContradictionProp p && isContradictionProp q)
      else if nm == ``Exists then
        match q with
        | .lam _ _ body _ => isTrivialExistsBody 0 body
        | .app (.app (.const eqNm _) _) _ => eqNm == ``Eq
        | _ => false
      else isTautologyShape e
    | .app (.app (.app (.const nm _) _) a) b =>
      if nm == ``Eq then
        a.eqv b ||
        (isBoolTrueConst b && isReflexiveBoolTrue a) ||
        (isBoolTrueConst a && isReflexiveBoolTrue b) ||
        (isBoolFalseConst b && isReflexiveBoolFalse a) ||
        (isBoolFalseConst a && isReflexiveBoolFalse b)
      else isTautologyShape e
    | _ => isTrueConst e || isTautologyShape e
  termination_by (sizeOf e, 0)

  /-- The proposition is trivially unsatisfiable (`False`, `a ≠ a`, `a < a`, `(x == x) = false`,
      `(x != x) = true`, `¬ <tautology>`, etc.). -/
  private def isContradictionProp (e : Expr) : Bool :=
    match e with
    | .mdata _ b => isContradictionProp b
    | .app (.const nm _) p =>
      if nm == ``Not then isTrivialProp p
      else isAtomicContradictionShape (.app (.const nm []) p)
    | .app (.app (.const nm _) p) q =>
      if nm == ``And then
        isContradictionProp p || isContradictionProp q ||
        (negatedStatement? q).any (·.eqv p) || (negatedStatement? p).any (·.eqv q)
      else if nm == ``Or then
        isContradictionProp p && isContradictionProp q
      else isAtomicContradictionShape e
    | .app (.app (.app (.const nm _) _) a) b =>
      if nm == ``Eq then
        (isBoolFalseConst b && isReflexiveBoolTrue a) ||
        (isBoolFalseConst a && isReflexiveBoolTrue b) ||
        (isBoolTrueConst b && isReflexiveBoolFalse a) ||
        (isBoolTrueConst a && isReflexiveBoolFalse b)
      else if nm == ``Ne then
        a.eqv b ||
        (isBoolTrueConst b && isReflexiveBoolTrue a) ||
        (isBoolTrueConst a && isReflexiveBoolTrue b) ||
        (isBoolFalseConst b && isReflexiveBoolFalse a) ||
        (isBoolFalseConst a && isReflexiveBoolFalse b)
      else isAtomicContradictionShape e
    | _ => isFalseConst e || isAtomicContradictionShape e
  termination_by (sizeOf e, 0)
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

private def returnTypeOf : Expr → Expr
  | .mdata _ inner => returnTypeOf inner
  | .forallE _ _ body _ => returnTypeOf body
  | e => e

/-- Unfold type aliases (`.defnInfo` with zero or more applied args) at the head of a parameter
    type, terminating on `m.size - unfolded.length`. -/
private def unfoldTypeHeadGo (m : Std.HashMap Name ConstantInfo) (unfolded : List Name)
    (hnd : unfolded.Nodup) (hsub : ∀ n ∈ unfolded, n ∈ m) (e : Expr) : Expr :=
  let e' := peelMData e
  match e'.getAppFn with
  | .const nm lvls =>
    match hfind : m[nm]? with
    | some (.defnInfo dv) =>
      if hnot : nm ∉ unfolded then
        have hmem : nm ∈ m := (Std.HashMap.getElem?_eq_some_iff.mp hfind).1
        have hnd' : (nm :: unfolded).Nodup := List.nodup_cons.mpr ⟨hnot, hnd⟩
        have hsub' : ∀ n ∈ nm :: unfolded, n ∈ m := fun n hn =>
          match List.mem_cons.mp hn with
          | .inl h => h ▸ hmem
          | .inr h => hsub n h
        let body := dv.value.instantiateLevelParams dv.levelParams lvls
        let reduced := e'.getAppArgs.foldl (init := body) fun fn arg =>
          match peelMData fn with
          | .lam _ _ b _ => b.instantiate1 arg
          | other => .app other arg
        unfoldTypeHeadGo m (nm :: unfolded) hnd' hsub' reduced
      else e'
    | _ => e'
  | _ => e'
termination_by m.size - unfolded.length
decreasing_by
  simp_wf
  exact unfold_measure_lt hnd hsub ‹_› ‹_›

private def unfoldTypeHead (m : Std.HashMap Name ConstantInfo) (e : Expr) : Expr :=
  unfoldTypeHeadGo m [] List.nodup_nil (fun _ h => nomatch h) e

private def isNumberedSuffixOf (pfx s : String) : Bool :=
  if s.startsWith pfx then
    let rest := (s.drop pfx.length).toString
    !rest.isEmpty && rest.toList.all Char.isDigit
  else false

private def trampolineAuxExactComponents : List String :=
  ["eq_def", "injEq", "inj", "sizeOf_spec", "congr_simp", "induct", "fun_cases", "below", "ibelow",
   "brecOn", "binductionOn", "rec", "recOn", "casesOn", "noConfusion", "noConfusionType", "ctorIdx",
   "toCtorIdx", "ctorElim", "ctorElimType", "mutual", "unary", "redArg", "boxed"]

private def isTrampolineAuxComponent (c : String) : Bool :=
  c.startsWith "_" || c.endsWith "ctorIdx" ||
  isNumberedSuffixOf "eq_" c || isNumberedSuffixOf "proof_" c || isNumberedSuffixOf "match_" c ||
  isNumberedSuffixOf "sizeOf_" c || isNumberedSuffixOf "brecOn_" c || isNumberedSuffixOf "below_" c ||
  isNumberedSuffixOf "binductionOn_" c || isNumberedSuffixOf "ibelow_" c ||
  trampolineAuxExactComponents.contains c

private def hasTrampolineAuxComponent : Name → Bool
  | .anonymous => false
  | .num _ _ => true
  | .str p s => isTrampolineAuxComponent s || hasTrampolineAuxComponent p

private def isMatchAuxDecl (env : Environment) (nm : Name) : Bool :=
  match env.getModuleIdxFor? nm with
  | some modIdx =>
    (Lean.Meta.Match.Extension.extension.getModuleEntries env modIdx).any (·.name == nm)
  | none => false

/-! #### Structural Kernel-Anchored `CoreObligation` Certificate Verification -/

/-- Closed architectural class of pure-core proof obligation certificate archetypes.
    Matched structurally across ANY repository/namespace (never hardwired to one repo). -/
inductive CoreObligationArchetype where
  | strictDecoder
  | exactLookup
  | failClosedMachine
  | soundChecker
  deriving Repr, BEq, DecidableEq

private def coreObligationArchetypeOfName? (n : Name) : Option CoreObligationArchetype :=
  match n with
  | .str _ last =>
    if last.endsWith "StrictDecoderCert" then some .strictDecoder
    else if last.endsWith "ExactLookupCert" then some .exactLookup
    else if last.endsWith "FailClosedMachineCert" then some .failClosedMachine
    else if last.endsWith "SoundCheckerCert" then some .soundChecker
    else none
  | _ => none

private def isPropReturnType (constMap : Std.HashMap Name ConstantInfo) (e : Expr) : Bool :=
  match peelMData (unfoldTypeHead constMap (returnTypeOf e)) with
  | .sort .zero => true
  | _ => false

private def isFunctionType (constMap : Std.HashMap Name ConstantInfo) (e : Expr) : Bool :=
  match peelMData (unfoldTypeHead constMap e) with
  | .forallE _ _ _ _ => true
  | _ => false

private def isPropPredicateType (constMap : Std.HashMap Name ConstantInfo) (e : Expr) : Bool :=
  isFunctionType constMap e && isPropReturnType constMap e

private def peelCtorParams (k : Nat) (locals : ValEnv) (domsRev : List (Expr × ValEnv)) (e : Expr) :
    Option (ValEnv × List (Expr × ValEnv) × Expr) :=
  match k, peelMData e with
  | 0, rest => some (locals, domsRev.reverse, rest)
  | k' + 1, .forallE _ dom body _ =>
    peelCtorParams k' (.binder dom locals locals) ((dom, locals) :: domsRev) body
  | _ + 1, _ => none

private def collectNonTrivialPropFields (constMap : Std.HashMap Name ConstantInfo)
    (idx : Nat) (locals : ValEnv) : Expr → List (Nat × Expr)
  | .mdata _ inner => collectNonTrivialPropFields constMap idx locals inner
  | .forallE _ dom body _ =>
    let rest := collectNonTrivialPropFields constMap (idx + 1) (.binder dom locals locals) body
    if !isDataFieldTypeInEnv constMap locals dom then
      let reduced := reducePropExpr constMap dom
      if !isTrivialProp reduced then (idx, reduced) :: rest else rest
    else rest
  | _ => []

private def forallArityAux : Expr → Nat
  | .mdata _ inner => forallArityAux inner
  | .forallE _ _ body _ => 1 + forallArityAux body
  | _ => 0

private def forallArity (constMap : Std.HashMap Name ConstantInfo) (e : Expr) : Nat :=
  forallArityAux (unfoldTypeHead constMap e)

private def applyToFreshBVars (f : Expr) (arity : Nat) : Expr :=
  let shifted := f.liftLooseBVars 0 arity
  let rec go (k : Nat) (acc : Expr) : Expr :=
    match k with
    | 0 => acc
    | k' + 1 => go k' (.app acc (.bvar k'))
  go arity shifted

private def hasUnconstrainedZeroFieldCtor (constMap : Std.HashMap Name ConstantInfo)
    (indVal : InductiveVal) : Bool :=
  indVal.numIndices == 0 &&
  indVal.ctors.any fun ctorName =>
    match constMap[ctorName]? with
    | some (.ctorInfo cv) => cv.numFields == 0
    | _ => false

/-- Reject vacuous `Spec` / `ValidOut` predicates (`fun _ => True`, `AlwaysTrue`, `fun x => x = x`,
    or unconstrained 0-field `Prop` inductives like `inductive FakeTrue (x : α) : Prop | mk`). -/
private def isNonTrivialSpecPredicate (constMap : Std.HashMap Name ConstantInfo)
    (specParamDom specArg : Expr) : Bool :=
  let arity := forallArity constMap specParamDom
  if arity == 0 then false
  else
    let applied := applyToFreshBVars specArg arity
    let reduced := reducePropExpr constMap applied
    if isTrivialProp reduced then false
    else
      match (peelMData reduced).getAppFn with
      | .const nm _ =>
        match constMap[nm]? with
        | some (.inductInfo indVal) => !hasUnconstrainedZeroFieldCtor constMap indVal
        | _ => true
      | _ => true

/-- Structurally validate that `certName` is a non-recursive, single-constructor `Prop` structure
    matching one of the four `CoreObligation` archetypes with non-trivial `Prop` proof fields that
    genuinely reference the target parameter(s) (and `Spec`/`ValidOut` predicate where applicable).
    Returns `(numParams, targetParamIndices, specParamIdxAndDom?)` on success. -/
private def validCoreObligationCertStruct (constMap : Std.HashMap Name ConstantInfo)
    (certName : Name) : Option (Nat × List Nat × Option (Nat × Expr)) :=
  match coreObligationArchetypeOfName? certName, constMap[certName]? with
  | some arch, some (.inductInfo indVal) =>
    if indVal.isRec || indVal.numIndices != 0 || !isPropReturnType constMap indVal.type then
      none
    else
      match indVal.ctors with
      | [ctorName] =>
        match constMap[ctorName]? with
        | some (.ctorInfo ctorVal) =>
          let nParams := indVal.numParams
          match peelCtorParams nParams .nil [] ctorVal.type with
          | none => none
          | some (paramLocals, paramDoms, fieldExpr) =>
            let ntFields := collectNonTrivialPropFields constMap 0 paramLocals fieldExpr
            let paramReferenced (k : Nat) : Bool :=
              ntFields.any fun (fieldIdx, reducedDom) =>
                reducedDom.hasLooseBVar ((nParams - 1 - k) + fieldIdx)
            let paramDomIsDataFn (k : Nat) : Bool :=
              match paramDoms[k]? with
              | some (dom, loc) => isDataFieldTypeInEnv constMap loc dom && isFunctionType constMap dom
              | none => false
            let paramDomIsData (k : Nat) : Bool :=
              match paramDoms[k]? with
              | some (dom, loc) => isDataFieldTypeInEnv constMap loc dom && !isTypeFormerDomainInEnv constMap loc dom
              | none => false
            let paramDomPropPred? (k : Nat) : Option Expr :=
              match paramDoms[k]? with
              | some (dom, _) => if isPropPredicateType constMap dom then some dom else none
              | none => none
            match arch with
            | .strictDecoder =>
              if nParams ≥ 3 && ntFields.length ≥ 2 &&
                 paramDomIsDataFn (nParams - 2) && paramDomIsDataFn (nParams - 1) &&
                 paramReferenced (nParams - 2) && paramReferenced (nParams - 1) then
                some (nParams, [nParams - 2, nParams - 1], none)
              else none
            | .exactLookup =>
              if nParams ≥ 3 && ntFields.length ≥ 2 &&
                 paramDomIsDataFn (nParams - 1) &&
                 paramReferenced (nParams - 2) && paramReferenced (nParams - 1) then
                some (nParams, [nParams - 1], none)
              else none
            | .failClosedMachine =>
              if nParams ≥ 2 && ntFields.length ≥ 1 &&
                 paramDomIsData (nParams - 2) &&
                 paramReferenced (nParams - 2) && paramReferenced (nParams - 1) then
                match paramDomPropPred? (nParams - 1) with
                | some specDom => some (nParams, [nParams - 2], some (nParams - 1, specDom))
                | none => none
              else none
            | .soundChecker =>
              if nParams ≥ 3 && ntFields.length ≥ 1 &&
                 paramDomIsDataFn (nParams - 2) &&
                 paramReferenced (nParams - 2) && paramReferenced (nParams - 1) then
                match paramDomPropPred? (nParams - 1) with
                | some specDom => some (nParams, [nParams - 2], some (nParams - 1, specDom))
                | none => none
              else none
        | _ => none
      | _ => none
  | _, _ => none

/-- Peel leading universally-quantified data binders of a candidate certificate theorem.
    Refuses any `Prop` hypothesis binder (so conditional lemmas like `(h : False) → Cert ...` or
    generic constructors like `exactLookupCert_of_nodup` never qualify as completed certificates). -/
private def peelCertTheoremBinders (constMap : Std.HashMap Name ConstantInfo)
    (depth : Nat) (locals : ValEnv) : Expr → Option (Nat × Expr)
  | .mdata _ inner => peelCertTheoremBinders constMap depth locals inner
  | .forallE _ dom body _ =>
    if isDataFieldTypeInEnv constMap locals dom then
      peelCertTheoremBinders constMap (depth + 1) (.binder dom locals locals) body
    else
      none
  | ret => some (depth, ret)

/-- Extract a concrete target function constant `nm` from a certificate argument expression `e`,
    requiring that every argument applied to `nm` is a distinct universally-quantified binder
    (`.bvar`). Partial specialization (`f false`) or diagonal specialization (`f x x`) returns
    `none` so a certificate proved only on one branch cannot exempt the full function. -/
private def extractDistinctBVarTargetConst? (e : Expr) : Option Name :=
  let e' := peelMData e
  match e'.getAppFn with
  | .const nm _ =>
    let args := e'.getAppArgs.toList
    let rec checkArgs (seen : List Nat) : List Expr → Bool
      | [] => true
      | a :: rest =>
        match peelMData a with
        | .bvar k => !seen.contains k && checkArgs (k :: seen) rest
        | _ => false
    if checkArgs [] args then some nm else none
  | _ => none

private def allBindersUsedInTargets (numBinders : Nat) (targetArgs : List Expr) : Bool :=
  let rec go : Nat → Bool
    | 0 => true
    | k + 1 =>
      targetArgs.any (·.hasLooseBVar k) && go k
  go numBinders

/-- Verify that `thmName` (a `.thmInfo`) and every constant transitively reachable from its type
    and proof term resolves in `env`, is not `unsafe`, and depends ONLY on standard Lean axioms
    `{propext, Classical.choice, Quot.sound}` (zero `sorryAx`, zero `Lean.ofReduceBool` /
    `Lean.trustCompiler`, zero custom axioms). Returns `some proofThmCone` (all `.thmInfo` names
    in `domainSet` reached in the proof) on success, or `none` (fail closed) on any violation. -/
private def theoremStandardAxiomProofCone? (env : Environment) (domainSet : Std.HashSet String)
    (thmName : Name) : Option (Std.HashSet Name) :=
  let fuel := constantCount env + 2
  let rec go (rem : Nat) (seen : Std.HashSet Name) (thms : Std.HashSet Name) :
      List Name → Option (Std.HashSet Name)
    | [] => some thms
    | cur :: queue =>
      match rem with
      | 0 => none
      | r + 1 =>
        match env.find? cur with
        | none => none
        | some (.axiomInfo _) =>
          if isStandardAxiom cur then go r seen thms queue
          else none
        | some ci =>
          if ci.isUnsafe then none
          else
            let thms' :=
              match ci with
              | .thmInfo _ =>
                if isInModuleSet env domainSet cur then thms.insert cur else thms
              | _ => thms
            let next := usedConstants ci
            let (seen', queue') := next.foldl (init := (seen, queue)) fun (s, q) c =>
              if s.contains c then (s, q) else (s.insert c, c :: q)
            go r seen' thms' queue'
  go fuel (({} : Std.HashSet Name).insert thmName) {} [thmName]

/-- Collect from the compiled `Lean.Environment`:
    1. `provedCoreTargets`: the set of safe `coreLib` (`domainSet`) `.defnInfo` functions
       structurally bound by a valid, non-vacuous, standard-axiom `CoreObligation` certificate
       theorem in `domainSet`.
    2. `certProofTheorems`: the set of `.thmInfo` declarations in `domainSet` belonging to the
       standard-axiom proof cones of those valid certificate theorems (so proofs unfolding proved
       targets can reason about their benign fallbacks without triggering `forbiddenEscapeHatch`).
    Zero YAML/config allowlists and zero namespace/path heuristics: anchored strictly in the
    compiled kernel `Environment`. -/
def collectKernelProvedCoreObligationTargets (env : Environment)
    (constMap : Std.HashMap Name ConstantInfo) (domainSet : Std.HashSet String) :
    Std.HashSet Name × Std.HashSet Name :=
  let step (acc : Std.HashSet Name × Std.HashSet Name) (nm : Name) (ci : ConstantInfo) :
      Std.HashSet Name × Std.HashSet Name :=
    if !isInModuleSet env domainSet nm then acc
    else
      match ci with
      | .thmInfo tv =>
        match peelCertTheoremBinders constMap 0 .nil tv.type with
        | none => acc
        | some (numBinders, ret) =>
          let ret' := peelMData (unfoldTypeHead constMap ret)
          match ret'.getAppFn with
          | .const certName _ =>
            match validCoreObligationCertStruct constMap certName with
            | none => acc
            | some (nParams, targetIndices, specInfo?) =>
              let args := ret'.getAppArgs
              if args.size != nParams then acc
              else
                let specOk :=
                  match specInfo? with
                  | none => true
                  | some (si, specDom) =>
                    match args[si]? with
                    | some specArg => isNonTrivialSpecPredicate constMap specDom specArg
                    | none => false
                if !specOk then acc
                else
                  let targetExprs := targetIndices.filterMap fun ti => args[ti]?
                  if targetExprs.length != targetIndices.length ||
                     !allBindersUsedInTargets numBinders targetExprs then acc
                  else
                    let candidateTargets : List Name :=
                      targetExprs.filterMap fun te =>
                        match extractDistinctBVarTargetConst? te with
                        | none => none
                        | some tgt =>
                          if isInModuleSet env domainSet tgt then
                            match constMap[tgt]? with
                            | some (.defnInfo dv) =>
                              if dv.safety == .safe then some tgt else none
                            | _ => none
                          else none
                    if candidateTargets.isEmpty then acc
                    else
                      match theoremStandardAxiomProofCone? env domainSet nm with
                      | none => acc
                      | some proofCone =>
                        let (targetsAcc, thmsAcc) := acc
                        let targetsAcc' := candidateTargets.foldl (fun s t => s.insert t) targetsAcc
                        let thmsAcc' := proofCone.fold (fun s t => s.insert t) thmsAcc
                        (targetsAcc', thmsAcc')
          | _ => acc
      | _ => acc
  foldConstants env ({}, {}) step

private def hasProvedTargetPrefix (provedCoreTargets : Std.HashSet Name) : Name → Bool
  | .anonymous => false
  | .num p _ => provedCoreTargets.contains p || hasProvedTargetPrefix provedCoreTargets p
  | .str p _ => provedCoreTargets.contains p || hasProvedTargetPrefix provedCoreTargets p

private def hasProvedTargetAuxPrefix (provedCoreTargets : Std.HashSet Name) : Name → Bool
  | .anonymous => false
  | .num p _ => provedCoreTargets.contains p || hasProvedTargetAuxPrefix provedCoreTargets p
  | .str p s =>
    isTrampolineAuxComponent s &&
    (provedCoreTargets.contains p || hasProvedTargetAuxPrefix provedCoreTargets p)

private def isBenignFallbackEqnAux : Name → Bool
  | .str p s =>
    isTrampolineAuxComponent s &&
    (isBenignTotalFallback p || isBenignFallbackEqnAux p)
  | _ => false

/-- True iff `root` is eligible for scoped relaxation of `isBenignTotalFallback`
    (NEVER `isUnconditionalEscapeHatch`!):
    1. `root` is a kernel-proved `CoreObligation` target function in `coreLib`, OR
    2. `root` is a compiler-generated auxiliary of a proved target (`_unsafe_rec` with safe parent
       in `provedCoreTargets`, or a `Match.Extension` matcher under a proved target), OR
    3. `root` is a `.thmInfo` inside the standard-axiom proof cone of a valid `CoreObligation`
       certificate theorem, a compiler-generated equational/induction `.thmInfo` of a proved target,
       or a compiler-materialized equational `.thmInfo` of a benign fallback helper (e.g.
       `Option.getDM.eq_1` lazily generated by `simp` when proving a `CoreObligation` certificate).
    Unproved `coreLib` defs, `inspectionLib`, `shellLib`, `metaLib`, and executables ALWAYS
    return `false`. -/
private def isScopedBenignFallbackAllowed (env : Environment)
    (provedCoreTargets : Std.HashSet Name) (certProofTheorems : Std.HashSet Name)
    (root : Name) (info : ConstantInfo) : Bool :=
  if provedCoreTargets.contains root then true
  else if isCompilerSafeRecAux env root then
    match root with
    | .str parent "_unsafe_rec" => provedCoreTargets.contains parent
    | _ => false
  else if isMatchAuxDecl env root then
    hasProvedTargetPrefix provedCoreTargets root
  else
    match info with
    | .thmInfo _ =>
      certProofTheorems.contains root ||
      hasProvedTargetAuxPrefix provedCoreTargets root ||
      (!provedCoreTargets.isEmpty && isBenignFallbackEqnAux root)
    | _ => false

/-- Direct purity checks of one pure declaration: `unsafe`, `partial`/`opaque` (`.opaqueInfo` and
    non-safe `.defnInfo`), `noncomputable` computational `def`, `partial_fixpoint`
    (`Lean.Order.fix` / `fix_eq` / `MonoBind`), `@[extern]`, `@[implemented_by]` and every directly
    used escape-hatch / JSON / IO / `Task` constant. -/
private def directPurityViolations (env : Environment) (constMap : Std.HashMap Name ConstantInfo)
    (provedCoreTargets : Std.HashSet Name) (certProofTheorems : Std.HashSet Name)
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
  let relaxBenign := isScopedBenignFallbackAllowed env provedCoreTargets certProofTheorems root info
  let usedViols := (usedConstants info).flatMap fun c =>
    (if isPartialFixpointConst c then
      [mkViol .unsafeInPureCore root.toString s!"pure declaration uses partial_fixpoint constant '{c}'"]
     else []) ++
    (if isForbiddenEscapeHatchFor relaxBenign c then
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
    (provedCoreTargets : Std.HashSet Name) (certProofTheorems : Std.HashSet Name)
    (pureDecls : List (Name × ConstantInfo × Bool)) : List ViolationKind :=
  let directViols := pureDecls.flatMap fun (root, info, _) =>
    directPurityViolations env constMap provedCoreTargets certProofTheorems root info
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
  let (provedCoreTargets, certProofTheorems) :=
    collectKernelProvedCoreObligationTargets env constMap domainSet
  { checkedDeclarations := d
    checkedTheorems := t
    violations := v ++
      csimpInModulesViolations env allPureSet "pure" ++
      compilerExtViolationsInModules env allPureSet "pure" ++
      checkTransitivePureSafetyBatch env constMap sysrootModules provedCoreTargets certProofTheorems p ++
      checkReachableAxiomsBatch env a }

private def isDirectSpawnOrArgsConst (n : Name) : Bool :=
  isProcessSpawnConst n || n == ``IO.Process.SpawnArgs || n == ``IO.Process.SpawnArgs.mk

private def isStringLitExpr : Expr → Bool
  | .mdata _ inner => isStringLitExpr inner
  | .lit (.strVal _) => true
  | _ => false

private def isLiteralSpawnArgs : Expr → Bool
  | .mdata _ inner => isLiteralSpawnArgs inner
  | e =>
    e.getAppFn.isConstOf ``IO.Process.SpawnArgs.mk &&
    (e.getAppArgs[1]?).any isStringLitExpr

private def isDirectProcessRunner (n : Name) : Bool :=
  n == ``IO.Process.output || n == ``IO.Process.spawn || n == ``IO.Process.run

mutual
  /-- True iff every direct `IO.Process.output`/`spawn`/`run` call and every
      `IO.Process.SpawnArgs.mk` inside `e` supplies a compile-time string literal `cmd`. -/
  private def allDirectSpawnCallsHaveLiteralCmd : Expr → Bool
    | e@(.app f a) =>
      let headOk :=
        match e.getAppFn with
        | .const nm _ =>
          if isDirectProcessRunner nm then
            (e.getAppArgs[0]?).any isLiteralSpawnArgs
          else if nm == ``IO.Process.SpawnArgs.mk then
            (e.getAppArgs[1]?).any isStringLitExpr
          else true
        | _ => true
      headOk && allDirectSpawnSpineLiteralCmd f && allDirectSpawnCallsHaveLiteralCmd a
    | .const nm _ => !isDirectProcessRunner nm && nm != ``IO.Process.SpawnArgs.mk
    | .mdata _ inner => allDirectSpawnCallsHaveLiteralCmd inner
    | .lam _ d b _ => allDirectSpawnCallsHaveLiteralCmd d && allDirectSpawnCallsHaveLiteralCmd b
    | .forallE _ d b _ => allDirectSpawnCallsHaveLiteralCmd d && allDirectSpawnCallsHaveLiteralCmd b
    | .letE _ t v b _ =>
      allDirectSpawnCallsHaveLiteralCmd t && allDirectSpawnCallsHaveLiteralCmd v &&
      allDirectSpawnCallsHaveLiteralCmd b
    | .proj _ _ s => allDirectSpawnCallsHaveLiteralCmd s
    | _ => true

  private def allDirectSpawnSpineLiteralCmd : Expr → Bool
    | .app f a => allDirectSpawnSpineLiteralCmd f && allDirectSpawnCallsHaveLiteralCmd a
    | .mdata _ inner => allDirectSpawnSpineLiteralCmd inner
    | .const _ _ => true
    | other => allDirectSpawnCallsHaveLiteralCmd other
end

private def collectParamDomains : Expr → List Expr
  | .mdata _ inner => collectParamDomains inner
  | .forallE _ dom body _ => dom :: collectParamDomains body
  | _ => []

/-- Closed classification of a parameter type on a subprocess-invoking declaration inside an
    authorized `*.ExternalTool` module (`INV-ARCH-10`). -/
private inductive ToolParamKind where
  | rawStringOrSpawnArgs
  | rawFilePath
  | closedDomainInductive
  | other

private def classifyToolParam (env : Environment) (m : Std.HashMap Name ConstantInfo)
    (pureModSet : Std.HashSet String) (valuesPrefixes : List NonEmptyText) (dom : Expr) :
    ToolParamKind :=
  let u := unfoldTypeHead m dom
  match u.getAppFn, u.getAppArgs.toList with
  | .const nm _, args =>
    if nm == ``String || nm == ``Substring || nm == ``IO.Process.SpawnArgs then
      .rawStringOrSpawnArgs
    else if nm == ``Option then
      match args with
      | [inner] =>
        let innerU := unfoldTypeHead m inner
        if innerU.getAppFn.isConstOf ``String || innerU.getAppFn.isConstOf ``Substring then
          .rawStringOrSpawnArgs
        else .other
      | _ => .other
    else if nm == ``System.FilePath then
      .rawFilePath
    else
      match m[nm]? with
      | some (.inductInfo _) =>
        let isPureDomain :=
          if pureModSet.isEmpty then
            !isBannedDomainPrimitive nm && nm != ``Array && nm != ``List && nm != ``Option &&
            nm != ``Prod && nm != ``PProd && nm != ``Unit && nm != ``PUnit &&
            !isValuesWrapperModule valuesPrefixes env nm
          else
            isInModuleSet env pureModSet nm && !isValuesWrapperModule valuesPrefixes env nm
        if isPureDomain then .closedDomainInductive else .other
      | _ => .other
  | _, _ => .other

/-- Enforce subprocess and dynamic-library confinement (`IO.Process.*`, `Lean.findSysroot`,
    `Lean.loadDynlib`, `Lean.loadPlugin`, `Lean.Dynlib.*`) strictly to authorized
    `*.ExternalTool` modules across all shell libraries and production executables, AND enforce
    `INV-ARCH-10` inside `authorizedToolModules` so no subprocess-spawning declaration accepts an
    unclosed raw `String`/`System.FilePath`/`IO.Process.SpawnArgs` executable command parameter
    (dynamic spawns must be parameterized by a closed pure-domain inductive such as `ExternalTool`). -/
def checkShellSubprocessConfinement (env : Environment) (sysrootModules : Std.HashSet Name)
    (shellAndExeMods : List NonEmptyText) (authorizedToolMods : List NonEmptyText)
    (pureMods : List NonEmptyText := []) (valuesPrefixes : List NonEmptyText := []) :
    List ViolationKind :=
  let constMap := envConstMap env
  let targetSet : Std.HashSet String := shellAndExeMods.foldl (fun s m => s.insert m.raw) {}
  let authSet : Std.HashSet String := authorizedToolMods.foldl (fun s m => s.insert m.raw) {}
  let pureModSet : Std.HashSet String := pureMods.foldl (fun s m => s.insert m.raw) {}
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
  -- `INV-ARCH-10`: inspect authorized `*.ExternalTool` modules so they cannot expose unclosed
  -- `IO.Process` wrappers taking raw `String`/`System.FilePath`/`IO.Process.SpawnArgs` commands.
  let authDecls : List (Name × ConstantInfo) :=
    foldConstants env [] fun acc nm ci =>
      match ci with
      | .quotInfo _ | .thmInfo _ | .inductInfo _ | .ctorInfo _ | .recInfo _ => acc
      | _ => if isInModuleSet env authSet nm then (nm, ci) :: acc else acc
  let authDirectViols : List ViolationKind :=
    authDecls.flatMap fun (nm, ci) =>
      let used := ci.getUsedConstantsAsSet
      let usesSpawn := used.foldl (init := false) fun hit c => hit || isDirectSpawnOrArgsConst c
      if !usesSpawn then []
      else
        let paramKinds := (collectParamDomains ci.type).map
          (classifyToolParam env constMap pureModSet valuesPrefixes)
        let hasRawStrOrArgs := paramKinds.any (· matches .rawStringOrSpawnArgs)
        let hasRawFilePath := paramKinds.any (· matches .rawFilePath)
        let hasClosedDomain := paramKinds.any (· matches .closedDomainInductive)
        let literalCmdOnly :=
          match ci.value? with
          | some v => allDirectSpawnCallsHaveLiteralCmd v
          | none => false
        let rawStrViol :=
          if hasRawStrOrArgs then
            [mkViol .unauthorizedSubprocess nm.toString
              "authorized ExternalTool subprocess declaration must not take a raw String/SpawnArgs parameter (INV-ARCH-10)"]
          else []
        let rawPathViol :=
          if hasRawFilePath && (!Lean.isPrivateName nm || !literalCmdOnly) then
            [mkViol .unauthorizedSubprocess nm.toString
              "authorized ExternalTool subprocess declaration must not take a raw System.FilePath command parameter (INV-ARCH-10)"]
          else []
        let unclosedTargetViol :=
          if !literalCmdOnly && !hasClosedDomain then
            [mkViol .unauthorizedSubprocess nm.toString
              "authorized ExternalTool dynamic subprocess spawn must be parameterized by a closed pure-domain inductive (e.g. ExternalTool) (INV-ARCH-10)"]
          else []
        rawStrViol ++ rawPathViol ++ unclosedTargetViol
  -- Also refuse any PUBLIC declaration in `authorizedToolModules` that transitively reaches a
  -- subprocess spawn while taking a raw `String`/`System.FilePath`/`IO.Process.SpawnArgs` parameter.
  let authPublicWithRawParam : List Name :=
    authDecls.filterMap fun (nm, ci) =>
      if Lean.isPrivateName nm then none
      else
        let paramKinds := (collectParamDomains ci.type).map
          (classifyToolParam env constMap pureModSet valuesPrefixes)
        if paramKinds.any (fun k => k matches .rawStringOrSpawnArgs || k matches .rawFilePath) then
          some nm
        else none
  let visitAuthPublic (root : Name) (cur : Name) (info? : Option ConstantInfo) :
      List ViolationKind × List Name :=
    if isProcessSpawnConst cur then
      ([mkViol .unauthorizedSubprocess root.toString
          s!"public ExternalTool declaration taking a raw String/FilePath/SpawnArgs parameter reaches subprocess primitive '{cur}' (INV-ARCH-10)"], [])
    else
      match info? with
      | none => ([], [])
      | some (.thmInfo _) => ([], [])
      | some ci =>
        if !isInModuleSet env authSet cur then ([], [])
        else ([], usedConstants ci)
  let authTransitiveViols :=
    walkConstants env [] (authPublicWithRawParam.map fun r => (r, r)) visitAuthPublic fun root cur =>
      mkViol .unresolvedConstant root.toString s!"authorized ExternalTool traversal exceeded environment size at '{cur}'"
  ffiViols ++ authDirectViols ++ authTransitiveViols ++
    walkConstants env [] (roots.map fun r => (r, r)) visit fun root cur =>
      mkViol .unresolvedConstant root.toString s!"subprocess traversal exceeded environment size at '{cur}'"

private def envHasModule (env : Environment) (modName : Name) : Bool :=
  (env.header.moduleNames.idxOf? modName).isSome

private def lastNameComponent : Name → String
  | .str _ s => s
  | _ => ""

private def isCompilerAuxDecl (env : Environment) (nm : Name) : Bool :=
  Lean.isPrivateName nm ||
  nm.hasMacroScopes ||
  hasTrampolineAuxComponent nm ||
  env.isProjectionFn nm ||
  isMatchAuxDecl env nm ||
  Lean.isAuxRecursor env nm ||
  isCompilerSafeRecAux env nm

private def isIOReturnTypeGo (m : Std.HashMap Name ConstantInfo) (unfolded : List Name)
    (hnd : unfolded.Nodup) (hsub : ∀ n ∈ unfolded, n ∈ m) (e : Expr) : Bool :=
  let ret := peelMData (returnTypeOf e)
  match ret.getAppFn with
  | .const nm lvls =>
    if isForbiddenIOMonadName nm then true
    else
      match hfind : m[nm]? with
      | some (.defnInfo dv) =>
        if hnot : nm ∉ unfolded then
          have hmem : nm ∈ m := (Std.HashMap.getElem?_eq_some_iff.mp hfind).1
          have hnd' : (nm :: unfolded).Nodup := List.nodup_cons.mpr ⟨hnot, hnd⟩
          have hsub' : ∀ n ∈ nm :: unfolded, n ∈ m := fun n hn =>
            match List.mem_cons.mp hn with
            | .inl h => h ▸ hmem
            | .inr h => hsub n h
          let body := dv.value.instantiateLevelParams dv.levelParams lvls
          let reduced := ret.getAppArgs.foldl (init := body) fun fn arg =>
            match peelMData fn with
            | .lam _ _ b _ => b.instantiate1 arg
            | other => .app other arg
          isIOReturnTypeGo m (nm :: unfolded) hnd' hsub' reduced
        else false
      | _ => false
  | _ => false
termination_by m.size - unfolded.length
decreasing_by
  simp_wf
  exact unfold_measure_lt hnd hsub ‹_› ‹_›

private def isIOReturnType (m : Std.HashMap Name ConstantInfo) (e : Expr) : Bool :=
  isIOReturnTypeGo m [] List.nodup_nil (fun _ h => nomatch h) e

/-- Visit-once reachability search over `env`'s constant dependency graph, descending only into
    non-theorem constants whose defining module lies in `walkableMods` (and never descending past
    `stopMods`). Returns the first reached constant satisfying `hit`, or `none`. -/
private def findReachableConst (env : Environment)
    (walkableMods : Std.HashSet Name) (stopMods : Std.HashSet Name)
    (hit : Name → Bool) (seeds : List Name) : Option Name :=
  let fuel := constantCount env + seeds.length + 1
  let (seen0, queue0) :=
    seeds.foldl (init := (({} : Std.HashSet Name), ([] : List Name))) fun (s, q) n =>
      if s.contains n then (s, q) else (s.insert n, n :: q)
  let rec go (rem : Nat) (seen : Std.HashSet Name) : List Name → Option Name
    | [] => none
    | cur :: queue =>
      match rem with
      | 0 => none
      | r + 1 =>
        if hit cur then some cur
        else
          match moduleNameOf env cur with
          | some mn =>
            if stopMods.contains mn || !walkableMods.contains mn then
              go r seen queue
            else
              match env.find? cur with
              | none => go r seen queue
              | some (.thmInfo _) => go r seen queue
              | some ci =>
                let next := usedConstants ci
                let (seen', queue') := next.foldl (init := (seen, queue)) fun (s, q) c =>
                  if s.contains c then (s, q) else (s.insert c, c :: q)
                go r seen' queue'
          | none => go r seen queue
  go fuel seen0 queue0

/-- Enforce `Region`-driven shell entrypoint confinement when a repository declares
    `[exophial].chartModule` and `[exophial].trampolineModule`:
    1. Both keys must be paired (if both are `.none`, returns `[]`; if only one is `.some`,
       refuses with `.invalidBuildGraph`).
    2. `chartModule` must be a pure core module (in `pureMods`, never in `shellMods`), present in
       `env`, and must declare at least one public `structure`/`inductive` (the pure `Region` /
       state-machine abstraction).
    3. `trampolineModule` must be a `shellLib` module (in `shellMods`, never in `pureMods`),
       present in `env`, and must transitively reference at least one declaration from
       `chartModule`.
    4. Every public `IO` runner declaration in `trampolineModule` must transitively reference
       `chartModule`, preventing ad-hoc imperative entrypoints inside `trampolineModule` from
       bypassing the pure statechart.
    5. Every `main` entrypoint declaration in `exeMods` must transitively reach `trampolineModule`
       and must NOT bypass `trampolineModule` to call `authorizedToolModules` or other `shellLib`
       modules directly. -/
def checkShellRegionConfinement (env : Environment) (snap : BuildGraphSnapshot)
    (pureMods shellMods exeMods : List Name) : List ViolationKind :=
  match snap.chartModule, snap.trampolineModule with
  | .none, .none => []
  | .some cm, .none =>
    [mkViol .invalidBuildGraph "lakefile.toml"
      s!"[exophial].chartModule '{cm.raw}' requires paired [exophial].trampolineModule"]
  | .none, .some tm =>
    [mkViol .invalidBuildGraph "lakefile.toml"
      s!"[exophial].trampolineModule '{tm.raw}' requires paired [exophial].chartModule"]
  | .some cm, .some tm =>
    let chartName := cm.raw.toName
    let trampName := tm.raw.toName
    let pureSet : Std.HashSet Name := pureMods.foldl (fun s m => s.insert m) {}
    let shellSet : Std.HashSet Name := shellMods.foldl (fun s m => s.insert m) {}
    let exeSet : Std.HashSet Name := exeMods.foldl (fun s m => s.insert m) {}
    let placementViols : List ViolationKind :=
      (if cm == tm then
        [mkViol .invalidBuildGraph "lakefile.toml"
          s!"[exophial].chartModule and trampolineModule cannot both be '{cm.raw}'"]
       else []) ++
      (if shellSet.contains chartName then
        [mkViol .invalidBuildGraph cm.raw
          s!"[exophial].chartModule '{cm.raw}' belongs to shellLib instead of pure core"]
       else if !pureSet.contains chartName then
        [mkViol .invalidBuildGraph cm.raw
          s!"[exophial].chartModule '{cm.raw}' is not a pure core module"]
       else if !envHasModule env chartName then
        [mkViol .invalidBuildGraph cm.raw
          s!"[exophial].chartModule '{cm.raw}' is missing from the elaborated Lean.Environment"]
       else []) ++
      (if pureSet.contains trampName then
        [mkViol .invalidBuildGraph tm.raw
          s!"[exophial].trampolineModule '{tm.raw}' belongs to pure core instead of shellLib"]
       else if !shellSet.contains trampName then
        [mkViol .invalidBuildGraph tm.raw
          s!"[exophial].trampolineModule '{tm.raw}' is not a shellLib module"]
       else if !envHasModule env trampName then
        [mkViol .invalidBuildGraph tm.raw
          s!"[exophial].trampolineModule '{tm.raw}' is missing from the elaborated Lean.Environment"]
       else [])
    if !placementViols.isEmpty then placementViols
    else
      let constMap := envConstMap env
      let chartHasRegionType : Bool :=
        foldConstants env false fun hit nm ci =>
          if hit then true
          else if moduleNameOf env nm == some chartName && !Lean.isPrivateName nm then
            match ci with
            | .inductInfo _ => true
            | _ => false
          else false
      let chartTypeViols : List ViolationKind :=
        if chartHasRegionType then []
        else
          [mkViol .invalidBuildGraph cm.raw
            s!"[exophial].chartModule '{cm.raw}' must declare at least one pure Region / state-machine structure or inductive type"]
      if !chartTypeViols.isEmpty then chartTypeViols
      else
        let pureAndShellSet : Std.HashSet Name :=
          shellSet.fold (fun s m => s.insert m) pureSet
        let allLocalSet : Std.HashSet Name :=
          exeSet.fold (fun s m => s.insert m) pureAndShellSet
        let exeAndShellSet : Std.HashSet Name :=
          exeSet.fold (fun s m => s.insert m) shellSet
        let trampStopSet : Std.HashSet Name := ({} : Std.HashSet Name).insert trampName
        let authToolMod? : Option Name :=
          match snap.shellLib with
          | .named s => some (s.raw ++ ".ExternalTool").toName
          | .unnamed => none
        let (trampDecls, trampPublicIORunners, mainDecls) :=
          foldConstants env (([] : List Name), ([] : List Name), ([] : List Name)) fun (td, ioR, md) nm ci =>
            match moduleNameOf env nm with
            | some mn =>
              if mn == trampName then
                match ci with
                | .defnInfo dv =>
                  let td' := nm :: td
                  let ioR' :=
                    if !isCompilerAuxDecl env nm && isIOReturnType constMap dv.type then nm :: ioR
                    else ioR
                  (td', ioR', md)
                | .opaqueInfo ov =>
                  let td' := nm :: td
                  let ioR' :=
                    if !isCompilerAuxDecl env nm && isIOReturnType constMap ov.type then nm :: ioR
                    else ioR
                  (td', ioR', md)
                | _ => (td, ioR, md)
              else if exeSet.contains mn then
                match ci with
                | .defnInfo _ | .opaqueInfo _ =>
                  if !Lean.isPrivateName nm && (nm == `main || lastNameComponent nm == "main") then
                    (td, ioR, nm :: md)
                  else (td, ioR, md)
                | _ => (td, ioR, md)
              else (td, ioR, md)
            | none => (td, ioR, md)
        let reachesChart (seeds : List Name) : Bool :=
          (findReachableConst env pureAndShellSet {} (fun c => moduleNameOf env c == some chartName) seeds).isSome
        let trampViols : List ViolationKind :=
          if !reachesChart trampDecls then
            [mkViol .shellBypassesRegion tm.raw
              s!"trampolineModule '{tm.raw}' does not transitively reference any declaration from chartModule '{cm.raw}'"]
          else
            trampPublicIORunners.filterMap fun nm =>
              if reachesChart [nm] then none
              else
                some (mkViol .shellBypassesRegion nm.toString
                  s!"public IO runner '{nm}' in trampolineModule '{tm.raw}' does not transitively reference chartModule '{cm.raw}'")
        let mainViols : List ViolationKind :=
          mainDecls.flatMap fun nm =>
            let reachViol :=
              match findReachableConst env allLocalSet {} (fun c => moduleNameOf env c == some trampName) [nm] with
              | some _ => []
              | none =>
                [mkViol .shellBypassesRegion nm.toString
                  s!"executable entrypoint '{nm}' does not transitively dispatch through trampolineModule '{tm.raw}'"]
            let bypassViol :=
              match findReachableConst env exeAndShellSet trampStopSet
                  (fun c => match moduleNameOf env c with | some mn => shellSet.contains mn && mn != trampName | none => false)
                  [nm] with
              | none => []
              | some bypassed =>
                let bypassedMod := match moduleNameOf env bypassed with | some mn => mn.toString | none => "<unknown>"
                let kindLabel :=
                  if authToolMod? == moduleNameOf env bypassed then "authorized ExternalTool module"
                  else "shellLib module"
                [mkViol .shellBypassesRegion nm.toString
                  s!"executable entrypoint '{nm}' bypasses trampolineModule '{tm.raw}' to call '{bypassed}' in {kindLabel} '{bypassedMod}'"]
            reachViol ++ bypassViol
        trampViols ++ mainViols

/-- Enforce production safety (`sorry`, `unsafe`, `partial`/`opaque` outside `@[extern]` in
    authorized `ExternalTool` modules, `partial_fixpoint`, non-standard axioms, `Init.Util` debug
    trace escapes, compiler extensions, and structural `!`/`getD`/panic/`pathExists`/`isDir` escape
    hatches) across all shell libraries and production executables in `O(V + E)` time. -/
def checkProdSafety (env : Environment) (sysrootModules : Std.HashSet Name)
    (shellAndExeMods : List NonEmptyText) (authorizedToolMods : List NonEmptyText)
    (allowCompilerExtMods : List NonEmptyText := []) :
    List ViolationKind :=
  let targetSet : Std.HashSet String := shellAndExeMods.foldl (fun s m => s.insert m.raw) {}
  let authSet : Std.HashSet String := authorizedToolMods.foldl (fun s m => s.insert m.raw) {}
  let allowExtSet : Std.HashSet String := allowCompilerExtMods.foldl (fun s m => s.insert m.raw) {}
  let compilerExtTargetSet : Std.HashSet String :=
    shellAndExeMods.foldl (init := {}) fun s m =>
      if allowExtSet.contains m.raw then s else s.insert m.raw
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
    compilerExtViolationsInModules env compilerExtTargetSet "production shell/exe" ++
    checkReachableAxiomsBatch env thmRoots ++
    checkReachableAxiomsBatch env defRoots sysrootModules

/-! ### Section 4: Strict 1-to-1 `/-- Concept: ... -/` Docstring Extraction -/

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
