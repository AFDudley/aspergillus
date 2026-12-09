import Lean
import Lean.Data.Json
import Lake.Load.Toml
import Lake.Config.Glob
import Lake.Toml.Decode
import AspergillusV2.TypeDoctrine
import AspergillusV2.ProofQuality
import AspergillusV2.Types.Values
import AspergillusV2.Types.Domain
import AspergillusV2Shell.ExternalTool
import AspergillusV2Shell.Store

/-!
  Thin Lake build-graph + `Lean.Environment` loader and `AspergillusV2.TypeDoctrine` runner
  (`AspergillusV2Shell.Doctrine`).
  - Zero hand-rolled TOML parsing: decodes `lakefile.toml` directly through Lake's own
    `Lake.Toml.loadToml`, `Lake.PackageConfig.decodeToml`, `Lake.LeanLibConfig.decodeToml`,
    `Lake.LeanExeConfig.decodeToml`, and `Lake.Glob.forEachModuleIn`.
  - Verifies `.olean` freshness via Lake's content-hash check (`lake --no-build --rehash build`)
    plus `.setup.json` strict-option verification and mandatory `lean-toolchain` regular file.
  - Zero `System.FilePath.pathExists`; all subprocesses confined to `ExternalTool`.
  - `buildDir` is Lake's decoded `Lake.PackageConfig.buildDir`; the `.olean` search path is set
    directly (never from the ambient `LEAN_PATH`), and every local declaration is replayed through
    `Lean.Kernel.Environment.replay` (`docs/invariants.md` INV-ARCH-09).
-/

namespace AspergillusV2Shell.Doctrine

open Lean (Json)
open AspergillusV2.Types.Values
open AspergillusV2.Types.Domain
open AspergillusV2Shell.ExternalTool
open AspergillusV2Shell.Store
open AspergillusV2.TypeDoctrine

structure CleanSummary where
  packageName     : PackageName
  concepts        : List ConceptBinding
  checkedDecls    : Nat
  checkedTheorems : Nat
  deriving Repr, BEq

inductive CheckOutcome where
  | clean      (summary : CleanSummary)
  | violations (items : List ViolationKind)
  deriving Repr, BEq

private def optValToString : Lean.LeanOptionValue → String
  | .ofString s => s
  | .ofBool b   => toString b
  | .ofNat n    => toString n

private def decodeLeanOpts (opts : Array Lean.LeanOption) : Except String (List DecodedLeanOption) :=
  opts.toList.mapM fun o => do
    let k ← NonEmptyText.parse o.name.toString
    let v ← NonEmptyText.parse (optValToString o.value)
    pure { key := k, value := v }

private def parseNonEmptyList (xs : Array String) : Except String (List NonEmptyText) :=
  xs.toList.mapM NonEmptyText.parse

private def normalizeRelDir (p : System.FilePath) : String :=
  let s := p.toString.trimAscii.toString
  let parts := (s.splitOn "/").filter fun seg => !seg.isEmpty && seg != "."
  String.intercalate "/" parts

private def joinRelDir (a b : System.FilePath) : String :=
  let na := normalizeRelDir a
  let nb := normalizeRelDir b
  if na.isEmpty then nb
  else if nb.isEmpty then na
  else na ++ "/" ++ nb

private def moduleRelPathIn (srcDirNorm : String) (modName : String) : String :=
  let base := String.intercalate "/" (modName.splitOn ".") ++ ".lean"
  if srcDirNorm.isEmpty then base else srcDirNorm ++ "/" ++ base

private def moduleDirPrefixIn (srcDirNorm : String) (modName : String) : String :=
  let base := String.intercalate "/" (modName.splitOn ".") ++ "/"
  if srcDirNorm.isEmpty then base else srcDirNorm ++ "/" ++ base

private def relPathToModuleName (srcDirNorm : String) (relPath : String) : String :=
  let stripped :=
    if !srcDirNorm.isEmpty && relPath.startsWith (srcDirNorm ++ "/") then
      (relPath.drop (srcDirNorm.length + 1)).toString
    else relPath
  let noExt := if stripped.endsWith ".lean" then (stripped.dropEnd 5).toString else stripped
  String.intercalate "." ((noExt.splitOn "/").filter (fun s => !s.isEmpty))

private def moduleToSetupJsonPath (irDir : System.FilePath) (modName : String) : System.FilePath :=
  let rel := String.intercalate "/" (modName.splitOn ".") ++ ".setup.json"
  irDir / rel

private def formatTomlDecodeErrors (scope : String) (errs : Array Lake.Toml.DecodeError) : String :=
  let msgs := errs.toList.map (·.msg)
  s!"Lake TOML decode error(s) in {scope}: {String.intercalate "; " msgs}"

private def verifySetupJsonOptions (setupPath : System.FilePath) (modName : String) :
    ShellM (Option String) := do
  let remedy := NonEmptyText.ofLiteral "run `lake build` so .olean and .setup.json reflect lakefile.toml options"
  match ← probePathShell "olean: " remedy setupPath with
  | .absent =>
    return some s!"{modName}: missing Lake setup metadata {setupPath}"
  | .directory | .symlink | .other =>
    return some s!"{modName}: Lake setup metadata {setupPath} is not a regular file"
  | .regularFile =>
    let txt ← tryShellIO "olean: " remedy (IO.FS.readFile setupPath)
    match Json.parse txt with
    | .error e => return some s!"{modName}: malformed JSON in {setupPath}: {e}"
    | .ok (.obj obj) =>
      match obj.get? "options" with
      | some (.obj opts) =>
        let checkBool (key : String) (expected : Bool) : Option String :=
          match opts.get? key with
          | some (.bool b) =>
            if b == expected then none
            else some s!"{modName}: compiled with {key}={b} (expected {expected})"
          | _ => some s!"{modName}: compiled without explicit {key}={expected} in .setup.json"
        let errs := [
          checkBool "autoImplicit" false,
          checkBool "relaxedAutoImplicit" false,
          checkBool "warningAsError" true
        ].filterMap id
        if errs.isEmpty then return none
        else return some (String.intercalate "; " errs)
      | _ => return some s!"{modName}: missing 'options' object in {setupPath}"
    | .ok _ => return some s!"{modName}: non-object JSON in {setupPath}"

private structure DiscoveredBuildGraph where
  snapshot       : BuildGraphSnapshot
  pkgSrcDirNorm  : String
  modToRelPath   : Std.HashMap String String
  checkedModules : List NonEmptyText
  buildTargets   : List String
  /-- Lake's decoded `buildDir` resolved against the repository root (`lake` itself resolves it so). -/
  buildDir       : System.FilePath

private def decodeExophialSection (tbl : Lake.Toml.Table) (remedy : NonEmptyText) :
    ShellM (PackageName × PackageName) := do
  match tbl.find? `exophial with
  | none => return (.unnamed, .unnamed)
  | some (.table _ etbl) =>
    let mut insp : PackageName := .unnamed
    let mut shell : PackageName := .unnamed
    for (k, v) in etbl.items do
      match k.toString, v with
      | "inspectionLib", .string _ s =>
        let ne ← liftPure "build-graph: " remedy (NonEmptyText.parse s.trimAscii.toString)
        insp := .named ne
      | "shellLib", .string _ s =>
        let ne ← liftPure "build-graph: " remedy (NonEmptyText.parse s.trimAscii.toString)
        shell := .named ne
      | key, _ =>
        throw (mkRefusal "build-graph: "
          s!"invalid or unknown key '{key}' in [exophial] section of lakefile.toml"
          remedy)
    return (insp, shell)
  | some _ =>
    throw (mkRefusal "build-graph: " "[exophial] in lakefile.toml must be a TOML table" remedy)

private def discoverBuildGraph (repo : TargetRepo) : ShellM (Option DiscoveredBuildGraph) := do
  let root := System.FilePath.mk repo.path.raw
  let lakefilePath := root / "lakefile.toml"
  let lakefileLeanPath := root / "lakefile.lean"
  let allLeanRel ← listRepoLeanFiles
  let lakeRemedy := NonEmptyText.ofLiteral "ensure lakefile.toml is valid TOML 1.0 declaring Lean targets and strict options"

  match ← probePathShell "build-graph: " lakeRemedy lakefileLeanPath with
  | .absent => pure ()
  | .regularFile | .directory | .symlink | .other =>
    throw (mkRefusal "build-graph: "
      s!"lakefile.lean is forbidden (Lake prioritizes lakefile.lean over lakefile.toml) in {repo.path.raw}"
      (NonEmptyText.ofLiteral "delete lakefile.lean and declare the build graph solely in lakefile.toml"))

  match ← probePathShell "build-graph: " lakeRemedy lakefilePath with
  | .absent =>
    if !allLeanRel.isEmpty then
      throw (mkRefusal "build-graph: "
        s!"Lean source files present without lakefile.toml in {repo.path.raw} (fail-closed)"
        (NonEmptyText.ofLiteral "add a strict lakefile.toml declaring your Lean targets and options"))
    return none
  | .directory | .symlink | .other =>
    throw (mkRefusal "build-graph: "
      s!"lakefile.toml is not a regular file in {repo.path.raw}"
      lakeRemedy)
  | .regularFile =>
    let lakeToml ← tryShellIO "build-graph: " lakeRemedy (IO.FS.readFile lakefilePath)
    let ictx := Lean.Parser.mkInputContext lakeToml lakefilePath.toString
    let tbl ← match ← (Lake.Toml.loadToml ictx).toIO' with
      | .ok t => pure t
      | .error msgLog =>
        let msgs ← msgLog.toList.mapM (fun m => m.toString)
        throw (mkRefusal "build-graph: "
          s!"malformed TOML in lakefile.toml: {String.intercalate "; " msgs}"
          lakeRemedy)

    let pkgNameStr :=
      match (tbl.tryDecodeD `name "").run #[] with
      | .ok s _ => s.trimAscii.toString
      | .error e _ => nomatch e
    let pkgNameLean := pkgNameStr.toName
    let (pkgCfg, pkgErrs) :=
      match (@Lake.PackageConfig.decodeToml pkgNameLean pkgNameLean tbl).run #[] with
      | .ok cfg errs => (cfg, errs)
      | .error e _ => nomatch e
    if !pkgErrs.isEmpty then
      throw (mkRefusal "build-graph: " (formatTomlDecodeErrors "package" pkgErrs) lakeRemedy)

    let packageName : PackageName ←
      if pkgNameStr.isEmpty then pure .unnamed
      else pure (.named (← liftPure "build-graph: " lakeRemedy (NonEmptyText.parse pkgNameStr)))
    let testDriver : PackageName ←
      if pkgCfg.testDriver.trimAscii.toString.isEmpty then pure .unnamed
      else pure (.named (← liftPure "build-graph: " lakeRemedy (NonEmptyText.parse pkgCfg.testDriver.trimAscii.toString)))
    let defaultTargetsRaw :=
      match (tbl.tryDecodeD `defaultTargets (#[] : Array String)).run #[] with
      | .ok xs _ => xs
      | .error e _ => nomatch e
    let defaultTargets ← liftPure "build-graph: " lakeRemedy (parseNonEmptyList defaultTargetsRaw)
    let (inspectionLib, shellLib) ← decodeExophialSection tbl lakeRemedy
    let pkgLeanOptions ← liftPure "build-graph: " lakeRemedy (decodeLeanOpts pkgCfg.leanOptions)
    let pkgMoreLeanArgs ← liftPure "build-graph: " lakeRemedy (parseNonEmptyList pkgCfg.moreLeanArgs)
    let pkgWeakLeanArgs ← liftPure "build-graph: " lakeRemedy (parseNonEmptyList pkgCfg.weakLeanArgs)
    let pkgSrcDirNorm := normalizeRelDir pkgCfg.srcDir

    let mut modToRel : Std.HashMap String String := {}
    let mut libs : List LibTargetSnapshot := []
    let mut checkedMods : List NonEmptyText := []
    let mut buildTargets : List String := []

    match tbl.find? `lean_lib with
    | none => pure ()
    | some (.array _ items) =>
      for item in items do
        match item with
        | .table _ ltbl =>
          let lNameStr :=
            match (ltbl.tryDecodeD `name "").run #[] with
            | .ok s _ => s.trimAscii.toString
            | .error e _ => nomatch e
          if lNameStr.isEmpty then
            throw (mkRefusal "build-graph: " "[[lean_lib]] missing required `name` field in lakefile.toml" lakeRemedy)
          let lNameLean := lNameStr.toName
          let (libCfg, libErrs) :=
            match (@Lake.LeanLibConfig.decodeToml lNameLean ltbl).run #[] with
            | .ok cfg errs => (cfg, errs)
            | .error e _ => nomatch e
          if !libErrs.isEmpty then
            throw (mkRefusal "build-graph: " (formatTomlDecodeErrors s!"[[lean_lib]] {lNameStr}" libErrs) lakeRemedy)
          let effSrcNorm := joinRelDir pkgCfg.srcDir libCfg.srcDir
          let effSrcDir := if effSrcNorm.isEmpty then root else root / effSrcNorm
          let globModsRef ← IO.mkRef (#[] : Array String)
          for g in libCfg.globs do
            tryShellIO "build-graph: " lakeRemedy do
              g.forEachModuleIn effSrcDir fun m => globModsRef.modify (·.push m.toString)
          let globMods := (← globModsRef.get).toList
          let rootStrs := libCfg.roots.toList.map (·.toString)
          let matchedRelPaths := allLeanRel.filter fun rel =>
            rootStrs.any fun r => rel == moduleRelPathIn effSrcNorm r || rel.startsWith (moduleDirPrefixIn effSrcNorm r)
          let mut libModNames : List String := []
          let mut seenLib : Std.HashSet String := {}
          for rel in matchedRelPaths do
            let mn := relPathToModuleName effSrcNorm rel
            if !mn.isEmpty && !seenLib.contains mn then
              seenLib := seenLib.insert mn
              libModNames := mn :: libModNames
              modToRel := modToRel.insert mn rel
          for gm in globMods do
            if !gm.isEmpty && !seenLib.contains gm then
              seenLib := seenLib.insert gm
              libModNames := gm :: libModNames
              modToRel := modToRel.insert gm (moduleRelPathIn effSrcNorm gm)
          if libModNames.isEmpty then
            throw (mkRefusal "build-graph: "
              s!"declared [[lean_lib]] target '{lNameStr}' (roots={rootStrs}, srcDir='{effSrcNorm}') has zero .lean source files"
              (NonEmptyText.ofLiteral "add .lean modules for declared [[lean_lib]] targets or remove unused entries from lakefile.toml"))
          let libNameNE ← liftPure "build-graph: " lakeRemedy (NonEmptyText.parse lNameStr)
          let libRootsNE ← liftPure "build-graph: " lakeRemedy (parseNonEmptyList rootStrs.toArray)
          let libModsNE ← liftPure "build-graph: " lakeRemedy (parseNonEmptyList libModNames.reverse.toArray)
          let libOpts ← liftPure "build-graph: " lakeRemedy (decodeLeanOpts libCfg.leanOptions)
          let libMore ← liftPure "build-graph: " lakeRemedy (parseNonEmptyList libCfg.moreLeanArgs)
          let libWeak ← liftPure "build-graph: " lakeRemedy (parseNonEmptyList libCfg.weakLeanArgs)
          libs := {
            name         := libNameNE
            roots        := libRootsNE
            modules      := libModsNE
            leanOptions  := libOpts
            moreLeanArgs := libMore
            weakLeanArgs := libWeak
          } :: libs
          checkedMods := checkedMods ++ libModsNE
          buildTargets := lNameStr :: (libModNames ++ buildTargets)
        | _ =>
          throw (mkRefusal "build-graph: " "[[lean_lib]] entry in lakefile.toml must be a table" lakeRemedy)
    | some _ =>
      throw (mkRefusal "build-graph: " "lean_lib in lakefile.toml must be an array of tables" lakeRemedy)

    let mut exes : List ExeTargetSnapshot := []
    match tbl.find? `lean_exe with
    | none => pure ()
    | some (.array _ items) =>
      for item in items do
        match item with
        | .table _ etbl =>
          let eNameStr :=
            match (etbl.tryDecodeD `name "").run #[] with
            | .ok s _ => s.trimAscii.toString
            | .error e _ => nomatch e
          if eNameStr.isEmpty then
            throw (mkRefusal "build-graph: " "[[lean_exe]] missing required `name` field in lakefile.toml" lakeRemedy)
          let eNameLean := eNameStr.toName
          let (exeCfg, exeErrs) :=
            match (@Lake.LeanExeConfig.decodeToml eNameLean etbl).run #[] with
            | .ok cfg errs => (cfg, errs)
            | .error e _ => nomatch e
          if !exeErrs.isEmpty then
            throw (mkRefusal "build-graph: " (formatTomlDecodeErrors s!"[[lean_exe]] {eNameStr}" exeErrs) lakeRemedy)
          let effSrcNorm := joinRelDir pkgCfg.srcDir exeCfg.srcDir
          let rootModStr := exeCfg.root.toString
          let isTestDriver := match testDriver with | .named td => td.raw == eNameStr | .unnamed => false
          let matchedRelPaths := allLeanRel.filter fun rel =>
            rel == moduleRelPathIn effSrcNorm rootModStr || rel.startsWith (moduleDirPrefixIn effSrcNorm rootModStr)
          let mut exeModNames : List String := []
          let mut seenExe : Std.HashSet String := {}
          for rel in matchedRelPaths do
            let mn := relPathToModuleName effSrcNorm rel
            if !mn.isEmpty && !seenExe.contains mn then
              seenExe := seenExe.insert mn
              exeModNames := mn :: exeModNames
              modToRel := modToRel.insert mn rel
          if !isTestDriver && exeModNames.isEmpty then
            throw (mkRefusal "build-graph: "
              s!"declared production [[lean_exe]] '{eNameStr}' (root={rootModStr}, srcDir='{effSrcNorm}') has zero .lean source files"
              (NonEmptyText.ofLiteral "add the root .lean module for each production [[lean_exe]] in lakefile.toml"))
          let exeNameNE ← liftPure "build-graph: " lakeRemedy (NonEmptyText.parse eNameStr)
          let exeRootNE ← liftPure "build-graph: " lakeRemedy (NonEmptyText.parse rootModStr)
          let exeModsNE ← liftPure "build-graph: " lakeRemedy (parseNonEmptyList exeModNames.reverse.toArray)
          let exeOpts ← liftPure "build-graph: " lakeRemedy (decodeLeanOpts exeCfg.leanOptions)
          let exeMore ← liftPure "build-graph: " lakeRemedy (parseNonEmptyList exeCfg.moreLeanArgs)
          let exeWeak ← liftPure "build-graph: " lakeRemedy (parseNonEmptyList exeCfg.weakLeanArgs)
          exes := {
            name         := exeNameNE
            root         := exeRootNE
            modules      := exeModsNE
            leanOptions  := exeOpts
            moreLeanArgs := exeMore
            weakLeanArgs := exeWeak
          } :: exes
          if !isTestDriver then
            checkedMods := checkedMods ++ exeModsNE
            buildTargets := eNameStr :: (exeModNames ++ buildTargets)
        | _ =>
          throw (mkRefusal "build-graph: " "[[lean_exe]] entry in lakefile.toml must be a table" lakeRemedy)
    | some _ =>
      throw (mkRefusal "build-graph: " "lean_exe in lakefile.toml must be an array of tables" lakeRemedy)

    let dedupStr (xs : List String) : List String :=
      (xs.foldl (init := (({} : Std.HashSet String), ([] : List String))) fun (seen, acc) x =>
        if seen.contains x then (seen, acc) else (seen.insert x, x :: acc)).2.reverse

    let snap : BuildGraphSnapshot := {
      packageName     := packageName
      defaultTargets  := defaultTargets
      testDriver      := testDriver
      inspectionLib   := inspectionLib
      shellLib        := shellLib
      pkgLeanOptions  := pkgLeanOptions
      pkgMoreLeanArgs := pkgMoreLeanArgs
      pkgWeakLeanArgs := pkgWeakLeanArgs
      libs            := libs.reverse
      exes            := exes.reverse
    }
    return some {
      snapshot       := snap
      pkgSrcDirNorm  := pkgSrcDirNorm
      modToRelPath   := modToRel
      checkedModules := dedupNonEmpty checkedMods
      buildTargets   := dedupStr buildTargets.reverse
      buildDir       := if pkgCfg.buildDir.isAbsolute then pkgCfg.buildDir else root / pkgCfg.buildDir
    }

/-- Run full build-graph verification, content-hash `.olean` freshness, `.setup.json` option checks,
    and pure `AspergillusV2.TypeDoctrine` inspection against the target repository. -/
def runDoctrineCheck : ShellM CheckOutcome := do
  let repo ← read
  let root := System.FilePath.mk repo.path.raw
  let lakeRemedy := NonEmptyText.ofLiteral "ensure lakefile.toml and lean-toolchain are valid and up-to-date"
  let oleanRemedy := NonEmptyText.ofLiteral "run `lake build` to compile up-to-date .olean artifacts with strict options"
  let envRemedy := NonEmptyText.ofLiteral "run `lake build` and ensure Lean toolchain matches lean-toolchain"
  match ← discoverBuildGraph repo with
  | none =>
    return .clean {
      packageName     := .unnamed
      concepts        := []
      checkedDecls    := 0
      checkedTheorems := 0
    }
  | some disc =>
    let snapViols := checkBuildGraphSnapshot disc.snapshot
    if !snapViols.isEmpty then
      return .violations snapViols
    if disc.checkedModules.isEmpty then
      return .clean {
        packageName     := disc.snapshot.packageName
        concepts        := []
        checkedDecls    := 0
        checkedTheorems := 0
      }

    let toolchainPath := root / "lean-toolchain"
    match ← probePathShell "build-graph: " lakeRemedy toolchainPath with
    | .regularFile => pure ()
    | .absent =>
      throw (mkRefusal "build-graph: " s!"missing required lean-toolchain file in {repo.path.raw} (fail-closed)" lakeRemedy)
    | .directory | .symlink | .other =>
      throw (mkRefusal "build-graph: " s!"lean-toolchain is not a regular file in {repo.path.raw}" lakeRemedy)

    let rehashArgs := #["--no-build", "--rehash", "build"] ++ disc.buildTargets.toArray
    let probed ← liftIOExcept "olean: " oleanRemedy
      (runTool .lake rehashArgs .probeExitStatus (some root))
    match probed with
    | .exitedZero _ _ => pure ()
    | .exitedNonZero code stdout stderr =>
      let detail := (stderr ++ "\n" ++ stdout).trimAscii.toString
      throw (mkRefusal "olean: "
        s!"stale or missing .olean artifact(s) detected by `lake --no-build --rehash build` (exit {code}): {detail}"
        oleanRemedy)

    let irDir := disc.buildDir / "ir"
    let optMismatches := (← disc.checkedModules.mapM fun m =>
      verifySetupJsonOptions (moduleToSetupJsonPath irDir m.raw) m.raw).filterMap id
    if !optMismatches.isEmpty then
      throw (mkRefusal "olean: "
        s!".olean build-option mismatch detected: {String.intercalate "; " optMismatches}"
        oleanRemedy)

    let oleanDir := disc.buildDir / "lib" / "lean"
    let sysroot ← liftIOExcept "lean-env: " envRemedy (findLeanSysroot (some root))
    let lakeSearchPath ← liftIOExcept "lean-env: " envRemedy (findLeanSearchPath (some root))
    -- The ambient `LEAN_PATH` is never consulted: `initSearchPath` would read it, so the search
    -- path is set directly from the build directory, Lake's scrubbed view, and the sysroot.
    let searchPath := (oleanDir :: lakeSearchPath) ++ [sysroot / "lib" / "lean"]
    let env ← liftIOExcept "lean-env: " envRemedy (do
      try
        Lean.searchPathRef.set searchPath
        let imports := (disc.checkedModules.map fun m => { module := m.raw.toName : Lean.Import }).toArray
        let e ← Lean.importModules imports {}
        return .ok e
      catch e =>
        return .error s!"Lean.importModules failed during TypeDoctrine inspection: {e}")

    -- Every local declaration is re-checked by the kernel against a base environment holding only
    -- the external imports, so a `.olean` built with `debug.skipKernelTC` cannot carry forged proofs.
    let (localConsts, externalModules) := localReplayInputs env disc.checkedModules
    let externalImports : Array Lean.Import :=
      if externalModules.isEmpty then #[{ module := `Init }]
      else externalModules.toArray.map fun m => { module := m }
    liftIOExcept "kernel-replay: " envRemedy (do
      try
        let baseEnv ← Lean.importModules externalImports {}
        let _ ← Lean.Kernel.Environment.replay localConsts baseEnv.toKernelEnv
        return .ok ()
      catch e =>
        return .error s!"kernel-replay: the Lean kernel rejected a local declaration of a built .olean: {e}")

    let bg := analyzeBuildGraphFromEnv disc.snapshot env
    let rep := checkEnvironment env bg.domainPureModules bg.inspectionPureModules
    let shellProcViols := checkShellSubprocessConfinement env bg.shellAndExeModules bg.authorizedToolModules
    let prodSafetyViols := checkProdSafety env bg.shellAndExeModules
    let (conceptsRaw, conceptViols) := extractAndCheckConceptDocstrings env bg.pureModules

    let pureSourceFacts ← bg.pureModules.mapM fun (modNE : NonEmptyText) => do
      let rel : String := match disc.modToRelPath.get? modNE.raw with
        | some r => r
        | none   => moduleRelPathIn disc.pkgSrcDirNorm modNE.raw
      let fullPath := root / rel
      let src ← tryShellIO "lean-parse: " envRemedy (IO.FS.readFile fullPath)
      let inputCtx := Lean.Parser.mkInputContext src rel
      let (_, initSt, _) ← tryShellIO "lean-parse: " envRemedy (Lean.Parser.parseHeader inputCtx)
      pure (checkPureSourceCommands env modNE inputCtx initSt)
    let evalViols := pureSourceFacts.flatten
    let proofQualityViols := AspergillusV2.ProofQuality.checkProofQuality env bg.pureModules

    let allViolations :=
      bg.violations ++ shellProcViols ++ prodSafetyViols ++ evalViols ++
      conceptViols ++ rep.violations ++ proofQualityViols

    if !allViolations.isEmpty then
      return .violations allViolations

    let conceptTyped ← liftPure "concept: " (NonEmptyText.ofLiteral "fix empty Concept docstring")
      (conceptsRaw.mapM fun (dn, s) => do
        let d ← NonEmptyText.parse dn
        let t ← NonEmptyText.parse s
        pure { declName := d, sentence := t : ConceptBinding })

    return .clean {
      packageName     := disc.snapshot.packageName
      concepts        := conceptTyped
      checkedDecls    := rep.checkedDeclarations.length
      checkedTheorems := rep.checkedTheorems.length
    }

end AspergillusV2Shell.Doctrine
