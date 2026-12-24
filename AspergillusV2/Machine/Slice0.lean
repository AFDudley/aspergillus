import AspergillusV2.Cli
import AspergillusV2.Certificate
import AspergillusV2.CstBudget
import AspergillusV2.KernelEnv
import AspergillusV2.TypeDoctrine
import AspergillusV2.Types.NonEmpty
import AspergillusV2.Types.Values
import AspergillusV2.Types.Values.Count
import AspergillusV2.Types.Domain

/-!
  Topology-2 pure explicit `Machine` (`AspergillusV2.Machine.Slice0`,
  `INV-CORE-01..02`, `INV-TEMP-01..04`, `docs/process.md` §7).
  - Zero `IO`, zero `Lean.Json`, zero `partial`, zero `sorry`; zero raw primitive in any
    `structure`/`inductive` field (`Event.argsReceived` carries `CliArg`, not `String`).
  - `step` is total with zero catch-all arms on `State` or `Event` (Stratum 5): an event
    inadmissible in the current state terminates in a closed protocol-fault refusal.
  - Stratum-3 kernel proofs: strict rank decrease (termination), `done` absorbing, refusals
    terminate, violations/findings never become clean, every `State` constructor reachable, and a
    computed tour traversing every `EffectTag` and every `OutcomeTag`.
-/

namespace AspergillusV2.Machine.Slice0

open AspergillusV2.Cli
open AspergillusV2.Certificate
open AspergillusV2.CstBudget
open AspergillusV2.TypeDoctrine
open AspergillusV2.Types
open AspergillusV2.Types.Values
open AspergillusV2.Types.Domain
open AspergillusV2.WorkspaceLayout

/-- Closed process exit classification. -/
inductive ExitCode where
  | ok
  | refusal
  | parseError
  deriving Repr, DecidableEq

namespace ExitCode

def toUInt32 : ExitCode → UInt32
  | .ok         => 0
  | .refusal    => 1
  | .parseError => 2

end ExitCode

/-- Pending repository action selected after resolving the repository path. -/
inductive PendingAction where
  | check
  | temper (temperMode : TemperMode) (modSel : ModuleSelection) (rebuild : RebuildPolicy)
  deriving Repr, BEq, DecidableEq

inductive EffectTag where
  | resolveRepoPath
  | runDoctrineCheck
  | runTemperCheck
  | runCstBudget
  deriving Repr, DecidableEq

namespace EffectTag

def all : List EffectTag := [.resolveRepoPath, .runDoctrineCheck, .runTemperCheck, .runCstBudget]

@[simp] theorem mem_all (t : EffectTag) : t ∈ all := by
  cases t <;> simp [all]

theorem all_nodup : all.Nodup := by decide

end EffectTag

/-- Closed shell effect requested by the machine. -/
inductive Effect where
  | resolveRepoPath  (selection : RepoSelection) (pkgScope : PackageScope) (replayExternal : ExternalReplayPolicy)
  | runDoctrineCheck (repo : TargetRepo)
  | runTemperCheck   (temperMode : TemperMode) (modSel : ModuleSelection) (rebuild : RebuildPolicy) (repo : TargetRepo)
  | runCstBudget     (baseDir : NonEmptyText) (targetDir : NonEmptyText) (cap : FiniteCount)
  deriving Repr, BEq, DecidableEq

namespace Effect

def tag : Effect → EffectTag
  | .resolveRepoPath _ _ _  => .resolveRepoPath
  | .runDoctrineCheck _     => .runDoctrineCheck
  | .runTemperCheck _ _ _ _ => .runTemperCheck
  | .runCstBudget _ _ _     => .runCstBudget

end Effect

/-- Clean doctrine summary (counts are validated `FiniteCount`s). -/
structure CleanReport where
  packageName     : PackageName
  checkedDecls    : FiniteCount
  checkedTheorems : FiniteCount
  deriving Repr, BEq

/-- Closed classification of read-only `temper --check` findings. -/
inductive TemperFindingKind where
  | duplicateDef
  | duplicateTheorem
  | contractionCandidate
  | certFailure
  deriving Repr, BEq, DecidableEq

namespace TemperFindingKind

def code : TemperFindingKind → String
  | .duplicateDef         => "duplicateDef"
  | .duplicateTheorem     => "duplicateTheorem"
  | .contractionCandidate => "contractionCandidate"
  | .certFailure          => "certFailure"

end TemperFindingKind

/-- One structured finding reported by `temper --check` (zero raw primitives). -/
structure TemperFinding where
  kind   : TemperFindingKind
  target : NonEmptyText
  detail : NonEmptyText
  deriving Repr, BEq, DecidableEq

/-- Closed summary of a `temper --check` audit (zero raw primitives). -/
structure TemperSummary where
  packageName           : PackageName
  dedupeDefClones       : FiniteCount
  dedupeTheoremClones   : FiniteCount
  stitchAbstractions    : FiniteCount
  cstCloneGroups        : FiniteCount
  proofBloatHotspots      : FiniteCount
  proofBloatHotspotsTotal : FiniteCount
  contractionCandidates   : FiniteCount
  protectedRoots          : FiniteCount
  certVerdict             : CertVerdict
  diagnostics             : List NonEmptyText
  deriving Repr

namespace TemperSummary

def empty (pkg : PackageName) : TemperSummary :=
  { packageName             := pkg
    dedupeDefClones         := FiniteCount.zero
    dedupeTheoremClones     := FiniteCount.zero
    stitchAbstractions      := FiniteCount.zero
    cstCloneGroups          := FiniteCount.zero
    proofBloatHotspots      := FiniteCount.zero
    proofBloatHotspotsTotal := FiniteCount.zero
    contractionCandidates   := FiniteCount.zero
    protectedRoots          := FiniteCount.zero
    certVerdict             := .unchangedExact
    diagnostics             := [] }

end TemperSummary

/-- Closed kind of an unreferenced private declaration eligible for contraction. -/
inductive DeadPrivateKind where
  | definition
  | theoremDecl
  deriving Repr, BEq, DecidableEq

/-- Single authoritative record for an unreferenced private declaration found in `targetMods`. -/
structure DeadPrivateEntry where
  moduleName : NonEmptyText
  userName   : NonEmptyText
  kind       : DeadPrivateKind
  deriving Repr, BEq, DecidableEq

/-- Walk `.str` ancestors across compiler-generated auxiliary components (`_f`, `_mutual`,
    `_unary`, `eq_*`, `match_*`, `_proof_*`, etc.) to find enclosing declarations present in
    `constMap`. Strictly structurally recursive on `Lean.Name`. -/
private def ancestorAuxParents (constMap : Std.HashMap Lean.Name Lean.ConstantInfo) :
    Lean.Name → List Lean.Name
  | .str parent s =>
    if KernelEnv.isAuxComponent s || s.startsWith "_" then
      let rest := ancestorAuxParents constMap parent
      if constMap.contains parent then parent :: rest else rest
    else []
  | _ => []

/-- Collect outgoing reachability edges inside `inScope`, lifting private compiler-generated
    auxiliary references (`<sibling>._f`, `._mutual`, `._unary`, `.eq_*`, etc.) to their
    enclosing private parent declarations so Lean 4 `mutual ... end` siblings called by live
    declarations are never falsely flagged as dead. -/
private def liveReachEdges (constMap : Std.HashMap Lean.Name Lean.ConstantInfo)
    (inScope : Lean.Name → Bool) (cur : Lean.Name) (ci : Lean.ConstantInfo) : List Lean.Name :=
  if !inScope cur then []
  else
    ci.getUsedConstantsAsSet.foldl (init := []) fun acc dep =>
      if dep == cur || !inScope dep then acc
      else if Lean.isPrivateName dep then
        dep :: (ancestorAuxParents constMap dep ++ acc)
      else
        dep :: acc

/-- True iff `nm` is a compiler-generated auxiliary nested under another compiler auxiliary
    (e.g. `foo.match_1.eq_1`, `foo._mutual.eq_1`). -/
private def isNestedCompilerAux (nm : Lean.Name) : Bool :=
  match nm with
  | .str parent s =>
    KernelEnv.isAuxComponent s &&
    (KernelEnv.isAuxComponent (KernelEnv.lastNameComponent parent) ||
     KernelEnv.hasAuxComponent (KernelEnv.userName parent))
  | _ => false

/-- True iff `nm` is a Lean 4 compiler-generated mutual-block core auxiliary (`._mutual`, `._f`,
    `._unary`) nested under a private declaration in `constMap`. Only wrapper declarations of
    the same `mutual ... end` block directly reference these constants. -/
private def isMutualCompilerAux (constMap : Std.HashMap Lean.Name Lean.ConstantInfo)
    (nm : Lean.Name) : Bool :=
  match nm with
  | .str parent s =>
    (s == "_mutual" || s == "_f" || s == "_unary") &&
    Lean.isPrivateName nm && constMap.contains parent
  | _ => false

/-- True iff `ci` is a `mutual ... end` sibling wrapper sharing a reachable compiler-generated
    mutual-block core auxiliary (`._mutual`, `._f`, `._unary`). -/
private def isLiveViaMutualAux (constMap : Std.HashMap Lean.Name Lean.ConstantInfo)
    (liveReachable : Std.HashSet Lean.Name) (ci : Lean.ConstantInfo) : Bool :=
  ci.getUsedConstantsAsSet.any fun dep =>
    isMutualCompilerAux constMap dep && liveReachable.contains dep

/-- Collect all declaration names registered in Lean's authoritative `@[simp]` extension
    entries across imported modules (works even when `importModules` ran with `loadExts := false`). -/
private def collectSimpRegisteredNames (env : Lean.Environment) : Std.HashSet Lean.Name :=
  let ext := Lean.Meta.simpExtension
  (List.range env.header.moduleNames.size).foldl (init := ({} : Std.HashSet Lean.Name)) fun acc modIdx =>
    (ext.ext.getModuleEntries env modIdx).foldl (init := acc) fun s e =>
      match e with
      | .global se | .scoped _ se =>
        match se with
        | .thm st =>
          match st.origin with
          | .decl nm _ _ => s.insert nm
          | _            => s
        | .toUnfold nm => s.insert nm
        | .toUnfoldThms nm thms => thms.foldl (fun t tn => t.insert tn) (s.insert nm)

/-- True iff `nm` is registered in Lean's authoritative `@[simp]` extension state (as a rewrite
    lemma or a declaration to unfold) or in `simpModSet`. Treating `@[simp]` private declarations
    as live roots prevents dead-private analysis from flagging definitional `@[simp]` lemmas whose
    names vanish from elaborated proof terms. -/
private def isSimpRegistered (env : Lean.Environment) (simpModSet : Std.HashSet Lean.Name)
    (nm : Lean.Name) : Bool :=
  simpModSet.contains nm ||
    let st := Lean.Meta.simpExtension.getState env
    st.toUnfold.contains nm ||
      st.lemmaNames.contains (.decl nm true false) ||
      st.lemmaNames.contains (.decl nm false false) ||
      st.lemmaNames.contains (.decl nm true true) ||
      st.lemmaNames.contains (.decl nm false true)

/-- Pure read-only discovery of unreferenced `private` definitions and theorems eligible for
    contraction inside `targetMods` (single authoritative source shared by `temper --check`
    and mutating `temper`). Uses transitive reachability from non-private, instance, `@[simp]`,
    and non-`defn`/`thm` roots via `KernelEnv.collectReachable` and lifts private compiler
    auxiliaries (`._f`, `._mutual`, `._unary`, etc.) to their enclosing declarations. -/
def findDeadPrivateDeclEntries (env : Lean.Environment) (targetMods : List NonEmptyText)
    (allLocalMods : List NonEmptyText) : List DeadPrivateEntry :=
  let constMap := KernelEnv.envConstMap env
  let simpModSet := collectSimpRegisteredNames env
  let targetModSet : Std.HashSet String := targetMods.foldl (fun s m => s.insert m.raw) {}
  let localModSet : Std.HashSet String := allLocalMods.foldl (fun s m => s.insert m.raw) {}
  let instSet := KernelEnv.collectInstanceSet env localModSet
  let instUserSet := KernelEnv.userNameSet instSet
  let inLocal : Lean.Name → Bool := fun nm => KernelEnv.isInModuleSet env localModSet nm
  let liveRoots : List Lean.Name :=
    KernelEnv.foldConstants env ([] : List Lean.Name) fun acc nm ci =>
      if !inLocal nm then acc
      else if !Lean.isPrivateName nm then nm :: acc
      else if KernelEnv.hasNamePrefixIn instSet nm ||
              KernelEnv.hasNamePrefixIn instUserSet (KernelEnv.userName nm) ||
              isSimpRegistered env simpModSet nm then nm :: acc
      else
        match ci with
        | .defnInfo _ | .thmInfo _ => acc
        | _ => nm :: acc
  let liveReachable : Std.HashSet Lean.Name :=
    KernelEnv.collectReachable constMap (liveReachEdges constMap inLocal) liveRoots
  let raw :=
    KernelEnv.foldConstants env ([] : List DeadPrivateEntry) fun acc nm ci =>
      if !Lean.isPrivateName nm then acc
      else
        match KernelEnv.moduleNameOf env nm with
        | none => acc
        | some modNm =>
          if !targetModSet.contains modNm.toString then acc
          else if isStructuralAuxDecl env nm || KernelEnv.isCompilerParentInternalAux constMap nm || isNestedCompilerAux nm then acc
          else if KernelEnv.hasNamePrefixIn instSet nm ||
                  KernelEnv.hasNamePrefixIn instUserSet (KernelEnv.userName nm) ||
                  isSimpRegistered env simpModSet nm then acc
          else if liveReachable.contains nm || isLiveViaMutualAux constMap liveReachable ci then acc
          else
            match ci with
            | .defnInfo dv =>
              if Lean.isRecCore env nm || (KernelEnv.userName nm).hasMacroScopes ||
                 KernelEnv.isPropOrTypeFormer constMap dv.type ||
                 KernelEnv.hasTypeclassReturnHead (KernelEnv.returnTypeOf dv.type) then acc
              else
                { moduleName := NonEmptyText.ofOr "<mod>" modNm.toString
                  userName   := NonEmptyText.ofOr "<decl>" (KernelEnv.userName nm).toString
                  kind       := .definition } :: acc
            | .thmInfo _ =>
              if (KernelEnv.userName nm).hasMacroScopes then acc
              else
                { moduleName := NonEmptyText.ofOr "<mod>" modNm.toString
                  userName   := NonEmptyText.ofOr "<thm>" (KernelEnv.userName nm).toString
                  kind       := .theoremDecl } :: acc
            | _ => acc
  raw.mergeSort fun a b =>
    a.userName.raw < b.userName.raw ||
      (a.userName.raw == b.userName.raw && a.moduleName.raw ≤ b.moduleName.raw)

/-- Pure read-only discovery of unreferenced `private` definitions and theorems eligible for
    contraction inside `targetMods`. -/
def findDeadPrivateDecls (env : Lean.Environment) (targetMods : List NonEmptyText)
    (allLocalMods : List NonEmptyText) : List TemperFinding :=
  (findDeadPrivateDeclEntries env targetMods allLocalMods).map fun e =>
    let noun := match e.kind with
      | .definition  => "definition"
      | .theoremDecl => "theorem"
    { kind   := .contractionCandidate
      target := e.userName
      detail := NonEmptyText.ofOr "contraction: "
        s!"private {noun} '{e.userName.raw}' is unreferenced and eligible for contraction" }

/-- Pure single-file discovery of unreferenced `private` user declaration names within an
    in-memory elaborated `newConstants` map (used by targeted post-shrink contraction so live
    declarations are never probed). Shares `liveReachEdges`, `isLiveViaMutualAux`, and
    `isSimpRegistered` with `findDeadPrivateDeclEntries`. -/
def findDeadPrivateNamesInConsts (env : Lean.Environment)
    (newConsts : Std.HashMap Lean.Name Lean.ConstantInfo) : Std.HashSet String :=
  let inConsts : Lean.Name → Bool := fun nm => newConsts.contains nm
  let liveRoots : List Lean.Name :=
    newConsts.fold (init := ([] : List Lean.Name)) fun acc nm ci =>
      if !Lean.isPrivateName nm then nm :: acc
      else if isSimpRegistered env {} nm then nm :: acc
      else
        match ci with
        | .defnInfo dv =>
          if KernelEnv.hasTypeclassReturnHead (KernelEnv.returnTypeOf dv.type) then nm :: acc
          else acc
        | .thmInfo _ => acc
        | _ => nm :: acc
  let liveReachable : Std.HashSet Lean.Name :=
    KernelEnv.collectReachable newConsts (liveReachEdges newConsts inConsts) liveRoots
  newConsts.fold (init := {}) fun acc nm ci =>
    if !Lean.isPrivateName nm then acc
    else if isStructuralAuxDecl env nm || KernelEnv.isCompilerParentInternalAux newConsts nm ||
            isNestedCompilerAux nm || isSimpRegistered env {} nm then acc
    else if liveReachable.contains nm || isLiveViaMutualAux newConsts liveReachable ci then acc
    else
      let u := KernelEnv.userName nm
      if u.hasMacroScopes then acc
      else
        match ci with
        | .defnInfo dv =>
          if Lean.isRecCore env nm ||
             KernelEnv.isPropOrTypeFormer newConsts dv.type ||
             KernelEnv.hasTypeclassReturnHead (KernelEnv.returnTypeOf dv.type) then acc
          else acc.insert u.toString
        | .thmInfo _ =>
          acc.insert u.toString
        | _ => acc

/-- Closed terminal outcome; `checkViolations`, `temperFindings`, and `budgetExceeded` are
    non-empty by construction. -/
inductive TerminalOutcome where
  | help
  | parseError      (err : CliParseError)
  | checkClean      (report : CleanReport)
  | checkViolations (items : NonEmpty ViolationKind)
  | temperClean     (summary : TemperSummary)
  | temperFindings  (summary : TemperSummary) (items : NonEmpty TemperFinding)
  | budgetClean     (summary : CstBudgetWithin)
  | budgetExceeded  (violation : CstBudgetViolation)
  | refused         (refusal : Refusal)
  deriving Repr

inductive OutcomeTag where
  | help
  | parseError
  | checkClean
  | checkViolations
  | temperClean
  | temperFindings
  | budgetClean
  | budgetExceeded
  | refused
  deriving Repr, DecidableEq

namespace OutcomeTag

def all : List OutcomeTag :=
  [.help, .parseError, .checkClean, .checkViolations, .temperClean, .temperFindings,
   .budgetClean, .budgetExceeded, .refused]

@[simp] theorem mem_all (t : OutcomeTag) : t ∈ all := by
  cases t <;> simp [all]

theorem all_nodup : all.Nodup := by decide

end OutcomeTag

namespace TerminalOutcome

def tag : TerminalOutcome → OutcomeTag
  | .help               => .help
  | .parseError _       => .parseError
  | .checkClean _       => .checkClean
  | .checkViolations _  => .checkViolations
  | .temperClean _      => .temperClean
  | .temperFindings _ _ => .temperFindings
  | .budgetClean _      => .budgetClean
  | .budgetExceeded _   => .budgetExceeded
  | .refused _          => .refused

def exitCode : TerminalOutcome → ExitCode
  | .help               => .ok
  | .parseError _       => .parseError
  | .checkClean _       => .ok
  | .checkViolations _  => .refusal
  | .temperClean _      => .ok
  | .temperFindings _ _ => .refusal
  | .budgetClean _      => .ok
  | .budgetExceeded _   => .refusal
  | .refused _          => .refusal

end TerminalOutcome

inductive State where
  | awaitingArgs
  | awaitingRepoPath (mode : OutputMode) (action : PendingAction)
  | awaitingDoctrine (mode : OutputMode) (repo : TargetRepo)
  | awaitingTemper   (mode : OutputMode) (repo : TargetRepo)
  | awaitingBudget   (mode : OutputMode)
  | done             (mode : OutputMode) (outcome : TerminalOutcome)
  deriving Repr

/-- Closed shell observation delivered to the pure `Machine`.
    Enforces: INV-CORE-02 -/
inductive Event where
  | argsReceived       (args : List CliArg)
  | repoPathResolved   (repo : TargetRepo)
  | repoPathRefused    (refusal : Refusal)
  | doctrineClean      (report : CleanReport)
  | doctrineViolations (items : NonEmpty ViolationKind)
  | doctrineRefused    (refusal : Refusal)
  | temperClean        (summary : TemperSummary)
  | temperFindings     (summary : TemperSummary) (items : NonEmpty TemperFinding)
  | temperRefused      (refusal : Refusal)
  | budgetWithin       (summary : CstBudgetWithin)
  | budgetExceeded     (violation : CstBudgetViolation)
  | budgetRefused      (refusal : Refusal)
  deriving Repr

/-- Result of one transition: request one effect, or halt with a terminal outcome.
    Enforces: INV-CONTRACT-02 -/
inductive StepResult where
  | emit (next : State) (effect : Effect)
  | halt (mode : OutputMode) (outcome : TerminalOutcome)
  deriving Repr

namespace StepResult

def nextState : StepResult → State
  | .emit next _   => next
  | .halt mode out => .done mode out

def effectTags : StepResult → List EffectTag
  | .emit _ e => [e.tag]
  | .halt _ _ => []

def outcomeTags : StepResult → List OutcomeTag
  | .emit _ _   => []
  | .halt _ out => [out.tag]

end StepResult

namespace State

/-- Well-founded rank: strictly decreases on every transition out of a non-terminal state. -/
def rank : State → Nat
  | .awaitingArgs         => 3
  | .awaitingRepoPath _ _ => 2
  | .awaitingDoctrine _ _ => 1
  | .awaitingTemper _ _   => 1
  | .awaitingBudget _     => 1
  | .done _ _             => 0

end State

/-- Refusal for an event that is inadmissible in the current state (machine bug, fail closed). -/
def protocolFault : Refusal where
  reason := NonEmptyText.ofLiteral "machine received an event that is inadmissible in its current state"
  remedy := NonEmptyText.ofLiteral "report this as an aspergillus bug"

/-- Route the parse result: refuse, show help, or request repository/budget execution. -/
def startFrom : Except CliParseError CliInvocation → StepResult
  | .error e                                  => .halt .text (.parseError e)
  | .ok ⟨mode, .help⟩                         => .halt mode .help
  | .ok ⟨mode, .check pkgScope replay sel⟩    =>
    .emit (.awaitingRepoPath mode .check) (.resolveRepoPath sel pkgScope replay)
  | .ok ⟨mode, .temper tm ms rb pkgScope sel⟩ =>
    .emit (.awaitingRepoPath mode (.temper tm ms rb)) (.resolveRepoPath sel pkgScope .localOnly)
  | .ok ⟨mode, .budget baseDir targetDir cap⟩ =>
    .emit (.awaitingBudget mode) (.runCstBudget baseDir targetDir cap)

/-- Total transition function (zero catch-all arms).
    Enforces: INV-CORE-01 -/
def step : State → Event → StepResult
  | .awaitingArgs, .argsReceived args =>
    startFrom (parseArgs (args.map CliArg.raw))
  | .awaitingArgs, .repoPathResolved _
  | .awaitingArgs, .repoPathRefused _
  | .awaitingArgs, .doctrineClean _
  | .awaitingArgs, .doctrineViolations _
  | .awaitingArgs, .doctrineRefused _
  | .awaitingArgs, .temperClean _
  | .awaitingArgs, .temperFindings _ _
  | .awaitingArgs, .temperRefused _
  | .awaitingArgs, .budgetWithin _
  | .awaitingArgs, .budgetExceeded _
  | .awaitingArgs, .budgetRefused _ =>
    .halt .text (.refused protocolFault)
  | .awaitingRepoPath mode .check, .repoPathResolved repo =>
    .emit (.awaitingDoctrine mode repo) (.runDoctrineCheck repo)
  | .awaitingRepoPath mode (.temper tm ms rb), .repoPathResolved repo =>
    .emit (.awaitingTemper mode repo) (.runTemperCheck tm ms rb repo)
  | .awaitingRepoPath mode _, .repoPathRefused r =>
    .halt mode (.refused r)
  | .awaitingRepoPath mode _, .argsReceived _
  | .awaitingRepoPath mode _, .doctrineClean _
  | .awaitingRepoPath mode _, .doctrineViolations _
  | .awaitingRepoPath mode _, .doctrineRefused _
  | .awaitingRepoPath mode _, .temperClean _
  | .awaitingRepoPath mode _, .temperFindings _ _
  | .awaitingRepoPath mode _, .temperRefused _
  | .awaitingRepoPath mode _, .budgetWithin _
  | .awaitingRepoPath mode _, .budgetExceeded _
  | .awaitingRepoPath mode _, .budgetRefused _ =>
    .halt mode (.refused protocolFault)
  | .awaitingDoctrine mode _, .doctrineClean report =>
    .halt mode (.checkClean report)
  | .awaitingDoctrine mode _, .doctrineViolations items =>
    .halt mode (.checkViolations items)
  | .awaitingDoctrine mode _, .doctrineRefused r =>
    .halt mode (.refused r)
  | .awaitingDoctrine mode _, .argsReceived _
  | .awaitingDoctrine mode _, .repoPathResolved _
  | .awaitingDoctrine mode _, .repoPathRefused _
  | .awaitingDoctrine mode _, .temperClean _
  | .awaitingDoctrine mode _, .temperFindings _ _
  | .awaitingDoctrine mode _, .temperRefused _
  | .awaitingDoctrine mode _, .budgetWithin _
  | .awaitingDoctrine mode _, .budgetExceeded _
  | .awaitingDoctrine mode _, .budgetRefused _ =>
    .halt mode (.refused protocolFault)
  | .awaitingTemper mode _, .temperClean summary =>
    .halt mode (.temperClean summary)
  | .awaitingTemper mode _, .temperFindings summary items =>
    .halt mode (.temperFindings summary items)
  | .awaitingTemper mode _, .temperRefused r =>
    .halt mode (.refused r)
  | .awaitingTemper mode _, .argsReceived _
  | .awaitingTemper mode _, .repoPathResolved _
  | .awaitingTemper mode _, .repoPathRefused _
  | .awaitingTemper mode _, .doctrineClean _
  | .awaitingTemper mode _, .doctrineViolations _
  | .awaitingTemper mode _, .doctrineRefused _
  | .awaitingTemper mode _, .budgetWithin _
  | .awaitingTemper mode _, .budgetExceeded _
  | .awaitingTemper mode _, .budgetRefused _ =>
    .halt mode (.refused protocolFault)
  | .awaitingBudget mode, .budgetWithin summary =>
    .halt mode (.budgetClean summary)
  | .awaitingBudget mode, .budgetExceeded violation =>
    .halt mode (.budgetExceeded violation)
  | .awaitingBudget mode, .budgetRefused r =>
    .halt mode (.refused r)
  | .awaitingBudget mode, .argsReceived _
  | .awaitingBudget mode, .repoPathResolved _
  | .awaitingBudget mode, .repoPathRefused _
  | .awaitingBudget mode, .doctrineClean _
  | .awaitingBudget mode, .doctrineViolations _
  | .awaitingBudget mode, .doctrineRefused _
  | .awaitingBudget mode, .temperClean _
  | .awaitingBudget mode, .temperFindings _ _
  | .awaitingBudget mode, .temperRefused _ =>
    .halt mode (.refused protocolFault)
  | .done mode out, .argsReceived _
  | .done mode out, .repoPathResolved _
  | .done mode out, .repoPathRefused _
  | .done mode out, .doctrineClean _
  | .done mode out, .doctrineViolations _
  | .done mode out, .doctrineRefused _
  | .done mode out, .temperClean _
  | .done mode out, .temperFindings _ _
  | .done mode out, .temperRefused _
  | .done mode out, .budgetWithin _
  | .done mode out, .budgetExceeded _
  | .done mode out, .budgetRefused _ =>
    .halt mode out

def runEvents (s : State) : List Event → State
  | []        => s
  | ev :: evs => runEvents (step s ev).nextState evs

@[simp] theorem runEvents_nil (s : State) : runEvents s [] = s := rfl

@[simp] theorem runEvents_cons (s : State) (ev : Event) (evs : List Event) :
    runEvents s (ev :: evs) = runEvents (step s ev).nextState evs := rfl

theorem startFrom_rank_lt (r : Except CliParseError CliInvocation) :
    (startFrom r).nextState.rank < State.awaitingArgs.rank := by
  match r with
  | .error _                   => simp [startFrom, StepResult.nextState, State.rank]
  | .ok ⟨_, .help⟩             => simp [startFrom, StepResult.nextState, State.rank]
  | .ok ⟨_, .check _ _ _⟩      => simp [startFrom, StepResult.nextState, State.rank]
  | .ok ⟨_, .temper _ _ _ _ _⟩ => simp [startFrom, StepResult.nextState, State.rank]
  | .ok ⟨_, .budget _ _ _⟩     => simp [startFrom, StepResult.nextState, State.rank]

/-- Strict termination (`INV-TEMP-02`): every transition out of a
    non-terminal state strictly decreases `rank`.
    Enforces: INV-TEMP-02 -/
theorem step_rank_lt (s : State) (ev : Event) (h : 0 < s.rank) :
    (step s ev).nextState.rank < s.rank := by
  cases s with
  | awaitingArgs =>
    cases ev <;>
      first
      | exact startFrom_rank_lt _
      | simp [step, State.rank, StepResult.nextState]
  | awaitingRepoPath mode action =>
    cases action <;> cases ev <;> simp [step, State.rank, StepResult.nextState]
  | awaitingDoctrine mode repo =>
    cases ev <;> simp [step, State.rank, StepResult.nextState]
  | awaitingTemper mode repo =>
    cases ev <;> simp [step, State.rank, StepResult.nextState]
  | awaitingBudget mode =>
    cases ev <;> simp [step, State.rank, StepResult.nextState]
  | done mode out =>
    simp [State.rank] at h

/-- An `emit` transition always strictly decreases `rank` (drives the shell loop's termination). -/
theorem step_emit_rank_lt {s : State} {ev : Event} {next : State} {eff : Effect}
    (h : step s ev = .emit next eff) : next.rank < s.rank := by
  cases s with
  | done mode out => cases ev <;> simp [step] at h
  | awaitingArgs =>
    simpa [h, StepResult.nextState] using step_rank_lt .awaitingArgs ev (by simp [State.rank])
  | awaitingRepoPath mode action =>
    simpa [h, StepResult.nextState] using
      step_rank_lt (.awaitingRepoPath mode action) ev (by simp [State.rank])
  | awaitingDoctrine mode repo =>
    simpa [h, StepResult.nextState] using
      step_rank_lt (.awaitingDoctrine mode repo) ev (by simp [State.rank])
  | awaitingTemper mode repo =>
    simpa [h, StepResult.nextState] using
      step_rank_lt (.awaitingTemper mode repo) ev (by simp [State.rank])
  | awaitingBudget mode =>
    simpa [h, StepResult.nextState] using
      step_rank_lt (.awaitingBudget mode) ev (by simp [State.rank])

/-- Once `done`, no event sequence changes the outcome, so admissibility is preserved (`INV-TEMP-01`). -/
theorem step_done_absorbing (mode : OutputMode) (out : TerminalOutcome) (evs : List Event) :
    runEvents (.done mode out) evs = .done mode out := by
  induction evs with
  | nil => rfl
  | cons ev evs ih =>
    cases ev <;> simpa [step, StepResult.nextState] using ih

/-- Controllability (`INV-TEMP-04`): a refusal event on an active state ends the run in
    `.refused`, whatever events follow.
    Enforces: INV-TEMP-04 -/
theorem step_refusal_terminates (mode : OutputMode) (r : Refusal) (evs : List Event) :
    (∀ action, runEvents (.awaitingRepoPath mode action) (.repoPathRefused r :: evs) =
      .done mode (.refused r)) ∧
    (∀ repo, runEvents (.awaitingDoctrine mode repo) (.doctrineRefused r :: evs) =
      .done mode (.refused r)) ∧
    (∀ repo, runEvents (.awaitingTemper mode repo) (.temperRefused r :: evs) =
      .done mode (.refused r)) ∧
    (runEvents (.awaitingBudget mode) (.budgetRefused r :: evs) =
      .done mode (.refused r)) :=
  ⟨fun action => by cases action <;> simpa [step, StepResult.nextState] using step_done_absorbing mode (.refused r) evs,
   fun _ => by simpa [step, StepResult.nextState] using step_done_absorbing mode (.refused r) evs,
   fun _ => by simpa [step, StepResult.nextState] using step_done_absorbing mode (.refused r) evs,
   by simpa [step, StepResult.nextState] using step_done_absorbing mode (.refused r) evs⟩

/-- Safety (`INV-TEMP-01`): reported violations end as `.checkViolations`, never `.checkClean`.
    Enforces: INV-TEMP-01 -/
theorem step_violations_never_clean (mode : OutputMode) (repo : TargetRepo)
    (items : NonEmpty ViolationKind) (evs : List Event) :
    runEvents (.awaitingDoctrine mode repo) (.doctrineViolations items :: evs) =
      .done mode (.checkViolations items) ∧
    ∀ report, runEvents (.awaitingDoctrine mode repo) (.doctrineViolations items :: evs) ≠
      .done mode (.checkClean report) := by
  have h : runEvents (.awaitingDoctrine mode repo) (.doctrineViolations items :: evs) =
      .done mode (.checkViolations items) := by
    simpa [step, StepResult.nextState] using step_done_absorbing mode (.checkViolations items) evs
  exact ⟨h, fun report => by simp [h]⟩

/-- Safety: reported `temper --check` findings end as `.temperFindings`, never `.temperClean`. -/
theorem step_temper_findings_never_clean (mode : OutputMode) (repo : TargetRepo)
    (summary : TemperSummary) (items : NonEmpty TemperFinding) (evs : List Event) :
    runEvents (.awaitingTemper mode repo) (.temperFindings summary items :: evs) =
      .done mode (.temperFindings summary items) ∧
    ∀ s2, runEvents (.awaitingTemper mode repo) (.temperFindings summary items :: evs) ≠
      .done mode (.temperClean s2) := by
  have h : runEvents (.awaitingTemper mode repo) (.temperFindings summary items :: evs) =
      .done mode (.temperFindings summary items) := by
    simpa [step, StepResult.nextState] using
      step_done_absorbing mode (.temperFindings summary items) evs
  exact ⟨h, fun s2 => by simp [h]⟩

/-- Safety: reported `budget` cap violations end as `.budgetExceeded`, never `.budgetClean`. -/
theorem step_budget_exceeded_never_clean (mode : OutputMode) (v : CstBudgetViolation)
    (evs : List Event) :
    runEvents (.awaitingBudget mode) (.budgetExceeded v :: evs) =
      .done mode (.budgetExceeded v) ∧
    ∀ s, runEvents (.awaitingBudget mode) (.budgetExceeded v :: evs) ≠
      .done mode (.budgetClean s) := by
  have h : runEvents (.awaitingBudget mode) (.budgetExceeded v :: evs) =
      .done mode (.budgetExceeded v) := by
    simpa [step, StepResult.nextState] using
      step_done_absorbing mode (.budgetExceeded v) evs
  exact ⟨h, fun s => by simp [h]⟩

private def sampleRepo : TargetRepo := { path := NonEmptyText.ofLiteral "/repo" }

private def sampleRefusal : Refusal :=
  ⟨NonEmptyText.ofLiteral "sample reason", NonEmptyText.ofLiteral "sample remedy"⟩

private def sampleReport : CleanReport :=
  ⟨.unnamed, FiniteCount.ofLiteral 1, FiniteCount.ofLiteral 1⟩

private def sampleViolations : NonEmpty ViolationKind :=
  .singleton ⟨.sorryInDeclaration, NonEmptyText.ofLiteral "t", NonEmptyText.ofLiteral "d"⟩

private def sampleTemperSummary : TemperSummary :=
  { packageName             := .unnamed
    dedupeDefClones         := FiniteCount.zero
    dedupeTheoremClones     := FiniteCount.zero
    stitchAbstractions      := FiniteCount.zero
    cstCloneGroups          := FiniteCount.zero
    proofBloatHotspots      := FiniteCount.zero
    proofBloatHotspotsTotal := FiniteCount.zero
    contractionCandidates   := FiniteCount.zero
    protectedRoots          := FiniteCount.zero
    certVerdict             := .unchangedExact
    diagnostics             := [] }

private def sampleTemperFindings : NonEmpty TemperFinding :=
  .singleton ⟨.duplicateDef, NonEmptyText.ofLiteral "d", NonEmptyText.ofLiteral "dup"⟩

private def sampleBudgetWithin : CstBudgetWithin :=
  { totalAddedNodes := FiniteCount.zero
    cap             := defaultMaxAddedCstNodesCount
    files           := []
    withinCap       := by decide }

private def sampleBudgetViolation : CstBudgetViolation :=
  { totalAddedNodes := PosNat.ofLiteral 2301
    cap             := defaultMaxAddedCstNodesCount
    files           := .singleton ⟨NonEmptyText.ofLiteral "Big.lean", PosNat.ofLiteral 2301⟩
    exceededCap     := by decide }

private def argsOf (xs : List String) : Event := .argsReceived (xs.map CliArg.ofString)

/-- Liveness (`INV-TEMP-03`): every `State` constructor is reachable from `.awaitingArgs`.
    Enforces: INV-TEMP-03 -/
theorem all_states_reachable :
    (∃ evs, runEvents .awaitingArgs evs = .awaitingArgs) ∧
    (∃ mode action evs, runEvents .awaitingArgs evs = .awaitingRepoPath mode action) ∧
    (∃ mode repo evs, runEvents .awaitingArgs evs = .awaitingDoctrine mode repo) ∧
    (∃ mode repo evs, runEvents .awaitingArgs evs = .awaitingTemper mode repo) ∧
    (∃ mode evs, runEvents .awaitingArgs evs = .awaitingBudget mode) ∧
    (∃ mode out evs, runEvents .awaitingArgs evs = .done mode out) :=
  ⟨⟨[], rfl⟩,
   ⟨.text, .check, [argsOf ["check"]], rfl⟩,
   ⟨.text, sampleRepo, [argsOf ["check"], .repoPathResolved sampleRepo], rfl⟩,
   ⟨.text, sampleRepo, [argsOf ["temper", "--check"], .repoPathResolved sampleRepo], rfl⟩,
   ⟨.text, [argsOf ["budget", "--base-dir", "/base", "--target-dir", "/target"]], rfl⟩,
   ⟨.text, .help, [argsOf ["--help"]], rfl⟩⟩

/-- Event sequences of the computed transition tour. -/
def tourPaths : List (List Event) :=
  [ [argsOf ["--help"]]
  , [argsOf ["--bogus"]]
  , [argsOf ["check"], .repoPathRefused sampleRefusal]
  , [argsOf ["check"], .repoPathResolved sampleRepo, .doctrineClean sampleReport]
  , [argsOf ["--json", "check"], .repoPathResolved sampleRepo, .doctrineViolations sampleViolations]
  , [argsOf ["check"], .repoPathResolved sampleRepo, .doctrineRefused sampleRefusal]
  , [argsOf ["temper", "--check"], .repoPathResolved sampleRepo, .temperClean sampleTemperSummary]
  , [argsOf ["--json", "temper", "--check"], .repoPathResolved sampleRepo,
     .temperFindings sampleTemperSummary sampleTemperFindings]
  , [argsOf ["temper", "--check"], .repoPathResolved sampleRepo, .temperRefused sampleRefusal]
  , [argsOf ["budget", "--base-dir", "/base", "--target-dir", "/target"],
     .budgetWithin sampleBudgetWithin]
  , [argsOf ["--json", "budget", "--base-dir", "/base", "--target-dir", "/target"],
     .budgetExceeded sampleBudgetViolation]
  , [argsOf ["budget", "--base-dir", "/base", "--target-dir", "/target"],
     .budgetRefused sampleRefusal] ]

/-- Step results observed along an event sequence. -/
def trace : State → List Event → List StepResult
  | _, []        => []
  | s, ev :: evs => step s ev :: trace (step s ev).nextState evs

def tourEffectTags : List EffectTag :=
  tourPaths.flatMap fun p => (trace .awaitingArgs p).flatMap StepResult.effectTags

def tourOutcomeTags : List OutcomeTag :=
  tourPaths.flatMap fun p => (trace .awaitingArgs p).flatMap StepResult.outcomeTags

/-- Tour coverage (`docs/process.md` §7): every `EffectTag` is traversed. -/
theorem tour_covers_effect_tags (t : EffectTag) : t ∈ tourEffectTags := by
  cases t <;> decide

/-- Tour coverage (`docs/process.md` §7): every terminal outcome class is traversed. -/
theorem tour_covers_outcome_tags (t : OutcomeTag) : t ∈ tourOutcomeTags := by
  cases t <;> decide

/-- Deduplicated violation tag codes in first-occurrence order (JSON `violationTags`). -/
def dedupViolationTagCodes (items : NonEmpty ViolationKind) : List String :=
  (items.toList.map fun v => v.tag.code).eraseDups

@[simp] theorem mem_dedupViolationTagCodes (items : NonEmpty ViolationKind) (c : String) :
    c ∈ dedupViolationTagCodes items ↔ ∃ v ∈ items.toList, v.tag.code = c := by
  simp [dedupViolationTagCodes, List.mem_eraseDups]

private theorem eraseDupsBy_loop_nodup {α : Type} [BEq α] [LawfulBEq α] (as acc : List α)
    (h : acc.Nodup) : (List.eraseDupsBy.loop (· == ·) as acc).Nodup := by
  induction as generalizing acc with
  | nil => exact List.pairwise_reverse.mpr (List.Pairwise.imp (fun hne e => hne e.symm) h)
  | cons a as ih =>
    simp only [List.eraseDupsBy.loop]
    cases hf : acc.any (fun x => a == x) with
    | true => simpa [hf] using ih acc h
    | false =>
      dsimp only
      refine ih (a :: acc) ?_
      rw [List.nodup_cons]
      refine ⟨?_, h⟩
      intro hmem
      have := List.any_eq_false.mp hf a hmem
      simp at this

/-- Conservation (`INV-CONTRACT-03`): the JSON `violationTags` list never repeats a tag code.
    Enforces: INV-CONTRACT-03 -/
theorem dedupViolationTagCodes_nodup (items : NonEmpty ViolationKind) :
    (dedupViolationTagCodes items).Nodup := by
  unfold dedupViolationTagCodes List.eraseDups List.eraseDupsBy
  exact eraseDupsBy_loop_nodup _ [] List.nodup_nil

end AspergillusV2.Machine.Slice0
