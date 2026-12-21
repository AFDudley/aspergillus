import Lean
import AspergillusV2.Types.Values
import AspergillusV2.Types.Values.Count
import AspergillusV2.KernelEnv
import AspergillusV2.TypeDoctrine
import AspergillusV2.Dedupe
import AspergillusV2.SyntaxPatch
import AspergillusV2.ShellSupport
import AspergillusV2.Certificate
import AspergillusV2.Temper.Local

/-!
  Pure deterministic combinator hoisting planner (`AspergillusV2.Temper.Hoist`, `INV-TEMP-06`).

  Takes non-overlapping Channel A `MdlCluster` / `StitchAbstraction` candidates from
  `AspergillusV2.Dedupe` (`AntiUnify` / `Stitch`) and:
  - Places each hoisted helper in the lowest common ancestor module (or top of the single owning
    module for intra-file clusters).
  - Derives a deterministic identifier from the **longest shared identifier stem** across cluster
    members (falling back to skeleton head-symbol + shared stem when the prefix alone is too short),
    **refusing / skipping on name collision** rather than ever appending `_1`, `_2`, or gensym
    numbers.
  - Emits `private def <hoistedName> ...` together with a `@[simp] private theorem
    <hoistedName>_eq ... := rfl` unfolding lemma, and rewrites every clone body to delegate to
    `<hoistedName>`.
  - Gates acceptance strictly on simultaneous decrease of BOTH `DedupeIR` DAG nodes AND CST
    syntax nodes (`HoistStrictShrink`), which also implies `SyntaxPatch.ChangeSetMonotonicity`.

  Invariants:
  - Zero `IO`, zero `Lean.Json`, zero `partial`, zero `unsafe`, zero `sorry`, zero fuel,
    zero `!`/`getD`/`headD`/`getLastD`/`getDM`/`panic*`/`outOfBounds`, zero raw primitives in
    any `structure` or `inductive` field, standard axioms only.
-/

namespace AspergillusV2.Temper.Hoist

open Lean
open AspergillusV2.Types.Values
open AspergillusV2.KernelEnv
open AspergillusV2.TypeDoctrine
open AspergillusV2.Dedupe
open AspergillusV2.SyntaxPatch
open AspergillusV2.ShellSupport
open AspergillusV2.Certificate
open AspergillusV2.Temper.Local

/-! ### Section 1: Closed Domain Types (Zero Raw Primitives) -/

/-- Closed source wrapper accepting either Engine 2 (`MdlCluster`) or Engine 3 (`StitchAbstraction`)
    Channel A candidates. -/
inductive HoistSourceCluster where
  | antiUnify (cluster : MdlCluster)
  | stitch    (abstraction : StitchAbstraction)

namespace HoistSourceCluster

def memberNames : HoistSourceCluster → List String
  | .antiUnify c => c.instances.map (·.member.declName.raw)
  | .stitch a    => (a.sites.map (·.member.declName.raw)).eraseDups

def memberModules : HoistSourceCluster → List NonEmptyText
  | .antiUnify c => (c.instances.map (·.member.moduleName)).eraseDups
  | .stitch a    => (a.sites.map (·.member.moduleName)).eraseDups

def members : HoistSourceCluster → List CloneMember
  | .antiUnify c => c.instances.map (·.member)
  | .stitch a    => (a.sites.map (·.member)).eraseDups

def skeleton : HoistSourceCluster → LggSkeleton
  | .antiUnify c => c.skeleton
  | .stitch a    => a.skeleton

def netSavings : HoistSourceCluster → Nat
  | .antiUnify c => c.netSavings.val
  | .stitch a    => a.netSavings.val

def sharedNodes : HoistSourceCluster → Nat
  | .antiUnify c => c.sharedNodes.val
  | .stitch a    => a.sharedNodes.val

def firstMemberKey : HoistSourceCluster → String
  | c =>
    match c.memberNames with
    | h :: _ => h
    | []     => ""

end HoistSourceCluster

/-- Convert an Engine 3 `StitchAbstraction` into the unified `HoistSourceCluster` wrapper. -/
def stitchAbstractionToSourceCluster (abs : StitchAbstraction) : HoistSourceCluster :=
  .stitch abs

/-- Collect Channel A `parametric` `(CloneMember × DedupeIR)` items for `Stitch` from a target list. -/
def collectStitchItemsFromTargets (targets : List AntiUnifyTarget) :
    List (CloneMember × DedupeIR) :=
  targets.filterMap fun t =>
    match t.targetKind with
    | .compDef => some (t.member, t.ir)
    | _        => none

/-- Unified `HoistSourceCluster` list combining Engine 2 `MdlCluster`s and Engine 3 `StitchAbstraction`s. -/
def collectHoistSourceClusters (auClusters : List MdlCluster)
    (stitchAbs : List StitchAbstraction) : List HoistSourceCluster :=
  auClusters.map .antiUnify ++ stitchAbs.map stitchAbstractionToSourceCluster

/-- Closed deterministic identifier-resolution outcome for a hoisted helper.
    Collision refusal is a first-class variant; no numbered-suffix variant exists. -/
inductive HoistNamingOutcome where
  | named            (ident : NonEmptyText)
  | skippedCollision (candidate : NonEmptyText)
  | skippedNoStem
  deriving Repr, BEq, DecidableEq

/-- Simultaneous strict DAG + CST node metrics gating hoist acceptance. -/
structure HoistNodeMetrics where
  dagNodes : FiniteCount
  cstNodes : FiniteCount
  deriving Repr, BEq, DecidableEq

/-- Strict simultaneous reduction in BOTH `DedupeIR` DAG nodes AND CST syntax nodes. -/
def HoistStrictShrink (before after : HoistNodeMetrics) : Prop :=
  after.dagNodes.val < before.dagNodes.val ∧ after.cstNodes.val < before.cstNodes.val

instance decHoistStrictShrink (before after : HoistNodeMetrics) :
    Decidable (HoistStrictShrink before after) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- One clone-member body rewrite delegating to the hoisted helper. -/
structure HoistMemberEdit where
  member      : CloneMember
  modulePath  : NonEmptyText
  anchor      : SubtreeAnchor
  replacement : SourceBytes
  deriving Repr, DecidableEq

/-- Proof-carrying kernel constant name verified to resolve to `info` in `env`.
    Eliminates stringly-typed `Name.mkSimple` lookup misses on namespaced declarations by
    construction. -/
structure ResolvedConstName (env : Environment) where
  private mk ::
  name  : Name
  info  : ConstantInfo
  found : env.find? name = some info

/-- Resolve a user-facing or qualified declaration name against `env` (checking parsed
    `String.toName`, optional `nsPrefix ++ rawName.toName`, optional `localNames` for newly
    elaborated private/public constants, and optional `modName?` `.olean` entries). -/
def resolveConstName? (env : Environment) (rawName : String)
    (nsPrefix : Name := .anonymous)
    (localNames : List Name := [])
    (modName? : Option String := none) : Option (ResolvedConstName env) :=
  let parsed := rawName.toName
  let qualified := if nsPrefix.isAnonymous then parsed else nsPrefix ++ parsed
  let tryName (nm : Name) : Option (ResolvedConstName env) :=
    if nm.isAnonymous then none
    else
      match h : env.find? nm with
      | some ci => some ⟨nm, ci, h⟩
      | none    => none
  let fromDirect := tryName parsed <|> tryName qualified
  match fromDirect with
  | some r => some r
  | none =>
    let fromLocal :=
      localNames.findSome? (fun k =>
        if (userName k).toString == rawName || k.toString == rawName ||
            (!nsPrefix.isAnonymous && userName k == qualified) then
          tryName k
        else none) <|>
      localNames.findSome? (fun k =>
        if lastNameComponent (userName k) == rawName && !rawName.isEmpty then
          tryName k
        else none)
    match fromLocal with
    | some r => some r
    | none =>
      match modName? with
      | none => none
      | some mn =>
        match env.header.moduleNames.findIdx? (fun m => m.toString == mn) with
        | none => none
        | some idx =>
          if hIdx : idx < env.header.moduleData.size then
            let md := env.header.moduleData[idx]
            (md.constNames.zip md.constants).findSome? fun (k, _) =>
              if (userName k).toString == rawName || k.toString == rawName then
                tryName k
              else none
          else none

/-- Resolve a user-facing or qualified computational `def` constant against `env`. -/
def resolveDefConstName? (env : Environment) (rawName : String)
    (nsPrefix : Name := .anonymous)
    (localNames : List Name := [])
    (modName? : Option String := none) : Option (ResolvedConstName env) :=
  match resolveConstName? env rawName nsPrefix localNames modName? with
  | some r =>
    match r.info with
    | .defnInfo _ => some r
    | _           => none
  | none => none

/-- Compute total `DedupeIR` DAG nodes across `names` resolved strictly via proof-carrying
    `ResolvedConstName` against `env` (zero `Name.mkSimple` lookups). -/
def sumResolvedDefDagNodes (env : Environment) (names : List String)
    (nsPrefix : Name) (localNames : List Name) (modName : String) :
    Nat × List String :=
  names.foldl (init := (0, [])) fun (acc, missing) rawNm =>
    match resolveDefConstName? env rawNm nsPrefix localNames (some modName) with
    | some r =>
      match r.info with
      | .defnInfo dv =>
        (acc + (irRootDagNodes (lowerCompDefParametric env [] r.name dv)).val, missing)
      | _ => (acc, rawNm :: missing)
    | none => (acc, rawNm :: missing)

/-- Optional companion `@[simp]` unfolding lemma emitted alongside a hoisted helper.
    When equation-compiler splitting or recursion prevents definitional unfolding,
    `omitted` lets the verified hoisted helper land cleanly without aborting the hoist. -/
inductive HoistSimpLemma where
  | emitted (source : SourceBytes)
  | omitted
  deriving Repr, DecidableEq

/-- Closed diagnostic tag for a skipped or failed hoist step (never silently swallowed). -/
structure HoistDiagnostic where
  stage  : NonEmptyText
  detail : NonEmptyText
  deriving Repr, BEq, DecidableEq

namespace HoistDiagnostic

def mkText (stage detail : String) : HoistDiagnostic :=
  { stage  := NonEmptyText.ofOr "hoist" stage
    detail := NonEmptyText.ofOr "unspecified error" detail }

def toNonEmptyText (d : HoistDiagnostic) : NonEmptyText :=
  NonEmptyText.ofOr "hoist error" s!"[{d.stage.raw}] {d.detail.raw}"

end HoistDiagnostic

/-- Proof-carrying candidate hoist plan accepted for application:
    - `strictShrink` proves BOTH `DedupeIR` DAG nodes and CST nodes strictly decreased.
    - `memberCountGeTwo` proves at least two clone members are rewritten.
    - `hoistedName` carries zero `_1`/`_2` numeric collision suffix (`resolveHoistName`). -/
structure HoistCandidatePlan where
  hoistedName      : NonEmptyText
  placementModule  : NonEmptyText
  helperDefSource  : SourceBytes
  simpLemma        : HoistSimpLemma
  helperAnchor     : SubtreeAnchor
  memberEdits      : List HoistMemberEdit
  before           : HoistNodeMetrics
  after            : HoistNodeMetrics
  strictShrink     : HoistStrictShrink before after
  memberCountGeTwo : 2 ≤ memberEdits.length

/-- Unvalidated input bundle describing a concrete hoisted helper & its clone rewrites. -/
structure HoistClusterInput where
  clusterId       : FiniteCount
  members         : List CloneMember
  skeleton        : LggSkeleton
  availableMods   : List NonEmptyText
  helperDefSource : SourceBytes
  simpLemma       : HoistSimpLemma
  helperAnchor    : SubtreeAnchor
  memberEdits     : List HoistMemberEdit
  before          : HoistNodeMetrics
  after           : HoistNodeMetrics

/-- Summary output of batch hoist planning with explicit collision / overlap / monotonicity /
    error diagnostics (zero silent swallows). -/
structure HoistSelectionReport where
  accepted            : List HoistCandidatePlan
  skippedCollisions   : List NonEmptyText
  skippedNoStem       : FiniteCount
  skippedNonShrinking : FiniteCount
  skippedOverlap      : FiniteCount
  skippedErrors       : List NonEmptyText := []

/-- Pure CST anti-unification hole extracted while comparing member bodies in lockstep. -/
structure CstHole where
  paramName : NonEmptyText
  argTexts  : List NonEmptyText
  deriving Repr, BEq, DecidableEq

/-- Result of pure CST anti-unification across two or more clone member bodies. -/
structure CstAntiUnifyResult where
  templateText : NonEmptyText
  holes        : List CstHole
  deriving Repr, BEq, DecidableEq

/-! ### Section 2: Longest Shared Stem Naming (Zero `_1`/`_2` Collision Suffixes) -/

/-- True iff `s` ends with `_<digits>` (one or more ASCII digits immediately after `_`). -/
def hasTrailingNumericSuffix (s : String) : Bool :=
  let rev := s.toList.reverse
  let rec skipDigits : List Char → Bool × List Char
    | c :: rest =>
      if c.isDigit then
        let (_, tail) := skipDigits rest
        (true, tail)
      else (false, c :: rest)
    | [] => (false, [])
  match skipDigits rev with
  | (true, '_' :: _) => true
  | _                => false

/-- Strip trailing ASCII digits and trailing underscores from a reversed character list. -/
private def stripRevTrailingNumUnderscore : List Char → List Char
  | c :: rest =>
    if c.isDigit || c == '_' then stripRevTrailingNumUnderscore rest
    else c :: rest
  | [] => []

/-- Kernel proof: stripping trailing digits and underscores never leaves a trailing `_<digits>`. -/
private theorem stripRev_no_trailing_num (cs : List Char) :
    hasTrailingNumericSuffix (String.ofList (stripRevTrailingNumUnderscore cs).reverse) = false := by
  induction cs with
  | nil =>
    simp [stripRevTrailingNumUnderscore, hasTrailingNumericSuffix, hasTrailingNumericSuffix.skipDigits]
  | cons c rest ih =>
    unfold stripRevTrailingNumUnderscore
    by_cases h : c.isDigit = true ∨ (c == '_') = true
    · have hCond : (c.isDigit || c == '_') = true := Bool.or_eq_true _ _ |>.mpr h
      simp only [hCond, ↓reduceIte]
      exact ih
    · have hCond : (c.isDigit || c == '_') = false := by
        cases hd : c.isDigit <;> cases hu : c == '_' <;> simp_all
      simp only [hCond, Bool.false_eq_true, ↓reduceIte]
      have hNotDigit : c.isDigit = false := by
        cases hd : c.isDigit <;> simp_all
      unfold hasTrailingNumericSuffix
      rw [String.toList_ofList, List.reverse_reverse]
      unfold hasTrailingNumericSuffix.skipDigits
      simp [hNotDigit]

/-- Trim trailing digits and underscores from `s` (e.g. `walkReach_1` → `walkReach`,
    `evalSpine_` → `evalSpine`). -/
def trimTrailingNumSuffix (s : String) : String :=
  String.ofList (stripRevTrailingNumUnderscore s.toList.reverse).reverse

/-- Kernel proof: `trimTrailingNumSuffix s` never ends with `_<digits>`. -/
@[simp] theorem trimTrailingNumSuffix_no_numeric_suffix (s : String) :
    hasTrailingNumericSuffix (trimTrailingNumSuffix s) = false :=
  stripRev_no_trailing_num s.toList.reverse

/-- Longest common character prefix of two strings (structural recursion). -/
def longestCommonPrefix (a b : String) : String :=
  let rec go : List Char → List Char → List Char
    | x :: xs, y :: ys => if x == y then x :: go xs ys else []
    | _,       _       => []
  String.ofList (go a.toList b.toList)

/-- Leaf identifier component after the last `.` (e.g. `Foo.Bar.evalSpineA` → `evalSpineA`). -/
def leafIdentOfString (s : String) : String :=
  let parts := s.splitOn "."
  match parts.reverse with
  | h :: _ => h
  | []     => s

/-- Compute the longest shared identifier stem across a list of member declaration names,
    trimming trailing digits and underscores so no `_1`/`_2` suffix is ever produced. -/
def longestSharedStem (names : List String) : Option String :=
  let leaves := names.map leafIdentOfString |>.filter (!·.isEmpty)
  match leaves with
  | [] => none
  | first :: rest =>
    let rawPrefix := rest.foldl longestCommonPrefix first
    let cleaned := trimTrailingNumSuffix rawPrefix
    if cleaned.isEmpty then none else some cleaned

/-- Extract the first non-trivial `constRef` leaf name from an `LggSkeleton` as a secondary stem
    prefix when member names share no stem of length ≥ 2. -/
private def skeletonHeadConstStem? (skel : LggSkeleton) : Option String :=
  let found := skel.nodes.findSome? fun n =>
    match n.kind with
    | .ir (.constRef nm) =>
      let leaf := lastNameComponent nm
      if leaf.length ≥ 2 && leaf != "Eq" && leaf != "Nat" && leaf != "Bool" &&
          leaf != "List" && leaf != "Option" then
        let cleaned := trimTrailingNumSuffix leaf
        if cleaned.isEmpty then none else some cleaned
      else none
    | _ => none
  found

/-- Lowercase the first ASCII letter so a derived helper name follows Lean `def` naming style. -/
private def lowerFirstChar (s : String) : String :=
  match s.toList with
  | c :: rest => String.ofList (c.toLower :: rest)
  | []        => ""

/-- Uppercase the first ASCII letter for composing `<head><stem>`. -/
private def upperFirstChar (s : String) : String :=
  match s.toList with
  | c :: rest => String.ofList (c.toUpper :: rest)
  | []        => ""

/-- Exact leaf collision test against `existingNames`. -/
def collidesWithExisting (existingNames : List String) (candidate : String) : Bool :=
  existingNames.any fun ex =>
    ex == candidate || leafIdentOfString ex == candidate

/-- Deterministically derive a hoisted helper identifier from member names + skeleton, refusing
    on collision instead of ever appending `_1`, `_2`, or gensym numbers. -/
def resolveHoistName (memberNames : List String) (skeleton : LggSkeleton)
    (existingNames : List String) : HoistNamingOutcome :=
  let stemOpt :=
    match longestSharedStem memberNames with
    | some s =>
      if s.length ≥ 3 then some s
      else
        match skeletonHeadConstStem? skeleton with
        | some head => some (lowerFirstChar head ++ upperFirstChar s)
        | none      => if s.length ≥ 2 then some s else none
    | none =>
      match skeletonHeadConstStem? skeleton with
      | some head => some (lowerFirstChar head)
      | none      => none
  match stemOpt with
  | none => .skippedNoStem
  | some rawStem =>
    let cleanStem := trimTrailingNumSuffix rawStem
    match NonEmptyText.parse cleanStem with
    | .error _ => .skippedNoStem
    | .ok cand =>
      if collidesWithExisting existingNames cand.raw then
        .skippedCollision cand
      else
        .named cand

/-! ### Section 3: Lowest Common Ancestor (LCA) Module Placement -/

private def commonModPrefix : List String → List String → List String
  | x :: xs, y :: ys => if x == y then x :: commonModPrefix xs ys else []
  | _,       _       => []

/-- Compute the lowest common ancestor module for `modNames`:
    - Single owning module `[m]` → `some m`.
    - Multiple modules sharing a prefix present in `availableMods` → deepest shared ancestor in
      `availableMods`.
    - Fallback when the prefix itself is not a module file → first sorted owning module. -/
def lowestCommonAncestorModule (modNames : List NonEmptyText)
    (availableMods : List NonEmptyText) : Option NonEmptyText :=
  let uniq := modNames.eraseDups
  match uniq with
  | []  => none
  | [m] => some m
  | first :: rest =>
    let firstParts := first.raw.splitOn "."
    let sharedParts := rest.foldl (fun acc m => commonModPrefix acc (m.raw.splitOn ".")) firstParts
    let rec pickDeepest (parts : List String) : Option NonEmptyText :=
      match parts with
      | [] => none
      | _hd :: _tl =>
        let cur := _hd :: _tl
        let cand := String.intercalate "." cur
        if availableMods.any (fun a => a.raw == cand) then
          match NonEmptyText.parse cand with
          | .ok ne   => some ne
          | .error _ => pickDeepest cur.dropLast
        else
          pickDeepest cur.dropLast
    termination_by parts.length
    decreasing_by
      all_goals
        simp [List.length_dropLast]
    match pickDeepest sharedParts with
    | some lca => some lca
    | none =>
      let sorted := uniq.mergeSort (fun a b => a.raw ≤ b.raw)
      sorted.head?

@[simp] theorem lowestCommonAncestor_single_module (m : NonEmptyText)
    (availableMods : List NonEmptyText) :
    lowestCommonAncestorModule [m] availableMods = some m := by
  unfold lowestCommonAncestorModule
  have h : [m].eraseDups = [m] := rfl
  rw [h]

/-! ### Section 3b: Import-DAG-Verified Cross-Module Hoist Placement (Zero Import Cycles) -/

/-- One-step import edge in `importDag` restricted to local module keys. -/
def DirectImport (importDag : Std.HashMap String (List String)) (src dst : String) : Prop :=
  ∃ deps, importDag[src]? = some deps ∧ dst ∈ deps ∧ dst ∈ importDag

/-- Non-empty transitive import reachability: `src` strictly transitively imports `dst`. -/
inductive StrictTransImport (importDag : Std.HashMap String (List String)) :
    String → String → Prop where
  | single {a b : String} (h : DirectImport importDag a b) : StrictTransImport importDag a b
  | trans {a b c : String} (h1 : StrictTransImport importDag a b)
      (h2 : DirectImport importDag b c) : StrictTransImport importDag a c

private theorem mem_importDag_keys (importDag : Std.HashMap String (List String)) (k : String) :
    k ∈ (importDag.toList.map (·.1)).eraseDups ↔ k ∈ importDag := by
  rw [List.mem_eraseDups, List.mem_map]
  constructor
  · rintro ⟨⟨a, b⟩, hMem, rfl⟩
    have hg := Std.HashMap.mem_toList_iff_getElem?_eq_some.mp hMem
    exact (Std.HashMap.getElem?_eq_some_iff.mp hg).1
  · intro hIn
    cases hg : importDag[k]? with
    | none =>
      have := Std.HashMap.mem_iff_isSome_getElem?.mp hIn
      simp [hg] at this
    | some v =>
      exact ⟨(k, v), Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr hg, rfl⟩

/-- Well-founded DFS collecting all local modules strictly transitively imported from `root`.
    Terminates lexicographically on `(keys.length - visited.length, stack.length)` (zero fuel). -/
private def transImportsDfs
    (importDag : Std.HashMap String (List String))
    (keys : List String)
    (visited : List String)
    (hnd : visited.Nodup)
    (hsub : ∀ x ∈ visited, x ∈ keys)
    (stack : List String) : List String :=
  match stack with
  | [] => visited
  | cur :: rest =>
    if hmem : cur ∈ keys then
      if hvis : cur ∈ visited then
        transImportsDfs importDag keys visited hnd hsub rest
      else
        have hnd' : (cur :: visited).Nodup := List.nodup_cons.mpr ⟨hvis, hnd⟩
        have hsub' : ∀ x ∈ cur :: visited, x ∈ keys := fun x hx =>
          match List.mem_cons.mp hx with
          | .inl rfl => hmem
          | .inr htl => hsub x htl
        let deps := match importDag[cur]? with | some ds => ds | none => []
        transImportsDfs importDag keys (cur :: visited) hnd' hsub' (deps ++ rest)
    else
      transImportsDfs importDag keys visited hnd hsub rest
termination_by (keys.length - visited.length, stack.length)
decreasing_by
  all_goals simp_wf
  · exact Prod.Lex.right _ (by omega)
  · have hlt : visited.length < keys.length := by
      have hle := nodup_subset_length_le (cur :: visited) keys hnd' hsub'
      simp only [List.length_cons] at hle
      omega
    exact Prod.Lex.left _ _ (by omega)
  · exact Prod.Lex.right _ (by omega)

private theorem transImportsDfs_sound
    (importDag : Std.HashMap String (List String))
    (root : String)
    (keys : List String)
    (hKeys : ∀ k, k ∈ keys ↔ k ∈ importDag)
    (visited : List String)
    (hnd : visited.Nodup)
    (hsub : ∀ x ∈ visited, x ∈ keys)
    (stack : List String)
    (hVis : ∀ v ∈ visited, StrictTransImport importDag root v)
    (hStk : ∀ s ∈ stack, s ∈ keys → StrictTransImport importDag root s) :
    ∀ x ∈ transImportsDfs importDag keys visited hnd hsub stack,
      StrictTransImport importDag root x := by
  unfold transImportsDfs
  match hStkEq : stack with
  | [] => exact hVis
  | cur :: rest =>
    subst hStkEq
    dsimp only
    by_cases hmem : cur ∈ keys
    · simp only [hmem, ↓reduceDIte]
      by_cases hvis : cur ∈ visited
      · simp only [hvis, ↓reduceDIte]
        exact transImportsDfs_sound importDag root keys hKeys visited hnd hsub rest hVis
          (fun s hs hsk => hStk s (List.mem_cons_of_mem cur hs) hsk)
      · simp only [hvis, ↓reduceDIte]
        have hCurTrans : StrictTransImport importDag root cur :=
          hStk cur (List.mem_cons_self ..) hmem
        apply transImportsDfs_sound importDag root keys hKeys (cur :: visited)
          (List.nodup_cons.mpr ⟨hvis, hnd⟩)
          (fun x hx => match List.mem_cons.mp hx with | .inl rfl => hmem | .inr htl => hsub x htl)
          ((match importDag[cur]? with | some ds => ds | none => []) ++ rest)
        · intro v hv
          rcases List.mem_cons.mp hv with rfl | htl
          · exact hCurTrans
          · exact hVis v htl
        · intro s hs hsk
          cases List.mem_append.mp hs with
          | inl hd =>
            cases hg : importDag[cur]? with
            | none => simp [hg] at hd
            | some ds =>
              simp only [hg] at hd
              exact StrictTransImport.trans hCurTrans ⟨ds, hg, hd, (hKeys s).mp hsk⟩
          | inr hr =>
            exact hStk s (List.mem_cons_of_mem cur hr) hsk
    · simp only [hmem, ↓reduceDIte]
      exact transImportsDfs_sound importDag root keys hKeys visited hnd hsub rest hVis
        (fun s hs hsk => hStk s (List.mem_cons_of_mem cur hs) hsk)
termination_by (keys.length - visited.length, stack.length)
decreasing_by
  all_goals simp_wf
  · exact Prod.Lex.right _ (by omega)
  · have hnd' : (cur :: visited).Nodup := List.nodup_cons.mpr ⟨hvis, hnd⟩
    have hsub' : ∀ x ∈ cur :: visited, x ∈ keys := fun x hx =>
      match List.mem_cons.mp hx with | .inl rfl => hmem | .inr htl => hsub x htl
    have hle := nodup_subset_length_le (cur :: visited) keys hnd' hsub'
    simp only [List.length_cons] at hle
    exact Prod.Lex.left _ _ (by omega)
  · exact Prod.Lex.right _ (by omega)

/-- Compute all local modules strictly transitively imported by `start` in `importDag`. -/
def transitiveImports (importDag : Std.HashMap String (List String)) (start : String) :
    List String :=
  let keys := (importDag.toList.map (·.1)).eraseDups
  let deps := match importDag[start]? with | some ds => ds | none => []
  (transImportsDfs importDag keys [] List.nodup_nil (by intro _ h; cases h) deps).eraseDups

/-- Kernel soundness: every module returned by `transitiveImports importDag start` is strictly
    transitively imported by `start` in `importDag`. -/
theorem mem_transitiveImports_strict
    (importDag : Std.HashMap String (List String)) (start target : String)
    (h : target ∈ transitiveImports importDag start) :
    StrictTransImport importDag start target := by
  unfold transitiveImports at h
  rw [List.mem_eraseDups] at h
  exact transImportsDfs_sound importDag start
    (importDag.toList.map (·.1)).eraseDups
    (mem_importDag_keys importDag)
    [] List.nodup_nil (by intro _ hm; cases hm)
    (match importDag[start]? with | some ds => ds | none => [])
    (by intro _ hm; cases hm)
    (fun s hs hsk => by
      cases hg : importDag[start]? with
      | none => simp [hg] at hs
      | some ds =>
        simp only [hg] at hs
        exact StrictTransImport.single ⟨ds, hg, hs, (mem_importDag_keys importDag s).mp hsk⟩)
    target h

/-- Resolve a cycle-free cross-module hoist host module from `importDag`:
    - Case 1 (direct upstream): if one member module `M_up` is strictly transitively imported by
      ALL other member modules, return `some M_up`.
    - Case 2 (shared imported local ancestor): otherwise, if there is a non-empty intersection of
      local modules strictly transitively imported by ALL member modules, pick the deepest /
      most-specific deterministic common ancestor (breaking ties via `lowestCommonAncestorModule`
      and lexicographic order).
    - Case 3 (no common imported local module): return `none` (fail closed cleanly). -/
def resolveCrossModuleHoistTarget (memberMods : List NonEmptyText)
    (importDag : Std.HashMap String (List String)) : Option NonEmptyText :=
  let uniq := memberMods.eraseDups
  match uniq with
  | []  => none
  | [m] => some m
  | first :: rest =>
    let allUniq := first :: rest
    let keys := (importDag.toList.map (·.1)).eraseDups
    -- Precompute transitive imports for each member module once.
    let transMap : List (String × List String) :=
      allUniq.map fun m => (m.raw, transitiveImports importDag m.raw)
    let importsTarget (src dst : String) : Bool :=
      match transMap.find? (fun p => p.1 == src) with
      | some (_, ts) => ts.contains dst
      | none         => false
    -- Case 1: direct upstream member module already imported by every other member module.
    let directUp := allUniq.filter fun cand =>
      importDag.contains cand.raw &&
      allUniq.all (fun other => other == cand || importsTarget other.raw cand.raw)
    match directUp.mergeSort (fun a b => a.raw ≤ b.raw) with
    | up :: _ => some up
    | [] =>
      -- Case 2: shared imported local ancestor strictly imported by every member module.
      let common := keys.filter fun cand =>
        allUniq.all (fun m => importsTarget m.raw cand)
      match common with
      | [] => none
      | _ :: _ =>
        let lcaHint := (lowestCommonAncestorModule allUniq (keys.filterMap fun k =>
          match NonEmptyText.parse k with | .ok ne => some ne | .error _ => none)).map (·.raw)
        let depthOf (k : String) : Nat := (transitiveImports importDag k).length
        let rankLe (a b : String) : Bool :=
          let da := depthOf a
          let db := depthOf b
          if da > db then true
          else if da < db then false
          else
            let aHint := lcaHint == some a
            let bHint := lcaHint == some b
            if aHint && !bHint then true
            else if !aHint && bHint then false
            else a ≤ b
        match common.mergeSort rankLe with
        | [] => none
        | best :: _ =>
          match NonEmptyText.parse best with
          | .ok ne   => some ne
          | .error _ => none

private theorem mem_transMap_imports_strict
    (importDag : Std.HashMap String (List String))
    (allUniq : List NonEmptyText) (src dst : String)
    (hFind : (let transMap := allUniq.map fun m => (m.raw, transitiveImports importDag m.raw)
      match transMap.find? (fun p => p.1 == src) with
      | some (_, ts) => ts.contains dst
      | none         => false) = true) :
    StrictTransImport importDag src dst := by
  dsimp only at hFind
  cases hf : (allUniq.map fun m => (m.raw, transitiveImports importDag m.raw)).find?
      (fun p => p.1 == src) with
  | none => simp [hf] at hFind
  | some p =>
    simp only [hf] at hFind
    have hPred := List.find?_some hf
    simp only [beq_iff_eq] at hPred
    have hMem := List.mem_of_find?_eq_some hf
    rcases List.mem_map.mp hMem with ⟨m, _, hEq⟩
    have hmRaw : m.raw = src := by rw [← hPred, ← hEq]
    have hpSnd : p.2 = transitiveImports importDag src := by rw [← hEq, hmRaw]
    rw [hpSnd] at hFind
    exact mem_transitiveImports_strict importDag src dst (List.contains_iff_mem.mp hFind)

private theorem lawfulBEq_nonEmpty : LawfulBEq NonEmptyText where
  rfl := fun {a} => by
    change (a.raw == a.raw) = true
    exact beq_self_eq_true a.raw
  eq_of_beq := fun {a b} h => by
    have hr : a.raw = b.raw := beq_iff_eq.mp (show (a.raw == b.raw) = true from h)
    cases a; cases b
    dsimp only at hr
    subst hr
    rfl

private theorem mem_eraseDups_nonEmpty (xs : List NonEmptyText) (x : NonEmptyText) :
    x ∈ xs.eraseDups ↔ x ∈ xs := by
  haveI : LawfulBEq NonEmptyText := lawfulBEq_nonEmpty
  exact List.mem_eraseDups

/-- Kernel theorem: `resolveCrossModuleHoistTarget` is cycle-free by construction — every chosen
    host module `target` is already strictly transitively imported by every non-target member
    module in `memberMods` (zero new import edges are ever introduced).
    Enforces: INV-TEMP-06 -/
theorem resolveCrossModuleHoistTarget_cycle_free
    (memberMods : List NonEmptyText)
    (importDag : Std.HashMap String (List String))
    (target : NonEmptyText)
    (h : resolveCrossModuleHoistTarget memberMods importDag = some target) :
    ∀ m ∈ memberMods, m ≠ target → StrictTransImport importDag m.raw target.raw := by
  unfold resolveCrossModuleHoistTarget at h
  dsimp only at h
  cases hUniq : memberMods.eraseDups with
  | nil => simp [hUniq] at h
  | cons first rest =>
    cases rest with
    | nil =>
      simp only [hUniq, Option.some.injEq] at h
      subst h
      intro m hm hNe
      have hmIn : m ∈ memberMods.eraseDups := (mem_eraseDups_nonEmpty memberMods m).mpr hm
      rw [hUniq] at hmIn
      exact absurd (List.mem_singleton.mp hmIn) hNe
    | cons second tail =>
      simp only [hUniq] at h
      let allUniq := first :: second :: tail
      let keys := (importDag.toList.map (·.1)).eraseDups
      let transMap := allUniq.map fun m => (m.raw, transitiveImports importDag m.raw)
      let importsTarget : String → String → Bool := fun src dst =>
        match transMap.find? (fun p => p.1 == src) with
        | some (_, ts) => ts.contains dst
        | none         => false
      let directUp := allUniq.filter fun cand =>
        importDag.contains cand.raw &&
        allUniq.all (fun other => other == cand || importsTarget other.raw cand.raw)
      change (match directUp.mergeSort (fun a b => decide (a.raw ≤ b.raw)) with
        | up :: _ => some up
        | [] => _) = some target at h
      cases hDir : directUp.mergeSort (fun a b => decide (a.raw ≤ b.raw)) with
      | cons up _ =>
        rw [hDir] at h
        injection h with hEq
        subst hEq
        have hMemSorted : up ∈ directUp.mergeSort (fun a b => decide (a.raw ≤ b.raw)) := by
          rw [hDir]; exact List.mem_cons_self ..
        have hMemDir : up ∈ directUp :=
          (List.mem_mergeSort (le := fun a b => decide (a.raw ≤ b.raw))).mp hMemSorted
        have hCond := (List.mem_filter.mp hMemDir).2
        have hAll := (Bool.and_eq_true _ _ |>.mp hCond).2
        intro m hm hNe
        have hmUniq : m ∈ allUniq := by
          have hm' := (mem_eraseDups_nonEmpty memberMods m).mpr hm
          simpa [allUniq, hUniq] using hm'
        have hEntry := List.all_eq_true.mp hAll m hmUniq
        haveI : LawfulBEq NonEmptyText := lawfulBEq_nonEmpty
        have hNeBool : (m == up) = false := beq_false_of_ne hNe
        simp only [hNeBool, Bool.false_or] at hEntry
        exact mem_transMap_imports_strict importDag allUniq m.raw up.raw hEntry
      | nil =>
        rw [hDir] at h
        dsimp only at h
        let common := keys.filter fun cand =>
          allUniq.all (fun m => importsTarget m.raw cand)
        change (match common with | [] => none | _ :: _ => _) = some target at h
        cases hCom : common with
        | nil => rw [hCom] at h; cases h
        | cons _ _ =>
          rw [hCom] at h
          dsimp only at h
          split at h
          · cases h
          · rename_i best _ hSort
            cases hParse : NonEmptyText.parse best with
            | error _ => simp [hParse] at h
            | ok ne =>
              simp only [hParse, Option.some.injEq] at h
              subst h
              have hBestRaw : best = ne.raw := by
                unfold NonEmptyText.parse at hParse
                split at hParse
                · simp only [Except.ok.injEq] at hParse; exact congrArg NonEmptyText.raw hParse
                · cases hParse
              have hMemCom : best ∈ common := by
                have hPerm := List.mergeSort_perm common
                exact (hPerm _).subset (by rw [hSort]; exact List.mem_cons_self ..)
              have hAll := (List.mem_filter.mp hMemCom).2
              intro m hm _
              have hmUniq : m ∈ allUniq := by
                have hm' := (mem_eraseDups_nonEmpty memberMods m).mpr hm
                simpa [allUniq, hUniq] using hm'
              have hEntry := List.all_eq_true.mp hAll m hmUniq
              rw [hBestRaw] at hEntry
              exact mem_transMap_imports_strict importDag allUniq m.raw ne.raw hEntry

/-! ### Section 4: Non-Overlapping Cluster Selection -/

private def clusterRankOrder (a b : HoistSourceCluster) : Bool :=
  match compare b.netSavings a.netSavings with
  | .lt => true
  | .gt => false
  | .eq =>
    match compare b.sharedNodes a.sharedNodes with
    | .lt => true
    | .gt => false
    | .eq =>
      match compare b.memberNames.length a.memberNames.length with
      | .lt => true
      | .gt => false
      | .eq => a.firstMemberKey ≤ b.firstMemberKey

/-- Pure membership disjointness between two name lists. -/
def listsDisjoint (a b : List String) : Prop :=
  ∀ x, x ∈ a → x ∉ b

instance decListsDisjoint (a b : List String) : Decidable (listsDisjoint a b) :=
  inferInstanceAs (Decidable (∀ x ∈ a, x ∉ b))

/-- Pure helper checking whether a cluster's members are disjoint from all previously claimed names. -/
private def disjointFromClaimed (claimed : List String) (names : List String) : Bool :=
  names.all fun n => !claimed.contains n

private theorem disjointFromClaimed_spec (claimed names : List String)
    (h : disjointFromClaimed claimed names = true) :
    listsDisjoint names claimed := by
  intro x hx hIn
  have hall := List.all_eq_true.mp h x hx
  simp only [Bool.not_eq_true'] at hall
  have hMem : claimed.contains x = true := by simpa [List.contains_iff_mem] using hIn
  rw [hall] at hMem
  cases hMem

/-- Select a pairwise non-overlapping list of clusters in deterministic MDL rank order, carrying
    a kernel proof that no declaration name belongs to two distinct selected clusters. -/
def selectNonOverlappingClusters (clusters : List HoistSourceCluster) :
    { selected : List HoistSourceCluster //
      selected.Pairwise (fun a b => listsDisjoint a.memberNames b.memberNames) } :=
  let sorted := clusters.mergeSort clusterRankOrder
  let rec go (remaining : List HoistSourceCluster) (claimed : List String) :
      { selected : List HoistSourceCluster //
        selected.Pairwise (fun a b => listsDisjoint a.memberNames b.memberNames) ∧
        ∀ s ∈ selected, listsDisjoint s.memberNames claimed } :=
    match remaining with
    | [] => ⟨[], ⟨List.Pairwise.nil, by intro _ h; cases h⟩⟩
    | c :: rest =>
      if hDisj : disjointFromClaimed claimed c.memberNames = true then
        let cNames := c.memberNames
        let claimed' := cNames ++ claimed
        let ⟨tail, hPair, hTailDisj⟩ := go rest claimed'
        have hcDisjClaimed : listsDisjoint cNames claimed :=
          disjointFromClaimed_spec claimed cNames hDisj
        have hcDisjTail : ∀ s ∈ tail, listsDisjoint cNames s.memberNames := by
          intro s hs x hxC hxS
          have hSDisj := hTailDisj s hs x hxS
          exact hSDisj (List.mem_append_left claimed hxC)
        ⟨c :: tail,
          ⟨List.Pairwise.cons hcDisjTail hPair,
            by
              intro s hs x hxS hxCl
              rcases List.mem_cons.mp hs with rfl | hMem
              · exact hcDisjClaimed x hxS hxCl
              · exact hTailDisj s hMem x hxS (List.mem_append_right cNames hxCl)⟩⟩
      else
        let ⟨tail, hPair, hTailDisj⟩ := go rest claimed
        ⟨tail, ⟨hPair, hTailDisj⟩⟩
  let ⟨sel, hPair, _⟩ := go sorted []
  ⟨sel, hPair⟩

/-! ### Section 5: Pure Helper & `@[simp]` Lemma Rendering -/

/-- Render a hoisted helper definition and its companion `@[simp]` unfolding lemma using an
    explicit proof tactic string (e.g. `"rfl"`, `"by unfold <stem>; rfl"`, `"by simp [<stem>]"`).
    Use `isPrivate := true` for intra-module hoisting and `isPrivate := false` for cross-module
    shared-ancestor hoisting. -/
def renderHoistedHelperAndLemmaWithProof
    (isPrivate : Bool)
    (hoistedName : NonEmptyText) (paramBinders : List NonEmptyText)
    (paramNames : List NonEmptyText) (retTy : NonEmptyText) (bodyText : NonEmptyText)
    (proofText : String) :
    NonEmptyText × NonEmptyText :=
  let visPrefix := if isPrivate then "private " else ""
  let bindersStr := String.intercalate " " (paramBinders.map (·.raw))
  let namesStr := String.intercalate " " (paramNames.map (·.raw))
  let defSig :=
    if bindersStr.isEmpty then s!"{visPrefix}def {hoistedName.raw} : {retTy.raw}"
    else s!"{visPrefix}def {hoistedName.raw} {bindersStr} : {retTy.raw}"
  let defSrc := s!"{defSig} :=\n  {bodyText.raw}\n"
  let lhsApp :=
    if namesStr.isEmpty then hoistedName.raw
    else s!"{hoistedName.raw} {namesStr}"
  let lemSig :=
    if bindersStr.isEmpty then s!"@[simp] {visPrefix}theorem {hoistedName.raw}_eq"
    else s!"@[simp] {visPrefix}theorem {hoistedName.raw}_eq {bindersStr}"
  let lemSrc := s!"{lemSig} :\n    {lhsApp} = {bodyText.raw} := {proofText}\n"
  (NonEmptyText.ofOr "def" defSrc, NonEmptyText.ofOr "@[simp] theorem" lemSrc)

/-- Render a hoisted helper definition and its companion `@[simp]` unfolding lemma (`:= rfl`).
    Use `isPrivate := true` for intra-module hoisting and `isPrivate := false` for cross-module
    shared-ancestor hoisting. -/
def renderHoistedHelperAndLemmaWithVis
    (isPrivate : Bool)
    (hoistedName : NonEmptyText) (paramBinders : List NonEmptyText)
    (paramNames : List NonEmptyText) (retTy : NonEmptyText) (bodyText : NonEmptyText) :
    NonEmptyText × NonEmptyText :=
  renderHoistedHelperAndLemmaWithProof isPrivate hoistedName paramBinders paramNames retTy bodyText "rfl"

/-- Render a hoisted `private def <name> ...` and its companion `@[simp] private theorem <name>_eq`
    unfolding lemma. -/
def renderHoistedHelperAndLemma
    (hoistedName : NonEmptyText) (paramBinders : List NonEmptyText)
    (paramNames : List NonEmptyText) (retTy : NonEmptyText) (bodyText : NonEmptyText) :
    NonEmptyText × NonEmptyText :=
  renderHoistedHelperAndLemmaWithVis true hoistedName paramBinders paramNames retTy bodyText

/-- Render candidate `(defText, simpLemmaText?)` variants for a hoisted helper in strict
    preference order: `:= rfl` → `:= by unfold <name>; rfl` → `:= by simp [<name>]` → omitted. -/
def renderHoistedHelperCandidates
    (isPrivate : Bool)
    (hoistedName : NonEmptyText) (paramBinders : List NonEmptyText)
    (paramNames : List NonEmptyText) (retTy : NonEmptyText) (bodyText : NonEmptyText) :
    List (NonEmptyText × Option NonEmptyText) :=
  let (defTxt, rflLem) :=
    renderHoistedHelperAndLemmaWithProof isPrivate hoistedName paramBinders paramNames retTy bodyText "rfl"
  let (_, unfoldLem) :=
    renderHoistedHelperAndLemmaWithProof isPrivate hoistedName paramBinders paramNames retTy bodyText
      s!"by unfold {hoistedName.raw}; rfl"
  let (_, simpLem) :=
    renderHoistedHelperAndLemmaWithProof isPrivate hoistedName paramBinders paramNames retTy bodyText
      s!"by simp [{hoistedName.raw}]"
  [(defTxt, some rflLem), (defTxt, some unfoldLem), (defTxt, some simpLem), (defTxt, none)]

/-- Render a delegating clone body calling `<hoistedName> <args...>`. -/
def renderDelegationCall (hoistedName : NonEmptyText) (argTexts : List NonEmptyText) :
    NonEmptyText :=
  let argsStr := String.intercalate " " (argTexts.map fun a =>
    match classifyRhsParens a.raw with
    | .atomic      => a.raw
    | .needsParens => s!"({a.raw})")
  let txt := if argsStr.isEmpty then hoistedName.raw else s!"{hoistedName.raw} {argsStr}"
  NonEmptyText.ofOr hoistedName.raw txt hoistedName.valid

/-! ### Section 6: Pure CST Anti-Unification & Node Counting -/

/-- Count total concrete CST syntax nodes inside `stx` (structural recursion, zero fuel). -/
def countCstNodes (stx : Lean.Syntax) : Nat :=
  match stx with
  | .node _ _ args =>
    1 + (args.attach.toList.map fun ⟨a, _⟩ => countCstNodes a).foldl (· + ·) 0
  | .ident .. => 1
  | .atom ..  => 1
  | .missing  => 0
termination_by sizeOf stx
decreasing_by
  have := Array.sizeOf_lt_of_mem ‹_›
  simp_wf
  omega

/-- Pure helper extracting the `idx`-th child from every `.node` in `ss` (for lockstep CST
    anti-unification). -/
private def extractNodeChildSlice (idx : Nat) : List Lean.Syntax → Option (List Lean.Syntax)
  | [] => some []
  | .node _ _ args :: tl =>
    match args[idx]?, extractNodeChildSlice idx tl with
    | some ch, some rest => some (ch :: rest)
    | _, _               => none
  | _ :: _ => none

private theorem sizeOf_extractNodeChildSlice_le (idx : Nat) :
    ∀ (ss cs : List Lean.Syntax),
      extractNodeChildSlice idx ss = some cs → sizeOf cs ≤ sizeOf ss
  | [], cs, h => by
    simp [extractNodeChildSlice] at h; subst h; simp
  | .node _ _ args :: tl, cs, h => by
    simp only [extractNodeChildSlice] at h
    cases hGet : args[idx]? with
    | none => simp [hGet] at h
    | some ch =>
      cases hTl : extractNodeChildSlice idx tl with
      | none => simp [hGet, hTl] at h
      | some rest =>
        simp only [hGet, hTl, Option.some.injEq] at h
        subst h
        have hMem : ch ∈ args := by
          rcases Array.getElem?_eq_some_iff.mp hGet with ⟨hlt, heq⟩
          rw [← heq]
          exact Array.getElem_mem hlt
        have hcLt : sizeOf ch < sizeOf args := Array.sizeOf_lt_of_mem hMem
        have hTlLe := sizeOf_extractNodeChildSlice_le idx tl rest hTl
        simp only [List.cons.sizeOf_spec, Syntax.node.sizeOf_spec]
        omega
  | .missing :: _, _, h | .atom .. :: _, _, h | .ident .. :: _, _, h => by
    simp [extractNodeChildSlice] at h

private theorem sizeOf_extractNodeChildSlice_lt (idx : Nat) (ss cs : List Lean.Syntax)
    (hne : ss ≠ []) (h : extractNodeChildSlice idx ss = some cs) : sizeOf cs < sizeOf ss := by
  cases ss with
  | nil => exact absurd rfl hne
  | cons hd tl =>
    cases hd with
    | node _ _ args =>
      simp only [extractNodeChildSlice] at h
      cases hGet : args[idx]? with
      | none => simp [hGet] at h
      | some ch =>
        cases hTl : extractNodeChildSlice idx tl with
        | none => simp [hGet, hTl] at h
        | some rest =>
          simp only [hGet, hTl, Option.some.injEq] at h
          subst h
          have hMem : ch ∈ args := by
            rcases Array.getElem?_eq_some_iff.mp hGet with ⟨hlt, heq⟩
            rw [← heq]
            exact Array.getElem_mem hlt
          have hcLt : sizeOf ch < sizeOf args := Array.sizeOf_lt_of_mem hMem
          have hTlLe := sizeOf_extractNodeChildSlice_le idx tl rest hTl
          simp only [List.cons.sizeOf_spec, Syntax.node.sizeOf_spec]
          omega
    | missing => simp [extractNodeChildSlice] at h
    | atom _ _ => simp [extractNodeChildSlice] at h
    | ident _ _ _ _ => simp [extractNodeChildSlice] at h

private def extractNodeChildSliceLt (idx : Nat) (ss : List Lean.Syntax) (hne : ss ≠ []) :
    Option { cs : List Lean.Syntax // sizeOf cs < sizeOf ss } :=
  match h : extractNodeChildSlice idx ss with
  | none    => none
  | some cs => some ⟨cs, sizeOf_extractNodeChildSlice_lt idx ss cs hne h⟩

/-- Closed child-slot policy governing where lockstep CST anti-unification may introduce
    expression holes without corrupting patterns, binders, field names, or tactics. -/
private inductive ChildSlotPolicy where
  | expr
  | exprList
  | structural
  | mustMatch
  deriving Repr, BEq, DecidableEq

/-- Syntax node kinds treated as atomic leaves during CST anti-unification: they are NEVER
    split into child holes (e.g. literals, interpolated strings, tactics, `_`, explicit `@f`). -/
private def isAtomicCstNode (k : Lean.SyntaxNodeKind) : Bool :=
  k == numLitKind || k == strLitKind || k == charLitKind || k == scientificLitKind ||
  k == interpolatedStrKind || k == interpolatedStrLitKind || k == `termS!_ ||
  k == ``Lean.Parser.Term.byTactic || k == ``Lean.Parser.Term.hole ||
  k == ``Lean.Parser.Term.explicit || k == ``Lean.Parser.Term.proj ||
  k == ``Lean.Parser.Term.quotedName || k == ``Lean.Parser.Term.doubleQuotedName ||
  k == ``Lean.Parser.Term.typeSpec

/-- Syntax node kinds whose differing subtrees must NEVER be replaced with a bare hole directly
    (e.g. dot-identifiers `.map` / `.ok` cannot be elaborated standalone without expected type). -/
private def isNeverAbstractNode (k : Lean.SyntaxNodeKind) : Bool :=
  k == ``Lean.Parser.Term.dotIdent || k == `null ||
  k == ``Lean.Parser.Term.matchAlts || k == ``Lean.Parser.Term.matchAlt ||
  k == ``Lean.Parser.Term.matchDiscr || k == ``Lean.Parser.Term.letConfig ||
  k == ``Lean.Parser.Term.letDecl || k == ``Lean.Parser.Term.letIdDecl ||
  k == ``Lean.Parser.Term.letPatDecl || k == ``Lean.Parser.Term.letRecDecl ||
  k == ``Lean.Parser.Term.letId || k == ``Lean.Parser.Term.basicFun ||
  k == ``Lean.Parser.Term.doSeq || k == ``Lean.Parser.Term.doSeqIndent ||
  k == ``Lean.Parser.Term.doSeqBracketed || k == ``Lean.Parser.Term.doSeqItem ||
  k == ``Lean.Parser.Term.doExpr || k == ``Lean.Parser.Term.doLet ||
  k == ``Lean.Parser.Term.doLetRec || k == ``Lean.Parser.Term.doIdDecl ||
  k == ``Lean.Parser.Term.doPatDecl || k == ``Lean.Parser.Term.doLetArrow ||
  k == ``Lean.Parser.Term.structInstFields || k == ``Lean.Parser.Term.structInstField ||
  k == ``Lean.Parser.Term.structInstLVal || k == ``Lean.Parser.Term.structInstFieldDef ||
  k == ``Lean.Parser.Term.optEllipsis || k == ``Lean.Parser.Term.namedArgument ||
  k == ``Lean.binderIdent || k == ``Lean.Parser.Term.typeSpec

/-- Determine the slot policy for child `i` (of `arity`) under a parent node of kind `k`.
    Handles all Lean 4 syntactic constructs generically (zero hardcoded operator lists). -/
private def childSlotPolicy (k : Lean.SyntaxNodeKind) (i arity : Nat) (inExprList : Bool) :
    ChildSlotPolicy :=
  if k == `null then
    if inExprList then .expr else .structural
  else if k == ``Lean.Parser.Term.match then
    if i == 1 || i == 2 then .mustMatch
    else if i == 3 || i == 5 then .structural
    else .expr
  else if k == ``Lean.Parser.Term.matchAlts then .structural
  else if k == ``Lean.Parser.Term.matchAlt then
    if i == 1 then .mustMatch
    else if i == 3 then .expr
    else .structural
  else if k == ``Lean.Parser.Term.matchDiscr then
    if i == 0 then .mustMatch else .expr
  else if k == `termDepIfThenElse then
    if i == 1 then .mustMatch else .expr
  else if k == ``Lean.Parser.Term.let then
    if i == 1 || i == 2 then .structural else .expr
  else if k == ``Lean.Parser.Term.letDecl then .structural
  else if k == ``Lean.Parser.Term.letIdDecl then
    if i == 0 || i == 1 || i == 2 then .mustMatch else .expr
  else if k == ``Lean.Parser.Term.letPatDecl then
    if i == 0 || i == 1 then .mustMatch
    else if i == 3 then .expr
    else .mustMatch
  else if k == ``Lean.Parser.Term.letRecDecl then .mustMatch
  else if k == ``Lean.Parser.Term.fun then
    if i == 1 then .structural else .expr
  else if k == ``Lean.Parser.Term.basicFun then
    if i + 1 == arity then .expr else .mustMatch
  else if k == ``Lean.Parser.Term.do || k == ``Lean.Parser.Term.doSeq ||
      k == ``Lean.Parser.Term.doSeqIndent || k == ``Lean.Parser.Term.doSeqBracketed ||
      k == ``Lean.Parser.Term.doSeqItem || k == ``Lean.Parser.Term.doLet ||
      k == ``Lean.Parser.Term.doLetRec || k == ``Lean.Parser.Term.doLetArrow then .structural
  else if k == ``Lean.Parser.Term.doExpr then .expr
  else if k == ``Lean.Parser.Term.doIdDecl then
    if i + 1 == arity then .expr else .mustMatch
  else if k == ``Lean.Parser.Term.doPatDecl then
    if i == 2 then .expr else .mustMatch
  else if k == ``Lean.Parser.Term.structInst then
    if i == 2 then .structural else if i == 1 || i == 3 || i == 4 then .mustMatch else .expr
  else if k == ``Lean.Parser.Term.structInstFields || k == ``Lean.Parser.Term.structInstField then
    if k == ``Lean.Parser.Term.structInstField && i == 0 then .mustMatch else .structural
  else if k == ``Lean.Parser.Term.structInstFieldDef then
    if i == 2 then .expr else .mustMatch
  else if k == ``Lean.Parser.Term.namedArgument then
    if i == 1 then .mustMatch else .expr
  else if k == ``Lean.Parser.Term.app then
    if i == 1 then .exprList else .expr
  else if k == ``Lean.Parser.Term.anonymousCtor || k == `«term[_]» ||
      k == `«term#[_,]» || k == ``Lean.Parser.Term.tuple ||
      k == ``Lean.Parser.Term.paren then
    if i == 1 then .exprList else .expr
  else if k == ``Lean.Parser.Term.dotIdent then .mustMatch
  else .expr

/-- Reuse an existing hole when an identical `argTexts` tuple was already abstracted, or
    allocate a fresh `p{holes.length}` respecting `maxHoleArity` (`5`). -/
private def internCstHole (texts : List String) (holes : List CstHole) :
    Option (NonEmptyText × List CstHole) :=
  if texts.any (·.isEmpty) then none
  else
    let wrapped := texts.map (NonEmptyText.ofOr "0")
    match holes.find? (fun h => h.argTexts == wrapped) with
    | some existing => some (existing.paramName, holes)
    | none =>
      if holes.length ≥ maxHoleArity then none
      else
        let pName := NonEmptyText.ofOr "p" s!"p{holes.length}"
        let hole : CstHole := { paramName := pName, argTexts := wrapped }
        some (pName, holes ++ [hole])

/-- Apply disjoint `(startByte, endByte, replacement)` edits within `[rootStart, rootEnd)` of
    `src`, preserving all untouched bytes (whitespace, newlines, indentation, comments, dots). -/
private def applyByteEditsInRange (src : SourceBytes) (rootStart rootEnd : Nat)
    (edits : List (Nat × Nat × String)) : String :=
  let sorted := edits.mergeSort fun a b => a.1 < b.1 || (a.1 == b.1 && a.2.1 ≤ b.2.1)
  let (acc, cursor) := sorted.foldl (init := ("", rootStart)) fun (out, pos) (s, e, repl) =>
    if s < pos || e < s || e > rootEnd then (out, pos)
    else (out ++ sliceSourceUtf8 src pos s ++ repl, e)
  (acc ++ sliceSourceUtf8 src cursor rootEnd).trimAscii.toString

/-- Try abstracting the head syntax `first` (with aligned `texts`) as a single expression hole,
    returning `(edits, holes', sharedCount = 0)` when legal. -/
private def tryAbstractHole (src0 : SourceBytes) (first : Lean.Syntax)
    (texts : List String) (holes : List CstHole) (canAbstractHere : Bool) :
    Option (List (Nat × Nat × String) × List CstHole × Nat) :=
  if !canAbstractHere then none
  else
    match first with
    | .node _ k _ =>
      if isNeverAbstractNode k then none
      else
        match first.getPos?, first.getTailPos? with
        | some p, some q =>
          if p.byteIdx < q.byteIdx && q.byteIdx ≤ src0.raw.size then
            match internCstHole texts holes with
            | none => none
            | some (pName, hs') => some ([(p.byteIdx, q.byteIdx, pName.raw)], hs', 0)
          else none
        | _, _ => none
    | .missing => none
    | .atom .. => none
    | .ident .. =>
      match first.getPos?, first.getTailPos? with
      | some p, some q =>
        if p.byteIdx < q.byteIdx && q.byteIdx ≤ src0.raw.size then
          match internCstHole texts holes with
          | none => none
          | some (pName, hs') => some ([(p.byteIdx, q.byteIdx, pName.raw)], hs', 0)
        else none
      | _, _ => none

/-- General lockstep recursive CST anti-unifier over ANY `Lean.Syntax.node kind args`.
    Produces disjoint byte edits relative to `src0` (preserving exact layout/indentation/comments),
    the deduplicated hole list (≤ `maxHoleArity`), and the count of shared concrete CST nodes. -/
private def cstAntiUnifyGoMulti (srcs : List SourceBytes) (stxs : List Lean.Syntax)
    (holes : List CstHole) (canAbstractHere : Bool) (inExprList : Bool) :
    Option (List (Nat × Nat × String) × List CstHole × Nat) :=
  match srcs, stxs with
  | _, [] => none
  | [], _ => none
  | src0 :: _, first :: rest =>
    let texts := (srcs.zip stxs).map fun (s, stx) => syntaxText s stx
    match texts with
    | [] => none
    | t0 :: tRest =>
      if tRest.all (· == t0) && (t0.isEmpty == false || first.isMissing ||
          (match first with | .node _ `null args => args.isEmpty | _ => false)) then
        some ([], holes, countCstNodes first)
      else
        let atomMatch :=
          match first with
          | .atom _ av => rest.all fun | .atom _ v => v == av | _ => false
          | _          => false
        if atomMatch then
          some ([], holes, 1)
        else
          let childAttempt? : Option (List (Nat × Nat × String) × List CstHole × Nat) :=
            match hFirst : first with
            | .node info k0 a0 =>
              if isAtomicCstNode k0 then none
              else
                let allSameNode :=
                  rest.all fun
                    | .node _ k a => k == k0 && a.size == a0.size
                    | _           => false
                if !allSameNode then none
                else
                  let arity := a0.size
                  let folded := (List.range arity).foldl
                    (init := some (([] : List (Nat × Nat × String)), holes, 0)) fun acc i =>
                      match acc with
                      | none => none
                      | some (editsAcc, hs, sharedAcc) =>
                        match extractNodeChildSliceLt i (Syntax.node info k0 a0 :: rest) (by simp) with
                        | none => none
                        | some ⟨colStxs, _hColLt⟩ =>
                          match childSlotPolicy k0 i arity inExprList with
                          | .mustMatch =>
                            let colTexts := (srcs.zip colStxs).map fun (s, stx) => syntaxText s stx
                            match colTexts with
                            | [] => none
                            | ct0 :: ctRest =>
                              let colAtoms :=
                                match colStxs with
                                | .atom _ av :: _ =>
                                  colStxs.all fun | .atom _ v => v == av | _ => false
                                | _ => false
                              let colEmpty :=
                                match colStxs with
                                | .missing :: _ => colStxs.all (·.isMissing)
                                | .node _ `null as :: _ =>
                                  as.isEmpty && colStxs.all fun
                                    | .node _ `null bs => bs.isEmpty
                                    | _                => false
                                | _ => false
                              if colAtoms || colEmpty || (!ct0.isEmpty && ctRest.all (· == ct0)) then
                                let colSh := match colStxs with | c0 :: _ => countCstNodes c0 | [] => 0
                                some (editsAcc, hs, sharedAcc + colSh)
                              else none
                          | .structural =>
                            match cstAntiUnifyGoMulti srcs colStxs hs false false with
                            | some (ce, hs', cs) => some (editsAcc ++ ce, hs', sharedAcc + cs)
                            | none               => none
                          | .exprList =>
                            match cstAntiUnifyGoMulti srcs colStxs hs false true with
                            | some (ce, hs', cs) => some (editsAcc ++ ce, hs', sharedAcc + cs)
                            | none               => none
                          | .expr =>
                            match cstAntiUnifyGoMulti srcs colStxs hs true false with
                            | some (ce, hs', cs) => some (editsAcc ++ ce, hs', sharedAcc + cs)
                            | none               => none
                  match folded with
                  | none => none
                  | some (es, hs', sh) => some (es, hs', sh + 1)
            | _ => none
          match childAttempt? with
          | some r => some r
          | none   => tryAbstractHole src0 first texts holes canAbstractHere
termination_by sizeOf stxs
decreasing_by
  all_goals
    simpa [hFirst] using _hColLt

/-- Run general lockstep CST anti-unification across two or more `(SourceBytes, Syntax)` pairs
    (supporting cross-module members from distinct source buffers).
    Requires a non-trivial shared skeleton (`sharedNodes ≥ 2`) and at most `maxHoleArity` (`5`)
    extracted parameter holes. -/
def antiUnifyCstBodiesMulti (pairs : List (SourceBytes × Lean.Syntax)) :
    Option CstAntiUnifyResult :=
  match pairs with
  | [] | [_] => none
  | (src0, stx0) :: _ =>
    match stx0.getPos?, stx0.getTailPos? with
    | some p0, some q0 =>
      if p0.byteIdx ≥ q0.byteIdx || q0.byteIdx > src0.raw.size then none
      else
        match cstAntiUnifyGoMulti (pairs.map (·.1)) (pairs.map (·.2)) [] true false with
        | none => none
        | some (edits, holes, sharedCnt) =>
          if sharedCnt < 2 then none
          else
            let tmpl := applyByteEditsInRange src0 p0.byteIdx q0.byteIdx edits
            if holes.any (fun h => h.paramName.raw == tmpl.trimAscii.toString) then none
            else
              match NonEmptyText.parse tmpl with
              | .ok ne   => some { templateText := ne, holes := holes }
              | .error _ => none
    | _, _ => none

/-- Run lockstep CST anti-unification across two or more member RHS syntax trees, requiring
    a non-trivial shared skeleton and at most `maxHoleArity` (`5`) extracted parameter holes. -/
def antiUnifyCstBodies (src : SourceBytes) (bodies : List Lean.Syntax) :
    Option CstAntiUnifyResult :=
  antiUnifyCstBodiesMulti (bodies.map (src, ·))

/-! ### Section 6b: Common Compound CST Subexpression Finder (for Stitch-Only Clusters) -/

private def isSafeHoistSubexprNode (k : Lean.SyntaxNodeKind) : Bool :=
  k == `«term_+_» || k == `«term_*_» || k == `«term_-_» ||
  k == `«term_/_» || k == `«term_++_» || k == ``Lean.Parser.Term.app

private def containsBinderLikeNode (stx : Lean.Syntax) : Bool :=
  match stx with
  | .node _ kind args =>
    let bad :=
      kind == ``Lean.Parser.Term.fun ||
      kind == ``Lean.Parser.Term.let ||
      kind == ``Lean.Parser.Term.match ||
      kind == ``Lean.Parser.Term.byTactic
    bad || args.attach.any (fun ⟨a, _⟩ => containsBinderLikeNode a)
  | _ => false
termination_by sizeOf stx
decreasing_by
  have := Array.sizeOf_lt_of_mem ‹_›
  simp_wf
  omega

/-- Collect all safe compound CST subexpressions with `countCstNodes ≥ minNodes` inside `stx`,
    paired with their trimmed source text and exact anchor. -/
def collectCompoundSubexprs (src : SourceBytes) (stx : Lean.Syntax) (minNodes : Nat) :
    List (String × Nat × SubtreeAnchor) :=
  match stx with
  | .node _ kind args =>
    let here :=
      if isSafeHoistSubexprNode kind && !containsBinderLikeNode stx then
        let cnt := countCstNodes stx
        let txt := syntaxText src stx
        if cnt ≥ minNodes && !txt.isEmpty then
          match mkExactAnchor? src stx with
          | some anc => [(txt, cnt, anc)]
          | none     => []
        else []
      else []
    let kids := (args.attach.toList.map fun ⟨a, _⟩ => collectCompoundSubexprs src a minNodes).flatten
    here ++ kids
  | _ => []
termination_by sizeOf stx
decreasing_by
  have := Array.sizeOf_lt_of_mem ‹_›
  simp_wf
  omega

/-- Find the first sub-syntax inside `stx` whose trimmed source text equals `want`. -/
def findSubexprByText? (src : SourceBytes) (stx : Lean.Syntax) (want : String) :
    Option Lean.Syntax :=
  if syntaxText src stx == want then some stx
  else
    match stx with
    | .node _ _ args => args.attach.findSome? fun ⟨a, _⟩ => findSubexprByText? src a want
    | _              => none
termination_by sizeOf stx
decreasing_by
  have := Array.sizeOf_lt_of_mem ‹_›
  simp_wf
  omega

/-- Find the largest exact compound CST subexpression occurring in ALL member RHSs (for Stitch
    abstractions where outer expression shapes differ). Returns `(subexprText, memberAnchors)`. -/
def findCommonCstSubexpr? (src : SourceBytes) (rhss : List Lean.Syntax) (minNodes : Nat := 5) :
    Option (NonEmptyText × List SubtreeAnchor) :=
  match rhss with
  | [] | [_] => none
  | first :: rest =>
    let candsFirst := collectCompoundSubexprs src first minNodes
    let restLists := rest.map (fun r => collectCompoundSubexprs src r minNodes)
    let matched := candsFirst.filterMap fun (txt, cnt, firstAnc) =>
      let restAncs? := restLists.mapM fun rs =>
        (rs.find? (fun (t, _, _) => t == txt)).map (·.2.2)
      match restAncs? with
      | some restAncs => some (txt, cnt, firstAnc :: restAncs)
      | none          => none
    let sorted := matched.mergeSort fun a b =>
      a.2.1 > b.2.1 || (a.2.1 == b.2.1 && a.1 ≤ b.1)
    match sorted with
    | [] => none
    | (txt, _, ancs) :: _ =>
      match NonEmptyText.parse txt with
      | .ok ne   => some (ne, ancs)
      | .error _ => none

/-- Track namespace prefix stack across parsed commands so declarations inside `namespace Foo`
    match their full `Dedupe` user names (`Foo.bar`). -/
def collectCommandsWithNamespace (cmds : List ParsedCommand) : List (ParsedCommand × Name × Name) :=
  let rec go (remaining : List ParsedCommand) (nsStack : List Name)
      (acc : List (ParsedCommand × Name × Name)) : List (ParsedCommand × Name × Name) :=
    match remaining with
    | [] => acc.reverse
    | cmd :: rest =>
      let curNs := match nsStack with | h :: _ => h | [] => .anonymous
      let k := cmd.stx.getKind
      let nextNsStack :=
        if k == ``Lean.Parser.Command.namespace then
          match (cmd.stx.getArgs[1]? : Option Lean.Syntax) with
          | some (Lean.Syntax.ident _ _ nm _) => (curNs ++ nm) :: nsStack
          | _                                 => nsStack
        else if k == ``Lean.Parser.Command.section then
          curNs :: nsStack
        else if k == ``Lean.Parser.Command.end then
          nsStack.drop 1
        else nsStack
      let acc' :=
        match commandDeclName? cmd.stx with
        | some rawNm => (cmd, curNs, curNs ++ rawNm) :: acc
        | none       => acc
      go rest nextNsStack acc'
  go cmds [] []

/-- Scope frame tracked while extracting active `namespace` / `open` context before a cluster. -/
private inductive ScopeFrame where
  | ns      (name : Name)
  | sect
  | openCmd (text : NonEmptyText)

private def dropThroughTopBlock : List ScopeFrame → List ScopeFrame
  | []               => []
  | .ns _ :: rest    => rest
  | .sect :: rest    => rest
  | .openCmd _ :: tl => dropThroughTopBlock tl

/-- Extract the active enclosing `namespace` name, opening header (`namespace ...` / `open ...`),
    and matching closing footer (`end ...`) preceding `beforeByte` in `cmds`.
    Ensures `_aspHoistTypeProbe` elaborates hole types in the exact lexical scope of the cloned
    declarations. -/
def activeScopeHeader (src : SourceBytes) (cmds : List ParsedCommand) (beforeByte : Nat) :
    Name × String × String :=
  let framesRev :=
    cmds.foldl (init := ([] : List ScopeFrame)) fun stack cmd =>
      if cmd.anchor.span.startByte.val ≥ beforeByte then stack
      else
        let k := cmd.stx.getKind
        if k == ``Lean.Parser.Command.namespace then
          match (cmd.stx.getArgs[1]? : Option Lean.Syntax) with
          | some (Lean.Syntax.ident _ _ nm _) => .ns nm :: stack
          | _                                 => stack
        else if k == ``Lean.Parser.Command.section then
          .sect :: stack
        else if k == ``Lean.Parser.Command.end then
          dropThroughTopBlock stack
        else if k == ``Lean.Parser.Command.open then
          let txt := syntaxText src cmd.stx
          match NonEmptyText.parse txt with
          | .ok ne   => .openCmd ne :: stack
          | .error _ => stack
        else stack
  let frames := framesRev.reverse
  let enclosingNs := frames.foldl (init := Name.anonymous) fun acc f =>
    match f with
    | .ns nm => acc ++ nm
    | _      => acc
  let openHeader := frames.foldl (init := "") fun acc f =>
    match f with
    | .ns nm     => acc ++ s!"namespace {nm}\n"
    | .openCmd t => acc ++ s!"{t.raw}\n"
    | .sect      => acc
  let closeFooter := framesRev.foldl (init := "") fun acc f =>
    match f with
    | .ns nm => acc ++ s!"end {nm}\n"
    | _      => acc
  (enclosingNs, openHeader, closeFooter)

/-- Find a declaration command in `cmds` matching a `Dedupe` `userName` (either exact qualified
    `curNs ++ rawNm` or matching `rawNm` when in the root namespace). -/
def findDeclCommandByUserName? (cmds : List ParsedCommand) (want : String) :
    Option (ParsedCommand × Name × Name) :=
  let withNs := collectCommandsWithNamespace cmds
  withNs.find? (fun (_, _, fullNm) => fullNm.toString == want) <|>
  withNs.find? (fun (_, _, fullNm) => lastNameComponent fullNm == want)

/-- Compute total CST syntax nodes across declaration RHSs in `cmds` matching `names` using full
    namespace-qualified names from `collectCommandsWithNamespace`. -/
def sumNamespacedCstNodes (cmds : List ParsedCommand) (names : List String)
    (nsPrefix : Name) : Nat :=
  let withNs := collectCommandsWithNamespace cmds
  withNs.foldl (init := 0) fun acc (tc, _, fullNm) =>
    let fullStr := fullNm.toString
    let matched := names.any fun wn =>
      fullStr == wn ||
      (!nsPrefix.isAnonymous && fullNm == nsPrefix ++ wn.toName)
    if matched then
      match commandSigAndVal? tc.stx with
      | some (_, val) =>
        match declValSimpleRhs? val with
        | some r => acc + countCstNodes r
        | none   => acc
      | none => acc
    else acc

/-- Build a deletion patch stripping the `private ` modifier from a declaration command so
    downstream modules can call it directly. -/
def stripPrivateModifierPatch? (src : SourceBytes) (cmd : ParsedCommand) : Option RawSpanPatch :=
  let rec findPriv (stx : Lean.Syntax) : Option SubtreeAnchor :=
    match stx with
    | .node _ kind args =>
      if kind == ``Lean.Parser.Command.private then
        match mkExactAnchor? src stx with
        | none => none
        | some anc =>
          let s := anc.span.startByte.val
          let e := anc.span.endByte.val
          let e' := if e < src.raw.size && src.raw[e]? == some ' '.toUInt8 then e + 1 else e
          mkRangeAnchor? src anc.nodeKind s e'
      else
        args.attach.findSome? fun ⟨a, _⟩ => findPriv a
    | _ => none
  termination_by sizeOf stx
  decreasing_by
    have := Array.sizeOf_lt_of_mem ‹_›
    simp_wf
    omega
  (findPriv cmd.stx).map RawSpanPatch.delete

/-- Extract the return type string from a `declSig`/`optDeclSig` `typeSpec` node. -/
def extractTypeSpecText (src : SourceBytes) (sig : Lean.Syntax) : String :=
  match sigTypeSpec? sig with
  | some (.node _ `Lean.Parser.Term.typeSpec args) =>
    match args[1]? with
    | some tyStx => syntaxText src tyStx
    | none       => ""
  | _ => ""

/-- Resolve the kernel constant name of a computational `def` inside `modName` from its `Dedupe`
    user-facing name (`CloneMember.declName`). -/
def findDefKernelName? (env : Environment) (modName : String) (userDeclName : String) :
    Option Name :=
  match env.header.moduleNames.findIdx? (fun mn => mn.toString == modName) with
  | none => none
  | some idx =>
    if h : idx < env.header.moduleData.size then
      let md := env.header.moduleData[idx]
      (md.constNames.zip md.constants).findSome? fun (nm, ci) =>
        match ci with
        | .defnInfo _ =>
          if (userName nm).toString == userDeclName then some nm else none
        | _ => none
    else none

/-- Collect all user-facing declaration names owned by `modName` in `env`. -/
def collectModuleDeclNames (env : Environment) (modName : String) : List String :=
  match env.header.moduleNames.findIdx? (fun mn => mn.toString == modName) with
  | none => []
  | some idx =>
    if h : idx < env.header.moduleData.size then
      let md := env.header.moduleData[idx]
      md.constNames.toList.filterMap fun nm =>
        if isStructuralAuxDecl env nm then none else some (userName nm).toString
    else []

/-- True iff `m` matches any entry in `protectedRoots` or `protectedExtraNames`. -/
def isMemberProtected (protectedRoots : List ProtectedRoot) (protectedExtraNames : List Name)
    (m : CloneMember) : Bool :=
  let want := m.declName.raw
  let wantLeaf := leafIdentOfString want
  protectedRoots.any (fun r =>
    let u := (userName r.name).toString
    u == want || leafIdentOfString u == wantLeaf && u == m.moduleName.raw ++ "." ++ wantLeaf ||
      r.name.toString == want) ||
  protectedExtraNames.any (fun pn =>
    let u := (userName pn).toString
    u == want || pn.toString == want)

/-- Render a globally unambiguous public reference to `fullName`. -/
def renderQualifiedPublicCall (fullName : Name) : String :=
  let u := userName fullName
  if u.isAnonymous then fullName.toString
  else "_root_." ++ u.toString

/-- Rename occurrences of `oldName` inside `bodyStx` (for hoisting self-recursive defs) and
    return the updated body text. -/
def renameSelfIdentInBody (src : SourceBytes) (bodyStx : Lean.Syntax)
    (oldName : Name) (newName : String) : String :=
  let spans := collectIdentSpansMatching src bodyStx oldName
  if spans.isEmpty then syntaxText src bodyStx
  else
    let baseStart := match bodyStx.getPos? with | some p => p.byteIdx | none => 0
    let baseEnd := match bodyStx.getTailPos? with | some q => q.byteIdx | none => src.raw.size
    let patches := spans.filterMap fun anc => mkTextPatch? anc newName
    match DisjointPatches.fromList patches with
    | .error _ => syntaxText src bodyStx
    | .ok dp =>
      match applyDisjointPatchesSourceChecked src dp with
      | .error _ => syntaxText src bodyStx
      | .ok patched =>
        let delta : Int := (patched.raw.size : Int) - (src.raw.size : Int)
        let adjEnd := Int.toNat (max 0 ((baseEnd : Int) + delta))
        (sliceSourceUtf8 patched baseStart adjEnd).trimAscii.toString

/-- Extract parameter binder pairs `(binderText, nameText)` whose parameter name occurs as an
    identifier inside `subexprStx`. -/
def filterBindersUsedInSubexpr (baseBinders baseNames : List NonEmptyText)
    (subexprStx : Lean.Syntax) : List NonEmptyText × List NonEmptyText :=
  let idents := (collectAllIdentNames subexprStx).map (·.toString)
  let pairs := baseBinders.zip baseNames
  let kept := pairs.filter fun (_, nm) => idents.contains nm.raw
  (kept.map (·.1), kept.map (·.2))

/-- Collect exact identifier replacement patches redirecting references to `targetKernel`
    (and unqualified `userName targetKernel` when `matchUnqual := true`) inside `cmds`,
    strictly skipping any command whose declaration name is in `skipDeclNames`. -/
def collectRedirectIdentPatches (src : SourceBytes) (cmds : List ParsedCommand)
    (targetKernel : Name) (canonCallTxt : String) (matchUnqual : Bool)
    (skipDeclNames : List Name) : List RawSpanPatch :=
  let uTarget := userName targetKernel
  let leafTarget := lastNameComponent uTarget
  let withNs := collectCommandsWithNamespace cmds
  withNs.flatMap fun (cmd, _, fullNm) =>
    if skipDeclNames.any (fun sn => sn == fullNm || userName sn == fullNm || lastNameComponent (userName sn) == lastNameComponent fullNm && sn == targetKernel) then
      []
    else
      let spans := collectIdentSpansMatching src cmd.stx targetKernel
      let extraSpans :=
        if matchUnqual && uTarget != targetKernel then
          collectIdentSpansMatching src cmd.stx uTarget
        else []
      let leafSpans :=
        if matchUnqual && leafTarget != uTarget.toString && !leafTarget.isEmpty then
          collectIdentSpansMatching src cmd.stx (Name.mkSimple leafTarget)
        else []
      let allSpans := (spans ++ extraSpans ++ leafSpans).foldl (init := ([] : List SubtreeAnchor)) fun acc a =>
        if acc.any (fun b => b.span.startByte == a.span.startByte && b.span.endByte == a.span.endByte) then
          acc
        else a :: acc
      allSpans.filterMap fun anc => mkTextPatch? anc canonCallTxt

/-- Expand a command anchor to consume its full standalone line (leading spaces + trailing `\n`)
    for clean deletion patches. -/
def expandCommandDeletePatch (src : SourceBytes) (cmd : ParsedCommand) : RawSpanPatch :=
  let (ls, le) := expandToFullLineIfAlone src cmd.anchor.span.startByte.val cmd.anchor.span.endByte.val
  let delAnc :=
    match mkRangeAnchor? src cmd.anchor.nodeKind ls le with
    | some a => a
    | none   => cmd.anchor
  RawSpanPatch.delete delAnc

/-! ### Section 7: Batch Hoist Planning & Patch Assembly -/

/-- Validate and select a batch of hoist cluster inputs:
    - Refuses overlapping member declarations.
    - Refuses name collisions (NEVER appends `_1`/`_2`!).
    - Requires `memberEdits.length ≥ 2`.
    - Requires simultaneous strict decrease of BOTH `DedupeIR` DAG nodes AND CST nodes. -/
def planHoistBatch (inputs : List HoistClusterInput) (existingNames : List String) :
    HoistSelectionReport :=
  let rec go (remaining : List HoistClusterInput) (usedNames claimedMembers : List String)
      (acc : List HoistCandidatePlan) (collisions : List NonEmptyText)
      (nNoStem nNonShrink nOverlap : Nat) : HoistSelectionReport :=
    match remaining with
    | [] =>
      {
        accepted            := acc.reverse
        skippedCollisions   := collisions.reverse
        skippedNoStem       := FiniteCount.saturate nNoStem
        skippedNonShrinking := FiniteCount.saturate nNonShrink
        skippedOverlap      := FiniteCount.saturate nOverlap
      }
    | inp :: rest =>
      let mNames := inp.members.map (·.declName.raw)
      if !disjointFromClaimed claimedMembers mNames then
        go rest usedNames claimedMembers acc collisions nNoStem nNonShrink (nOverlap + 1)
      else if hLen : 2 ≤ inp.memberEdits.length then
        if hShrink : HoistStrictShrink inp.before inp.after then
          match resolveHoistName mNames inp.skeleton (existingNames ++ usedNames) with
          | .skippedNoStem =>
            go rest usedNames claimedMembers acc collisions (nNoStem + 1) nNonShrink nOverlap
          | .skippedCollision cand =>
            go rest usedNames claimedMembers acc (cand :: collisions) nNoStem nNonShrink nOverlap
          | .named hoistedNm =>
            let mods := inp.members.map (·.moduleName)
            match lowestCommonAncestorModule mods inp.availableMods with
            | none =>
              go rest usedNames claimedMembers acc collisions (nNoStem + 1) nNonShrink nOverlap
            | some lcaMod =>
              let plan : HoistCandidatePlan := {
                hoistedName      := hoistedNm
                placementModule  := lcaMod
                helperDefSource  := inp.helperDefSource
                simpLemma        := inp.simpLemma
                helperAnchor     := inp.helperAnchor
                memberEdits      := inp.memberEdits
                before           := inp.before
                after            := inp.after
                strictShrink     := hShrink
                memberCountGeTwo := hLen
              }
              go rest (hoistedNm.raw :: usedNames) (mNames ++ claimedMembers) (plan :: acc)
                collisions nNoStem nNonShrink nOverlap
        else
          go rest usedNames claimedMembers acc collisions nNoStem (nNonShrink + 1) nOverlap
      else
        go rest usedNames claimedMembers acc collisions nNoStem (nNonShrink + 1) nOverlap
  go inputs [] [] [] [] 0 0 0

private def renderHoistPlanCombinedBytes (plan : HoistCandidatePlan) : ByteArray :=
  match plan.simpLemma with
  | .emitted simpBuf => plan.helperDefSource.raw ++ "\n".toUTF8 ++ simpBuf.raw ++ "\n".toUTF8
  | .omitted         => plan.helperDefSource.raw ++ "\n".toUTF8

/-- Build validated `DisjointPatches` for an intra-module `HoistCandidatePlan` (helper insertion
    plus clone-body delegations). -/
def planHoistIntraFilePatches (plan : HoistCandidatePlan) : Except String DisjointPatches :=
  match SourceBytes.parse (renderHoistPlanCombinedBytes plan) with
  | .error e => .error e
  | .ok helperBuf =>
    let insPatch := RawSpanPatch.insert plan.helperAnchor helperBuf
    let editPatches := plan.memberEdits.map fun me =>
      { anchor := me.anchor, replacement := me.replacement }
    DisjointPatches.fromList (insPatch :: editPatches)

/-- Build validated `DisjointPatches` for ALL pairwise-disjoint accepted intra-module hoist plans
    in a single pass (zero dropped plans after the first). -/
def planHoistIntraFilePatchesBatch (plans : List HoistCandidatePlan) :
    Except String DisjointPatches := do
  let patchLists ← plans.mapM fun plan => do
    let helperBuf ← SourceBytes.parse (renderHoistPlanCombinedBytes plan)
    let insPatch := RawSpanPatch.insert plan.helperAnchor helperBuf
    let editPatches := plan.memberEdits.map fun me =>
      { anchor := me.anchor, replacement := me.replacement }
    pure (insPatch :: editPatches)
  DisjointPatches.fromList patchLists.flatten

/-- Extract parameter binder strings and plain parameter names from a `declSig`/`optDeclSig`. -/
def extractBinderParams (src : SourceBytes) (sig : Lean.Syntax) :
    List NonEmptyText × List NonEmptyText :=
  let binders := sigBinderList sig
  let binderTxts := binders.filterMap fun b =>
    let t := syntaxText src b
    if t.isEmpty then none else some (NonEmptyText.ofOr "_" t)
  let nameTxts := binders.flatMap fun b =>
    match b with
    | .node _ kind args =>
      if kind == ``Lean.Parser.Term.explicitBinder then
        match (args[1]? : Option Lean.Syntax) with
        | some (.node _ `null ns) =>
          ns.toList.filterMap fun
            | .ident _ _ nm _ => some (NonEmptyText.ofOr "_" nm.toString)
            | _               => none
        | _ => []
      else []
    | _ => []
  (binderTxts, nameTxts)

/-- Build `AntiUnifyTarget`s from newly elaborated computational definitions in `elabRes`. -/
def collectInMemoryDefTargets (moduleName : NonEmptyText) (elabRes : ElabCandidateResult) :
    List AntiUnifyTarget :=
  let entries := elabRes.newConstants.toList.mergeSort (fun a b => a.1.toString ≤ b.1.toString)
  entries.filterMap fun (nm, ci) =>
    match ci with
    | .defnInfo dv =>
      if isStructuralAuxDecl elabRes.postEnv nm then none
      else
        let ir := lowerCompDefParametric elabRes.postEnv [] nm dv
        let nodeCnt := (irRootDagNodes ir).val
        if nodeCnt < 5 then none
        else
          let selfRec : SelfRecFlag :=
            if ir.nodes.any (fun n => match n.kind with | .selfRec _ => true | _ => false) then
              .selfRecursive
            else .nonRecursive
          let mem : CloneMember := {
            declName   := NonEmptyText.ofOr "decl" (userName nm).toString
            moduleName := moduleName
          }
          some {
            member     := mem
            targetKind := .compDef
            ir         := ir
            selfRec    := selfRec
            topInduct  := .absent
          }
    | _ => none

/-! ### Section 8: Kernel Theorems (`INV-TEMP-06`) -/

/-- `resolveHoistName` never emits a numeric collision suffix (`_1`, `_2`, ...) and never
    returns a name colliding with `existingNames`.
    Enforces: INV-TEMP-06 -/
theorem resolveHoistName_no_numeric_suffix_and_fresh
    (memberNames : List String) (skeleton : LggSkeleton) (existingNames : List String)
    (ident : NonEmptyText)
    (h : resolveHoistName memberNames skeleton existingNames = .named ident) :
    hasTrailingNumericSuffix ident.raw = false ∧
    collidesWithExisting existingNames ident.raw = false := by
  unfold resolveHoistName at h
  dsimp only at h
  cases hStem :
    (match longestSharedStem memberNames with
     | some s =>
       if s.length ≥ 3 then some s
       else
         match skeletonHeadConstStem? skeleton with
         | some head => some (lowerFirstChar head ++ upperFirstChar s)
         | none      => if s.length ≥ 2 then some s else none
     | none =>
       match skeletonHeadConstStem? skeleton with
       | some head => some (lowerFirstChar head)
       | none      => none) with
  | none => simp [hStem] at h
  | some rawStem =>
    simp only [hStem] at h
    cases hParse : NonEmptyText.parse (trimTrailingNumSuffix rawStem) with
    | error _ => simp [hParse] at h
    | ok cand =>
      simp only [hParse] at h
      split at h
      · cases h
      · rename_i hNotCol
        simp only [HoistNamingOutcome.named.injEq] at h
        subst h
        refine ⟨?_, ?_⟩
        · unfold NonEmptyText.parse at hParse
          split at hParse
          · simp only [Except.ok.injEq] at hParse
            rw [← hParse]
            exact trimTrailingNumSuffix_no_numeric_suffix rawStem
          · cases hParse
        · cases hc : collidesWithExisting existingNames cand.raw with
          | false => rfl
          | true  => exact absurd hc hNotCol

/-- Every accepted `HoistCandidatePlan` strictly decreases BOTH `DedupeIR` DAG nodes AND CST
    syntax nodes, implying `SyntaxPatch.ChangeSetMonotonicity` for any non-increasing finding count.
    Enforces: INV-TEMP-06 -/
theorem hoistCandidatePlan_strict_shrink (plan : HoistCandidatePlan)
    (findings : FiniteCount) :
    plan.after.dagNodes.val < plan.before.dagNodes.val ∧
    plan.after.cstNodes.val < plan.before.cstNodes.val ∧
    ChangeSetMonotonicity
      { cstNodes := plan.before.cstNodes, dagNodes := plan.before.dagNodes, doctrineFindings := findings }
      { cstNodes := plan.after.cstNodes, dagNodes := plan.after.dagNodes, doctrineFindings := findings } := by
  rcases plan.strictShrink with ⟨hDag, hCst⟩
  exact ⟨hDag, hCst, Or.inl ⟨hCst, Nat.le_of_lt hDag⟩⟩

/-- Every accepted `HoistCandidatePlan` rewrites at least two clone members.
    Enforces: INV-TEMP-06 -/
theorem hoistCandidatePlan_members_ge_two (plan : HoistCandidatePlan) :
    2 ≤ plan.memberEdits.length :=
  plan.memberCountGeTwo

/-- Every pair of distinct clusters returned by `selectNonOverlappingClusters` has strictly
    disjoint declaration member names.
    Enforces: INV-TEMP-06 -/
theorem selectNonOverlappingClusters_members_disjoint (clusters : List HoistSourceCluster) :
    (selectNonOverlappingClusters clusters).val.Pairwise
      (fun a b => listsDisjoint a.memberNames b.memberNames) :=
  (selectNonOverlappingClusters clusters).property

end AspergillusV2.Temper.Hoist
