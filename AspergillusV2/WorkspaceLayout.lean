import AspergillusV2.Types.Values

/-!
  Pure workspace layout, `subtrees.tsv` parser, scoped Lean file filtering, and
  manifest dependency trust classification (`AspergillusV2.WorkspaceLayout`).
-/

namespace AspergillusV2.WorkspaceLayout

open AspergillusV2.Types.Values

inductive PackageScope where
  | repoRoot
  | subDir (rel : NonEmptyText)
  deriving Repr, BEq, DecidableEq

def parsePackageSubDir (raw : String) : Except String PackageScope :=
  let t := raw.trimAscii.toString
  if t.isEmpty then .error "package subdir must be non-empty"
  else if t.startsWith "/" then .error "package subdir must be relative"
  else if t.contains '\\' then .error "package subdir must not contain '\\'"
  else
    let segs := (t.splitOn "/").filter fun s => !s.isEmpty && s != "."
    if segs.isEmpty then .ok .repoRoot
    else
      let norm := String.intercalate "/" segs
      if (norm.splitOn "/").any (· == "..") then .error "package subdir must not contain '..'"
      else (NonEmptyText.parse norm).map .subDir

theorem parsePackageSubDir_no_parent_escape (raw : String) (ne : NonEmptyText)
    (h : parsePackageSubDir raw = .ok (.subDir ne)) :
    ".." ∉ ne.raw.splitOn "/" := by
  unfold parsePackageSubDir at h
  dsimp only at h
  split at h <;> try cases h
  split at h <;> try cases h
  split at h <;> try cases h
  split at h <;> try cases h
  split at h
  · cases h
  · rename_i hno
    unfold NonEmptyText.parse at h
    split at h <;> cases h
    simpa using hno

inductive ExternalReplayPolicy where
  | localOnly
  | replayCached
  deriving Repr, BEq, DecidableEq

structure SubtreeEntry where
  prefixDir : NonEmptyText
  deriving Repr, BEq, DecidableEq

def parseSubtreeTsv (txt : String) : List SubtreeEntry :=
  let parsed := (txt.splitOn "\n").filterMap fun line =>
    let trimmed := (match line.splitOn "#" with | c :: _ => c | [] => "").trimAscii.toString
    if trimmed.isEmpty then none
    else
      let col1 := (trimmed.takeWhile fun c => c != ' ' && c != '\t').toString
      let rawSegs := col1.splitOn "/"
      if rawSegs.any fun s => s == ".." || s.contains '\\' then none
      else
        let segs := rawSegs.filter fun s => !s.isEmpty && s != "."
        if segs.isEmpty then none
        else match NonEmptyText.parse (String.intercalate "/" segs) with
          | .ok ne => some ⟨ne⟩
          | .error _ => none
  (parsed.foldl (init := []) fun acc e => if acc.contains e then acc else e :: acc).reverse

def isUnderPrefix (pfx rel : String) : Bool :=
  rel == pfx || rel.startsWith (pfx ++ "/")

def filterScopedLeanFiles (scope : PackageScope) (subtrees : List SubtreeEntry)
    (repoRelFiles : List String) : List String :=
  match scope with
  | .repoRoot =>
    repoRelFiles.filter fun rel => !(subtrees.any fun s => isUnderPrefix s.prefixDir.raw rel)
  | .subDir sub =>
    let subPfx := sub.raw ++ "/"
    let nestedSubtrees := subtrees.filter fun s => s.prefixDir.raw.startsWith subPfx
    repoRelFiles.filterMap fun rel =>
      if rel.startsWith subPfx && !(nestedSubtrees.any fun s => isUnderPrefix s.prefixDir.raw rel) then
        some (rel.drop subPfx.length).toString
      else none

theorem filterScopedLeanFiles_repoRoot_excludes_subtrees
    (subtrees : List SubtreeEntry) (files : List String) (rel : String) (s : SubtreeEntry)
    (hrel : rel ∈ filterScopedLeanFiles .repoRoot subtrees files) (hs : s ∈ subtrees) :
    isUnderPrefix s.prefixDir.raw rel = false := by
  simp only [filterScopedLeanFiles, List.mem_filter, Bool.not_eq_true', List.any_eq_false] at hrel
  exact Bool.eq_false_iff.mpr (hrel.2 s hs)

inductive DepTrustClass where
  | localWorkspace
  | pinnedExternalReadOnly
  deriving Repr, BEq, DecidableEq

inductive ModuleProvenance where
  | sysroot
  | localWorkspace
  | pinnedExternalReadOnly
  deriving Repr, BEq, DecidableEq

def isHexSha40 (s : String) : Bool :=
  s.length == 40 && s.toList.all fun c => ('0' ≤ c && c ≤ '9') || ('a' ≤ c && c ≤ 'f')

/-- Strip Lean `«...»` escape delimiters from a single package-name segment. -/
def unescapePackageSegment (seg : String) : String :=
  if seg.startsWith "«" && seg.endsWith "»" && seg.toList.length ≥ 2 then
    String.ofList ((seg.toList.drop 1).dropLast)
  else seg

/-- Strip Lean `«...»` escape delimiters from each `.`-separated package-name segment, matching
    Lake's unescaped directory naming (`Name.toString (escape := false)`). -/
def normalizePackageName (raw : String) : String :=
  let t := raw.trimAscii.toString
  String.intercalate "." ((t.splitOn ".").map unescapePackageSegment)

def classifyManifestDep (pkgType : String) (isLocalGitUrl : Bool) (rev? : Option String)
    (overrideInNixStore : Bool) : DepTrustClass :=
  if overrideInNixStore then .pinnedExternalReadOnly
  else if pkgType == "git" && !isLocalGitUrl &&
      (match rev? with | some r => isHexSha40 r | none => false) then .pinnedExternalReadOnly
  else .localWorkspace

theorem classifyManifestDep_path_is_local (b : Bool) (rev? : Option String) :
    classifyManifestDep "path" b rev? false = .localWorkspace := by
  simp [classifyManifestDep]

theorem classifyManifestDep_localGit_is_local (rev? : Option String) :
    classifyManifestDep "git" true rev? false = .localWorkspace := by
  simp [classifyManifestDep]

theorem classifyManifestDep_unpinned_is_local :
    classifyManifestDep "git" false none false = .localWorkspace := by
  rfl

end AspergillusV2.WorkspaceLayout
