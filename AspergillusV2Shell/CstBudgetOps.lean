import Lean
import AspergillusV2.Types.Values
import AspergillusV2.Types.Values.Count
import AspergillusV2.Types.Domain
import AspergillusV2.CstBudget

/-!
  `ExternalTool`-free Lean 4 CST commit-budget shell adapter (`AspergillusV2Shell.CstBudgetOps`).

  - Deliberately imports ZERO `AspergillusV2Shell.ExternalTool` / `AspergillusV2Shell.Store` /
    `AspergillusV2Shell.TemperOps` modules and spawns ZERO subprocesses so downstream shells
    (such as `exophial5`) can invoke `measureCstBudgetInMemory` directly in-process over
    SHA-1-verified git blobs without pulling another `ExternalTool` into their shell closure
    (`INV-ARCH-10`).
  - Fail-closed on invalid UTF-8, header/command syntax errors, missing syntax nodes, parser
    stalls, and directory I/O errors; zero `pathExists`, zero `partial`, zero `unsafe`, zero
    `sorry`, zero `!`/`getD`/`panic*`.
-/

namespace AspergillusV2Shell.CstBudgetOps

open Lean
open AspergillusV2.Types.Values
open AspergillusV2.Types.Domain
open AspergillusV2.CstBudget

private def probePathLocal (p : System.FilePath) : IO (Except String FileProbe) := do
  match ← p.symlinkMetadata.toBaseIO with
  | .error (.noFileOrDirectory ..) => return .ok .absent
  | .error e => return .error s!"cannot stat '{p}': {e}"
  | .ok md =>
    return .ok <| match md.type with
      | .file    => .regularFile
      | .dir     => .directory
      | .symlink => .symlink
      | .other   => .other

private def ensureReadableDir (label : String) (dir : System.FilePath) :
    IO (Except String Unit) := do
  match ← dir.metadata.toBaseIO with
  | .error e => return .error s!"cannot access {label} '{dir}': {e}"
  | .ok md =>
    if md.type == .dir then return .ok ()
    else return .error s!"{label} '{dir}' is not a directory"

/-- Parse one `.lean` source buffer using a preloaded `Lean` parser `Environment` (typically
    loaded with `loadExts := true` over `#[{ module := `Lean }]`) into normalized `CstNodeTag`s,
    failing closed on invalid UTF-8 or any syntax error. -/
def parseSourceCstTags (parserEnv : Lean.Environment) (fileName : String) (src : SourceBytes) :
    IO (Except String (List CstNodeTag)) := do
  let some srcStr := String.fromUTF8? src.raw
    | return .error s!"file '{fileName}' is not valid UTF-8"
  if src.raw.isEmpty then
    return .ok []
  let inputCtx := Lean.Parser.mkInputContext srcStr fileName
  let (hdr, initSt, hdrMsgs) ←
    match ← (Lean.Parser.parseHeader inputCtx).toBaseIO with
    | .ok r => pure r
    | .error e => return .error s!"header parse failed on '{fileName}': {e}"
  if hdrMsgs.hasErrors || hdr.raw.hasMissing then
    let errs ← hdrMsgs.toList.filterMapM fun msg =>
      if msg.severity == .error then do pure (some (← msg.toString)) else pure none
    let detail := if errs.isEmpty then "missing syntax in header" else String.intercalate "; " errs
    return .error s!"header parse error in '{fileName}': {detail}"
  match parseCommandsCstTagsPure parserEnv inputCtx src.raw.size initSt with
  | .error e => return .error s!"{fileName}: {e}"
  | .ok cmdTags => return .ok (flattenCstTags hdr.raw ++ cmdTags)

/-- Measure added CST nodes across in-memory `(path, baseSource, headSource)` pairs using a
    caller-supplied parser `Environment` (`loadExts := true` over `#[{ module := `Lean }]`).
    Fails closed on any UTF-8 or Lean syntax parse error. -/
def measureCstBudgetInMemory (parserEnv : Lean.Environment) (diffs : List CstSourceDiff)
    (cap : FiniteCount := defaultMaxAddedCstNodesCount) :
    IO (Except String CstBudgetVerdict) := do
  let mut fileDiffsRev : List CstFileDiff := []
  for d in diffs do
    let baseTags ←
      match ← parseSourceCstTags parserEnv s!"base:{d.path.raw}" d.baseSource with
      | .ok ts => pure ts
      | .error e => return .error e
    let headTags ←
      match ← parseSourceCstTags parserEnv d.path.raw d.headSource with
      | .ok ts => pure ts
      | .error e => return .error e
    fileDiffsRev := { path := d.path, baseTags := baseTags, headTags := headTags } :: fileDiffsRev
  return .ok (checkAddedCstNodesCap fileDiffsRev.reverse cap)

private def collectLeanFilesRec (rem : Nat) (dir : System.FilePath) (relPrefix : String)
    (acc : Std.HashMap String System.FilePath) :
    IO (Except String (Std.HashMap String System.FilePath)) := do
  match rem with
  | 0 =>
    return .error s!"directory scan exceeded maximum depth (64) at '{dir}'"
  | rem' + 1 =>
    let entries ←
      match ← dir.readDir.toBaseIO with
      | .ok es => pure es
      | .error e => return .error s!"failed reading directory '{dir}': {e}"
    let mut cur := acc
    for entry in entries do
      let name := entry.fileName
      let child := dir / name
      let rel := if relPrefix.isEmpty then name else s!"{relPrefix}/{name}"
      match ← probePathLocal child with
      | .error e => return .error e
      | .ok .absent => pure ()
      | .ok .symlink =>
        if name != ".git" && name != ".lake" && name != ".exophial" then
          return .error s!"symlink is forbidden in CST budget scan: '{child}'"
      | .ok .directory =>
        if name != ".git" && name != ".lake" && name != ".exophial" then
          match ← collectLeanFilesRec rem' child rel cur with
          | .ok next => cur := next
          | .error e => return .error e
      | .ok .regularFile =>
        if name.endsWith ".lean" then
          cur := cur.insert rel child
      | .ok .other =>
        if name.endsWith ".lean" then
          return .error s!"expected regular file for '{child}', found special file"
    return .ok cur

private def readOptionalSourceBytes (path? : Option System.FilePath) :
    IO (Except String SourceBytes) := do
  match path? with
  | none => return .ok SourceBytes.empty
  | some fp =>
    match ← (IO.FS.readBinFile fp).toBaseIO with
    | .error e => return .error s!"failed reading '{fp}': {e}"
    | .ok bs =>
      match SourceBytes.parse bs with
      | .ok sb => return .ok sb
      | .error e => return .error s!"'{fp}': {e}"

/-- Compare all `.lean` files between `baseDir` and `targetDir` (skipping dot-directories such
    as `.git` and `.lake` and skipping byte-identical unchanged files), parsing every modified or
    added `.lean` file with `parserEnv` and enforcing `cap`. -/
def measureCstBudgetDirs (parserEnv : Lean.Environment) (baseDir targetDir : System.FilePath)
    (cap : FiniteCount := defaultMaxAddedCstNodesCount) :
    IO (Except String CstBudgetVerdict) := do
  if let .error e ← ensureReadableDir "base directory" baseDir then
    return .error e
  if let .error e ← ensureReadableDir "target directory" targetDir then
    return .error e
  let baseFiles ←
    match ← collectLeanFilesRec 64 baseDir "" {} with
    | .ok m => pure m
    | .error e => return .error e
  let targetFiles ←
    match ← collectLeanFilesRec 64 targetDir "" {} with
    | .ok m => pure m
    | .error e => return .error e
  let mut allKeysSet : Std.HashSet String := {}
  for (k, _) in baseFiles.toList do
    allKeysSet := allKeysSet.insert k
  for (k, _) in targetFiles.toList do
    allKeysSet := allKeysSet.insert k
  let sortedKeys := allKeysSet.toList.mergeSort (· ≤ ·)
  let mut changedRev : List CstSourceDiff := []
  for rel in sortedKeys do
    let baseSrc ←
      match ← readOptionalSourceBytes baseFiles[rel]? with
      | .ok sb => pure sb
      | .error e => return .error e
    let headSrc ←
      match ← readOptionalSourceBytes targetFiles[rel]? with
      | .ok sb => pure sb
      | .error e => return .error e
    if baseSrc.raw != headSrc.raw then
      match NonEmptyText.parse rel with
      | .error e => return .error s!"invalid relative path '{rel}': {e}"
      | .ok pathNe =>
        changedRev := {
          path       := pathNe
          baseSource := baseSrc
          headSource := headSrc
        } :: changedRev
  measureCstBudgetInMemory parserEnv changedRev.reverse cap

end AspergillusV2Shell.CstBudgetOps
