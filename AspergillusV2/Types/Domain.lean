import AspergillusV2.Types.Values
import AspergillusV2.WorkspaceLayout

/-!
  Core closed domain types (`AspergillusV2.Types.Domain`).
  Zero raw primitives in any `structure` or `inductive` field.
-/

namespace AspergillusV2.Types.Domain

open AspergillusV2.Types.Values
open AspergillusV2.WorkspaceLayout

/-- Closed enumeration of external host tools invoked by `AspergillusV2Shell.ExternalTool`. -/
inductive ExternalTool where
  | git
  | lake
  | pantograph
  | aspergillusSelf
  deriving Repr, BEq, DecidableEq

/-- Validated repository root path and workspace scope policy. -/
structure TargetRepo where
  path           : NonEmptyText
  pkgScope       : PackageScope := .repoRoot
  replayExternal : ExternalReplayPolicy := .localOnly
  deriving Repr, BEq, DecidableEq

/-- Closed refusal payload for shell-boundary and CLI failures. -/
structure Refusal where
  reason : NonEmptyText
  remedy : NonEmptyText
  deriving Repr, BEq, DecidableEq

namespace Refusal

def render (r : Refusal) : String :=
  s!"refused: {r.reason.raw}\nremedy: {r.remedy.raw}"

end Refusal

/-- Single authoritative `Refusal` constructor shared across shell adapters. -/
def mkRefusal (tag msg : String) (remedy : NonEmptyText) (h : tag ≠ "" := by decide) : Refusal :=
  let reason :=
    match NonEmptyText.parse msg with
    | .ok t => t
    | .error _ => NonEmptyText.prependLiteral tag msg h
  { reason := reason, remedy := remedy }

/-- Closed optional package or target name (replaces `Option String` in pure records). -/
inductive PackageName where
  | unnamed
  | named (value : NonEmptyText)
  deriving Repr, BEq, DecidableEq

namespace PackageName

def rawOrEmpty : PackageName → String
  | .unnamed => ""
  | .named n => n.raw

end PackageName

/-- Closed filesystem entry classification via `symlinkMetadata` (returns `.absent` strictly on ENOENT,
    never swallowing `EACCES` or broken symlinks like `System.FilePath.pathExists`). -/
inductive FileProbe where
  | absent
  | regularFile
  | directory
  | symlink
  | other
  deriving Repr, BEq, DecidableEq

namespace FileProbe

def describe : FileProbe → String
  | .absent      => "absent"
  | .regularFile => "regular file"
  | .directory   => "directory"
  | .symlink     => "symlink"
  | .other       => "special file"

end FileProbe

/-- Verified 1-to-1 `/-- Concept: ... -/` docstring binding extracted from `Lean.Environment`. -/
structure ConceptBinding where
  declName : NonEmptyText
  sentence : NonEmptyText
  deriving Repr, BEq, DecidableEq

end AspergillusV2.Types.Domain
