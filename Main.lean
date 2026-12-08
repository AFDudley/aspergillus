import Lean.Data.Json
import AspergillusV2.Types.Values
import AspergillusV2.Types.Domain
import AspergillusV2.TypeDoctrine
import AspergillusV2Shell.Doctrine

/-!
  Standalone `aspergillus` v2 CLI entrypoint (`Main.lean`).
  Usage:
    `aspergillus [--json] check [REPO_PATH]`
    `aspergillus --help`
-/

open Lean (Json)
open AspergillusV2.Types.Values
open AspergillusV2.Types.Domain
open AspergillusV2.TypeDoctrine
open AspergillusV2Shell.Doctrine

private inductive OutputMode where
  | text
  | json
  deriving Repr, BEq

private inductive CliAction where
  | help
  | check (repoPath : String) (mode : OutputMode)
  deriving Repr, BEq

private def parseCliArgs (args : List String) : Except String CliAction :=
  let rec go (mode : OutputMode) (rest : List String) : Except String CliAction :=
    match rest with
    | [] => .ok .help
    | ["-h"] | ["--help"] | ["help"] => .ok .help
    | "--json" :: more => go .json more
    | ["check"] => .ok (.check "." mode)
    | ["check", "--json"] => .ok (.check "." .json)
    | ["check", "--json", path] => .ok (.check path .json)
    | ["check", path, "--json"] => .ok (.check path .json)
    | ["check", path] => .ok (.check path mode)
    | bad => .error s!"unrecognized arguments: {String.intercalate " " bad}"
  go .text args

private def dedupTagCodes (viols : List ViolationKind) : List String :=
  (viols.foldl (init := (({} : Std.HashSet String), ([] : List String))) fun (seen, acc) v =>
    let c := v.tag.code
    if seen.contains c then (seen, acc) else (seen.insert c, c :: acc)).2.reverse

private def renderViolationJson (v : ViolationKind) : Json :=
  Json.mkObj [
    ("tag", Json.str v.tag.code),
    ("target", Json.str v.target.raw),
    ("detail", Json.str v.detail.raw)
  ]

private def renderPackageName : PackageName → String
  | .unnamed => ""
  | .named n => n.raw

private def helpText : String :=
  String.intercalate "\n" [
    "aspergillus v2 — pure Lean 4.35.0 doctrine checker",
    "",
    "Usage:",
    "  aspergillus [--json] check [REPO_PATH]",
    "  aspergillus --help"
  ]

def main (args : List String) : IO UInt32 := do
  match parseCliArgs args with
  | .error e =>
    IO.eprintln s!"error: {e}\n{helpText}"
    return 2
  | .ok .help =>
    IO.println helpText
    return 0
  | .ok (.check repoPath mode) =>
    let canonicalPath ←
      try
        let rp ← IO.FS.realPath (System.FilePath.mk repoPath)
        pure (Except.ok rp.toString)
      catch e =>
        pure (Except.error s!"cannot resolve repository path '{repoPath}': {e}")
    match canonicalPath with
    | .error errMsg =>
      match mode with
      | .json =>
        let payload := Json.mkObj [
          ("ok", Json.bool false),
          ("violationTags", Json.arr #[]),
          ("error", Json.str errMsg)
        ]
        IO.println payload.compress
      | .text =>
        IO.eprintln s!"error: {errMsg}"
      return 1
    | .ok absPath =>
      match NonEmptyText.parse absPath with
      | .error e =>
        IO.eprintln s!"error: {e}"
        return 1
      | .ok pathNE =>
        let repo : TargetRepo := { path := pathNE }
        match ← (runDoctrineCheck.run repo).run with
        | .error ref =>
          match mode with
          | .json =>
            let payload := Json.mkObj [
              ("ok", Json.bool false),
              ("violationTags", Json.arr #[]),
              ("error", Json.str ref.reason.raw),
              ("remedy", Json.str ref.remedy.raw)
            ]
            IO.println payload.compress
          | .text =>
            IO.eprintln ref.render
          return 1
        | .ok (.violations items) =>
          let tags := dedupTagCodes items
          match mode with
          | .json =>
            let payload := Json.mkObj [
              ("ok", Json.bool false),
              ("violationTags", Json.arr (tags.map Json.str).toArray),
              ("violations", Json.arr (items.map renderViolationJson).toArray)
            ]
            IO.println payload.compress
          | .text =>
            IO.eprintln s!"TypeDoctrine found {items.length} violation(s):"
            for v in items do
              IO.eprintln s!"  - {v.render}"
          return 1
        | .ok (.clean summary) =>
          match mode with
          | .json =>
            let payload := Json.mkObj [
              ("ok", Json.bool true),
              ("packageName", Json.str (renderPackageName summary.packageName)),
              ("checkedDecls", Json.num summary.checkedDecls),
              ("checkedTheorems", Json.num summary.checkedTheorems),
              ("violationTags", Json.arr #[]),
              ("violations", Json.arr #[])
            ]
            IO.println payload.compress
          | .text =>
            IO.println s!"clean: {renderPackageName summary.packageName} ({summary.checkedDecls} decls, {summary.checkedTheorems} theorems)"
          return 0
