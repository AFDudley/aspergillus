import Tests.E2eSupport
import AspergillusV2Shell.TemperTranslateValidate

/-! Per-domain E2E tests for `AspergillusV2Shell.TemperTranslateValidate`. -/

namespace Tests.TemperTvE2E

open Tests.E2eSupport Lean AspergillusV2.Types.Values
open AspergillusV2Shell.TemperOps AspergillusV2Shell.TemperTranslateValidate

private def elabSrc (env : Environment) (file src : String) : IO Environment := do
  let .ok sb := SourceBytes.parse src.toUTF8
    | throw (.userError s!"invalid UTF-8 in {file}")
  let res ← elaborateCandidate env file sb (collectInfoTrees := false)
  match res.status with
  | .accepted => pure res.postEnv
  | .rejected =>
    let errs := String.intercalate "; " (res.errors.map (·.raw))
    throw (.userError s!"elaboration failed for {file}: {errs}")

private def colorSrc : String :=
  "namespace TvStruct\ninductive Color | red | green | blue\nend TvStruct\n"

private def origSrc : String :=
  "namespace TvStruct\n" ++
  "def tag : Color → Nat | .red => 0 | .green => 1 | .blue => 2\n" ++
  "def score (c : Color) : Nat := match tag c with | 0 => 10 | 1 => 20 | _ => 30\n" ++
  "def trap : Color → Nat | .red => 10 | .green => 20 | .blue => 30\nend TvStruct\n"

private def candSrc : String :=
  "namespace TvStruct\n" ++
  "def score : Color → Nat | .red => 10 | .green => 20 | .blue => 30\n" ++
  "def trap : Color → Nat | .red => 10 | .green => 20 | .blue => 99\nend TvStruct\n"

def jobs (ctx : E2eCtx) : List (String × IO (Except String Unit)) :=
  [("tv-structural / verifyExtensionalEquiv proves cases-requiring enum equiv and refuses trap",
    try
      let baseEnv ← ctx.searchPathMutex.atomically do
        let sp := [(← findSysroot) / "lib" / "lean"]
        match ← preloadEnvWithParsers sp #[{ module := `Init }] with
        | .ok env => pure env
        | .error e => throw (.userError e)
      let typeEnv ← elabSrc baseEnv "TvColor.lean" colorSrc
      let origEnv ← elabSrc typeEnv "TvOrig.lean" origSrc
      let candEnv ← elabSrc typeEnv "TvCand.lean" candSrc
      match ← verifyExtensionalEquiv origEnv candEnv `TvStruct.trap `TvStruct.trap with
      | .refused _ => pure ()
      | .proved => return .error "expected .refused for TvStruct.trap, got .proved"
      match ← verifyExtensionalEquiv origEnv candEnv `TvStruct.score `TvStruct.score with
      | .proved => return .ok ()
      | .refused d => return .error s!"expected .proved for TvStruct.score, got: {d.raw}"
    catch e =>
      return .error s!"{e}")]

end Tests.TemperTvE2E
