import Lean
import Tests.E2eSupport

/-! Per-domain E2E tests for FCA Bundle InfoTree projection co-rewrite. -/

namespace Tests.TemperBundleE2E

open Lean Tests.E2eSupport

private def proseCodecFixture : String :=
  "namespace FixtureDomain.ProseCodec\n\n" ++
  "inductive SurfaceTok | tall | runs deriving Repr, BEq, DecidableEq\n" ++
  "inductive RelTag | hasAttr | performs deriving Repr, BEq, DecidableEq\n" ++
  "inductive AdjGrade | pos | comp deriving Repr, BEq, DecidableEq\n" ++
  "inductive VerbVoice | active | passive deriving Repr, BEq, DecidableEq\n\n" ++
  "structure AdjEntry where\n" ++
  "  surface : SurfaceTok\n" ++
  "  rel     : RelTag\n" ++
  "  grade   : AdjGrade\n" ++
  "  deriving Repr, BEq\n\n" ++
  "structure VerbEntry where\n" ++
  "  surface : SurfaceTok\n" ++
  "  rel     : RelTag\n" ++
  "  voice   : VerbVoice\n" ++
  "  deriving Repr, BEq\n\n" ++
  "def findBy {α β : Type} [BEq β] (proj : α → β) (key : β) : List α → Option α\n" ++
  "  | [] => none\n" ++
  "  | x :: xs => if proj x == key then some x else findBy proj key xs\n\n" ++
  "def lookupAdj (xs : List AdjEntry) (tok : SurfaceTok) : Option AdjEntry :=\n" ++
  "  findBy AdjEntry.surface tok xs\n\n" ++
  "def lookupVerb (xs : List VerbEntry) (tag : RelTag) : Option VerbEntry :=\n" ++
  "  findBy VerbEntry.rel tag xs\n\n" ++
  "open AdjEntry in\n" ++
  "def adjMatchesBare (e : AdjEntry) (tok : SurfaceTok) : Bool :=\n" ++
  "  surface e == tok\n\n" ++
  "def adjSurfaceDot (e : AdjEntry) : SurfaceTok :=\n" ++
  "  e.surface\n\n" ++
  "theorem adjSurface_eq_dot (e : AdjEntry) : AdjEntry.surface e = adjSurfaceDot e := rfl\n\n" ++
  "end FixtureDomain.ProseCodec\n"

private def checkTemperJson (label : String) (raw : String) (exitCode : UInt32) :
    Except String Unit := do
  if exitCode != 0 then
    throw s!"{label}: temper exited {exitCode}\n{raw}"
  let j ← match Json.parse raw.trimAscii.toString with
    | .ok j => .ok j
    | .error e => .error s!"{label}: invalid JSON ({e})\n{raw}"
  let ok := match j.getObjValAs? Bool "ok" with | .ok b => b | .error _ => false
  let cert := match j.getObjValAs? String "certVerdict" with | .ok s => s | .error _ => ""
  let diags := match j.getObjValAs? (Array String) "diagnostics" with
    | .ok arr => arr.toList
    | .error _ => []
  if !ok || cert != "unchangedExact" then
    throw s!"{label}: expected ok=true & unchangedExact, got ok={ok} cert={cert}\n{raw}"
  let bundleErrs := diags.filter (hasSub · "bundle:")
  if !bundleErrs.isEmpty then
    throw s!"{label}: unexpected bundle diagnostics: {repr bundleErrs}\n{raw}"

private def runBundleProjE2E (ctx : E2eCtx) : IO (Except String Unit) := do
  let dir := ctx.scratch / s!"temper-bundle-proj-{← IO.monoNanosNow}"
  let relFile := "FixtureDomain/ProseCodec.lean"
  let runTemper := ctx.ops.runCmd ctx.bin #["--json", "temper", dir.toString] "." ctx.lakeEnv
  try
    freshCopy ctx.template dir
    writeRelFile dir.toString relFile proseCodecFixture
    prependRelFile dir.toString "FixtureDomain.lean" "import FixtureDomain.ProseCodec\n"
    mustSucceed "baseline build" (← runIn ctx.ops dir "lake" #["build"] ctx.lakeEnv)
    if let .error e := (← runCheck ctx dir).bind expectClean then
      return .error s!"baseline check failed: {e}"
    let r1 ← runTemper
    if let .error e := checkTemperJson "run1" r1.stdout r1.exitCode then
      return .error e
    let after ← IO.FS.readFile (dir / relFile)
    if !hasSub after "structure AdjEntry extends " ||
       !hasSub after "structure VerbEntry extends " then
      return .error s!"expected extends on AdjEntry and VerbEntry:\n{after}"
    if !hasSub after "e.surface" then
      return .error s!"dot-notation e.surface was altered:\n{after}"
    mustSucceed "post-temper build" (← runIn ctx.ops dir "lake" #["build"] ctx.lakeEnv)
    if let .error e := (← runCheck ctx dir).bind expectClean then
      return .error s!"post-temper check failed: {e}"
    let r2 ← runTemper
    if let .error e := checkTemperJson "run2" r2.stdout r2.exitCode then
      return .error e
    let after2 ← IO.FS.readFile (dir / relFile)
    if after2 != after then
      return .error s!"Run 2 was not byte-identical:\n--- run1 ---\n{after}\n--- run2 ---\n{after2}"
    return .ok ()
  catch e =>
    return .error s!"{e}"
  finally
    let _ ← (IO.FS.removeDirAll dir).toBaseIO

def jobs (ctx : E2eCtx) : List (String × IO (Except String Unit)) :=
  [("temper-bundle-proj / InfoTree co-rewrite of lifted Child.field projections & idempotence",
    runBundleProjE2E ctx)]

end Tests.TemperBundleE2E
