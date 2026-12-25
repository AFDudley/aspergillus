import Lean
import Tests.E2eSupport
import AspergillusV2.Certificate

/-! Per-domain E2E tests for FCA Bundle InfoTree projection co-rewrite. -/

namespace Tests.TemperBundleE2E

open Lean Tests.E2eSupport
open AspergillusV2.KernelEnv (envConstMap)
open AspergillusV2.Certificate (collectNonStandardAxiomsFromSeeds)

private def proseCodecFixture : String :=
r##"namespace FixtureDomain.ProseCodec

inductive SurfaceTok | tall | runs deriving Repr, BEq, DecidableEq
inductive RelTag | hasAttr | performs deriving Repr, BEq, DecidableEq
inductive AdjGrade | pos | comp deriving Repr, BEq, DecidableEq
inductive VerbVoice | active | passive deriving Repr, BEq, DecidableEq

structure AdjEntry where
  surface : SurfaceTok
  rel     : RelTag
  grade   : AdjGrade
  deriving Repr, BEq

structure VerbEntry where
  surface : SurfaceTok
  rel     : RelTag
  voice   : VerbVoice
  deriving Repr, BEq

def findBy {α β : Type} [BEq β] (proj : α → β) (key : β) : List α → Option α
  | [] => none
  | x :: xs => if proj x == key then some x else findBy proj key xs

def lookupAdj (xs : List AdjEntry) (tok : SurfaceTok) : Option AdjEntry :=
  findBy AdjEntry.surface tok xs

def lookupVerb (xs : List VerbEntry) (tag : RelTag) : Option VerbEntry :=
  findBy VerbEntry.rel tag xs

open AdjEntry in
def adjMatchesBare (e : AdjEntry) (tok : SurfaceTok) : Bool :=
  surface e == tok

def adjSurfaceDot (e : AdjEntry) : SurfaceTok :=
  e.surface

theorem adjSurface_eq_dot (e : AdjEntry) : AdjEntry.surface e = adjSurfaceDot e := rfl

end FixtureDomain.ProseCodec
"##

private def axiomTrapSnippet : String :=
r##"axiom fakeBundleAx (e : VerbEntry) : e.rel = e.rel
theorem verbRel_via_ax (e : VerbEntry) : e.rel = e.rel := fakeBundleAx e
end FixtureDomain.ProseCodec"##

private def checkTemperJson (label raw : String) (exitCode : UInt32) : Except String Unit := do
  if exitCode != 0 then throw s!"{label}: temper exited {exitCode}\n{raw}"
  let j ← Json.parse raw.trimAscii.toString
  if (j.getObjValAs? Bool "ok").toOption != some true ||
     (j.getObjValAs? String "certVerdict").toOption != some "unchangedExact" then
    throw s!"{label}: expected ok=true & unchangedExact\n{raw}"
  if let .ok arr := j.getObjValAs? (Array String) "diagnostics" then
    if arr.toList.any (hasSub · "bundle:") then
      throw s!"{label}: unexpected bundle diagnostics\n{raw}"

private def checkOleanAxioms (ctx : E2eCtx) (libDir : System.FilePath) (modName : Name)
    (checkCoreClosure replayMod : Bool) : IO (Std.HashMap Name ConstantInfo) := do
  ctx.searchPathMutex.atomically do
    searchPathRef.set [libDir, (← findSysroot) / "lib" / "lean"]
    let env ← importModules #[{ module := modName }] {} (loadExts := false)
    let some md := env.getModuleIdx? modName >>= (env.header.moduleData[·]?)
      | throw (.userError s!"missing module data for {modName}")
    let modConsts : Std.HashMap Name ConstantInfo :=
      .ofList (md.constNames.zip md.constants).toList
    if replayMod then
      let baseEnv ← importModules md.imports {} (loadExts := false)
      let _ ← Kernel.Environment.replay modConsts baseEnv.toKernelEnv
    let seeds :=
      if checkCoreClosure then
        (env.header.moduleNames.zip env.header.moduleData).foldl (init := []) fun acc (mn, d) =>
          if mn == `Main || mn.getRoot == `AspergillusV2 || mn.getRoot == `AspergillusV2Shell then
            d.constNames.toList ++ acc
          else acc
      else md.constNames.toList
    let bad := (collectNonStandardAxiomsFromSeeds (envConstMap env) seeds).filter fun ax =>
      !checkCoreClosure || ax.getRoot != `Lake
    if !bad.isEmpty then
      throw (.userError s!"INV-LOGIC-01 violation in {modName}: {repr bad}")
    pure modConsts

private def verifyPostTemperDecls (modConsts : Std.HashMap Name ConstantInfo) :
    Except String Unit := do
  let m := `FixtureDomain.ProseCodec
  for nm in [`lookupAdj, `lookupVerb, `adjMatchesBare, `adjSurfaceDot] do
    match modConsts[m ++ nm]? with
    | some (.defnInfo _) => pure ()
    | _ => throw s!"missing post-temper def {m ++ nm}"
  match modConsts[m ++ `adjSurface_eq_dot]? with
  | some (.thmInfo tv) =>
    let used := tv.type.getUsedConstantsAsSet
    if !used.contains (m ++ `AdjEntry) || !used.contains (m ++ `adjSurfaceDot) then
      throw "post-temper adjSurface_eq_dot statement altered"
  | _ => throw "missing post-temper theorem adjSurface_eq_dot"
  if modConsts.contains (m ++ .mkStr2 "AdjEntry" "surface") ||
     modConsts.contains (m ++ .mkStr2 "VerbEntry" "rel") then
    throw "lifted child projections were not removed by extends"

private def runBundleProjE2E (ctx : E2eCtx) : IO (Except String Unit) := do
  let dir := ctx.scratch / s!"temper-bundle-proj-{← IO.monoNanosNow}"
  let relFile := "FixtureDomain/ProseCodec.lean"
  let runTemper := ctx.ops.runCmd ctx.bin #["--json", "temper", dir.toString] "." ctx.lakeEnv
  let coreLib :=
    match ctx.bin.parent >>= System.FilePath.parent with
    | some buildDir => buildDir / "lib" / "lean"
    | none => System.FilePath.mk ".lake/build/lib/lean"
  try
    let _ ← checkOleanAxioms ctx coreLib `Main true false
    freshCopy ctx.template dir
    writeRelFile dir.toString relFile proseCodecFixture
    prependRelFile dir.toString "FixtureDomain.lean" "import FixtureDomain.ProseCodec\n"
    mustSucceed "baseline build" (← runIn ctx.ops dir "lake" #["build"] ctx.lakeEnv)
    IO.ofExcept ((← runCheck ctx dir).bind expectClean)
    let r1 ← runTemper
    IO.ofExcept (checkTemperJson "run1" r1.stdout r1.exitCode)
    let after ← IO.FS.readFile (dir / relFile)
    if !hasSub after "structure AdjEntry extends " ||
       !hasSub after "structure VerbEntry extends " then
      return .error s!"expected extends on AdjEntry and VerbEntry:\n{after}"
    if !hasSub after "e.surface" then
      return .error s!"dot-notation e.surface was altered:\n{after}"
    if hasSub after "AdjEntry.surface" || hasSub after "VerbEntry.rel" then
      return .error s!"explicit lifted projections remained:\n{after}"
    mustSucceed "post-temper build" (← runIn ctx.ops dir "lake" #["build"] ctx.lakeEnv)
    IO.ofExcept ((← runCheck ctx dir).bind expectClean)
    let postLib := dir / ".lake" / "build" / "lib" / "lean"
    let modConsts ← checkOleanAxioms ctx postLib `FixtureDomain.ProseCodec false true
    IO.ofExcept (verifyPostTemperDecls modConsts)
    let r2 ← runTemper
    IO.ofExcept (checkTemperJson "run2" r2.stdout r2.exitCode)
    if (← IO.FS.readFile (dir / relFile)) != after then
      return .error "Run 2 was not byte-identical"
    let mutated := after.replace "end FixtureDomain.ProseCodec" axiomTrapSnippet
    writeRelFile dir.toString relFile mutated
    mustSucceed "axiom-trap build" (← runIn ctx.ops dir "lake" #["build"] ctx.lakeEnv)
    let vAx ← IO.ofExcept (← runCheck ctx dir)
    if vAx.exitCode == 0 || vAx.ok || vAx.tags.length != 1 || !hasSub vAx.raw "fakeBundleAx" then
      return .error s!"admitted-axiom trap not refused: tags={vAx.tags}\n{vAx.raw}"
    return .ok ()
  catch e =>
    return .error s!"{e}"
  finally
    let _ ← (IO.FS.removeDirAll dir).toBaseIO

def jobs (ctx : E2eCtx) : List (String × IO (Except String Unit)) :=
  [("temper-bundle-proj / InfoTree co-rewrite of lifted Child.field projections & idempotence",
    runBundleProjE2E ctx)]

end Tests.TemperBundleE2E
