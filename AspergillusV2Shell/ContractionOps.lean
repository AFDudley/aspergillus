import Lean
import AspergillusV2.Types.Values
import AspergillusV2.Contraction
import AspergillusV2.Dedupe.CstClones
import AspergillusV2.ExprCompression
import AspergillusV2.ShellSupport

/-!
  `ExternalTool`-free Lean 4 CST harvesting and verified file contraction shell
  (`AspergillusV2Shell.ContractionOps`).
  - Deliberately imports ZERO `AspergillusV2Shell.ExternalTool` / `AspergillusV2Shell.Store`
    modules and invokes ZERO subprocess / dynamic-library primitives so downstream shells
    (e.g. `exophial5`) can import it directly without tripping `INV-ARCH-10`.
  - Uses Lean 4's built-in `Lean.Parser.parseHeader` + `Lean.Parser.parseCommand` over a safely
    hydrated `Init` parser environment (zero `unsafe`, zero `enableInitializersExecution`, zero
    compiler plugins) to harvest removable/shrinkable CST subtrees into verified `SubtreeAnchor`s
    (`startByte ≤ endByte ≤ bytes.size`, `INV-LIFT-04`).
  - Terminates strictly on the well-founded lexicographic measure `(cur.size, rem.length)`
    justified by `AspergillusV2.Contraction.applySpanEditSource_strictly_shrinks` (zero fuel,
    zero `partial`).
-/

namespace AspergillusV2Shell.ContractionOps

open AspergillusV2.Types.Values
open AspergillusV2.Contraction
open AspergillusV2.ExprCompression
open AspergillusV2.ShellSupport

export AspergillusV2.Contraction (ContractionReport)

/-- Hydrate `Lean.Parser.parserExtension` directly from `.olean` module entries of `env` by
    decoding static `ParserDescr` / `TrailingParserDescr` expressions and compiling them via
    `Lean.Parser.compileParserDescr` (zero `env.evalConst`, zero `unsafe`, works in standalone
    compiled executables without `enableInitializersExecution`). -/
private def hydrateParsers (env : Lean.Environment) : IO Lean.Environment := do
  let mut st := Lean.Parser.parserExtension.getState env
  let mut pending : List (Lean.Name × Lean.Expr) := []
  let ctx : Lean.ImportM.Context := { env, opts := {} }
  for hMod : modIdx in [0:env.header.moduleData.size] do
    let md := env.header.moduleData[modIdx]
    for (nm, ci) in md.constNames.zip md.constants do
      match ci with
      | .defnInfo dv =>
        let isDescr :=
          match dv.type with
          | .const tyNm _ => tyNm == ``Lean.ParserDescr || tyNm == ``Lean.TrailingParserDescr
          | _ => false
        if isDescr then
          pending := (nm, dv.value) :: pending
      | _ => pure ()
  let known := resolveDescrs {} pending.reverse
  for modIdx in [0:env.header.moduleNames.size] do
    let entries := Lean.Parser.parserExtension.ext.getModuleEntries env modIdx
    for e in entries do
      match e with
      | .global oe | .scoped _ oe =>
        match oe with
        | .token tk =>
          st := { st with tokens := st.tokens.insert tk tk }
        | .kind k =>
          st := { st with kinds := st.kinds.insert k }
        | .category catName declName behavior =>
          if !st.categories.contains catName then
            st := { st with categories := st.categories.insert catName { tables := {}, behavior, declName } }
        | .parser catName declName prio =>
          let decoded? : Option (Bool × Lean.ParserDescr) :=
            match env.find? declName, known[declName]? with
            | some (.defnInfo dv), some descr =>
              match dv.type with
              | .const nm _ =>
                if nm == ``Lean.ParserDescr then some (true, descr)
                else if nm == ``Lean.TrailingParserDescr then some (false, descr)
                else none
              | _ => none
            | _, _ => none
          if let some (leading, descr) := decoded? then
            match ← ((Lean.Parser.compileParserDescr st.categories descr).run ctx).toBaseIO with
            | .ok p =>
              match Lean.Parser.addParser st.categories catName declName leading p prio with
              | .ok cats =>
                let tokens := match Lean.Parser.addParserTokens st.tokens p.info with
                  | .ok tks => tks
                  | .error _ => st.tokens
                st := { st with categories := cats, tokens := tokens }
              | .error _ => pure ()
            | .error _ => pure ()
  return Lean.Parser.parserExtension.modifyState env (fun _ => st)

/-- Load an `Init`-hydrated parser environment using `Lean.searchPathRef` (or `LEAN_PATH` /
    `LEAN_SYSROOT` when unset), with an empty plugin array (`#[]`). -/
private def loadParserEnv : IO Lean.Environment := do
  let sp ← Lean.searchPathRef.get
  if sp.isEmpty then
    let mut discovered : Lean.SearchPath := []
    if let some lp ← IO.getEnv "LEAN_PATH" then
      discovered := discovered ++ System.SearchPath.parse lp
    if let some sr ← IO.getEnv "LEAN_SYSROOT" then
      discovered := discovered ++ [System.FilePath.mk sr / "lib" / "lean"]
    if !discovered.isEmpty then
      Lean.searchPathRef.set discovered
  match ← (Lean.importModules #[{ module := `Init }] {}).toBaseIO with
  | .ok env0 => hydrateParsers env0
  | .error _ => Lean.mkEmptyEnvironment

/-- Parse a `.lean` source buffer using `env` + `Lean.Parser.parseHeader` +
    `Lean.Parser.parseCommand` and harvest verified `SubtreeAnchor`s (`INV-LIFT-04`). -/
def harvestSubtreeAnchorsWithEnv (env : Lean.Environment) (filePath : System.FilePath)
    (src : SourceBytes) : IO (Except String (List SubtreeAnchor)) := do
  let some srcStr := String.fromUTF8? src.raw
    | return .error s!"file '{filePath}' is not valid UTF-8"
  let inputCtx := Lean.Parser.mkInputContext srcStr filePath.toString
  let (_, initSt, _) ←
    match ← (Lean.Parser.parseHeader inputCtx).toBaseIO with
    | .ok r => pure r
    | .error e => return .error s!"Lean.Parser.parseHeader failed on '{filePath}': {e}"
  return .ok (harvestSubtreeAnchorsPure env inputCtx src initSt)

/-- Harvest verified `SubtreeAnchor`s from `src` using an `Init`-hydrated Lean parser environment. -/
def harvestSubtreeAnchors (filePath : System.FilePath) (src : SourceBytes) :
    IO (Except String (List SubtreeAnchor)) := do
  let env ← loadParserEnv
  harvestSubtreeAnchorsWithEnv env filePath src

/-- Harvest strictly shrinking deletion `SpanEdit`s sorted in deterministic descending span-length
    order (HDD/Perses largest-subtree-first). -/
def harvestCandidateEditsWithEnv (env : Lean.Environment) (filePath : System.FilePath)
    (src : SourceBytes) : IO (Except String (List SpanEdit)) := do
  match ← harvestSubtreeAnchorsWithEnv env filePath src with
  | .error e => return .error e
  | .ok anchors =>
    let edits := anchors.filterMap fun anchor =>
      if hPos : 0 < anchor.span.len then some (SpanEdit.delete anchor hPos) else none
    return .ok (sortCandidatesDescending edits)

def harvestCandidateEdits (filePath : System.FilePath) (src : SourceBytes) :
    IO (Except String (List SpanEdit)) := do
  let env ← loadParserEnv
  harvestCandidateEditsWithEnv env filePath src

/-- Harvest strictly shrinking deletion `SpanEdit`s ONLY for statically identified dead private
    declarations (zero nested `have`/`let` scanning; returns `[]` immediately when
    `deadPrivateNames` is empty). -/
def harvestDeadPrivateEditsWithEnv (env : Lean.Environment) (fileName : String)
    (deadPrivateNames : Std.HashSet String) (src : SourceBytes) :
    IO (Except String (List SpanEdit)) := do
  if deadPrivateNames.isEmpty then
    return .ok []
  let some srcStr := String.fromUTF8? src.raw
    | return .error s!"file '{fileName}' is not valid UTF-8"
  let inputCtx := Lean.Parser.mkInputContext srcStr fileName
  let (_, initSt, _) ←
    match ← (Lean.Parser.parseHeader inputCtx).toBaseIO with
    | .ok r => pure r
    | .error e => return .error s!"Lean.Parser.parseHeader failed on '{fileName}': {e}"
  let anchors := harvestTargetedAnchorsPure env inputCtx src initSt deadPrivateNames false
  let edits := anchors.filterMap fun anchor =>
    if hPos : 0 < anchor.span.len then some (SpanEdit.delete anchor hPos) else none
  return .ok (sortCandidatesDescending edits)

/-- Harvest strictly shrinking deletion `SpanEdit`s ONLY for statically identified dead private
    declarations and orphaned/modified `have`/`let` bindings (zero live declarations probed). -/
def harvestTargetedCandidateEditsWithEnv (env : Lean.Environment) (fileName : String)
    (deadPrivateNames : Std.HashSet String) (modifiedSpans : List ByteSpan)
    (src : SourceBytes) : IO (Except String (List SpanEdit)) := do
  if deadPrivateNames.isEmpty && modifiedSpans.isEmpty then
    -- Still scan for orphaned `have`/`let` bindings only if the buffer mentions `have ` or `let `.
    match String.fromUTF8? src.raw with
    | none => return .error s!"file '{fileName}' is not valid UTF-8"
    | some s =>
      if !hasPotentialNestedContractionSource s then
        return .ok []
  let some srcStr := String.fromUTF8? src.raw
    | return .error s!"file '{fileName}' is not valid UTF-8"
  let inputCtx := Lean.Parser.mkInputContext srcStr fileName
  let (_, initSt, _) ←
    match ← (Lean.Parser.parseHeader inputCtx).toBaseIO with
    | .ok r => pure r
    | .error e => return .error s!"Lean.Parser.parseHeader failed on '{fileName}': {e}"
  let anchors := harvestTargetedAnchorsPure env inputCtx src initSt deadPrivateNames
  let edits := anchors.filterMap fun anchor =>
    if hPos : 0 < anchor.span.len then some (SpanEdit.delete anchor hPos) else none
  return .ok (sortCandidatesDescending edits)

/-- Well-founded in-memory targeted contraction loop: zero temp files, zero `loadParserEnv`,
    zero `verify` calls when no targeted dead-private or orphaned/modified `have`/`let` exists. -/
private def contractTargetedLoop (env : Lean.Environment) (fileName : String)
    (deadPrivateNames : Std.HashSet String) (modifiedSpans : List ByteSpan)
    (verify : SourceBytes → IO Bool) (initialBytes : ByteOffset) (cur : SourceBytes)
    (rem : List SpanEdit) (accepted rejected : List SpanEdit) :
    IO (Except String (SourceBytes × ContractionReport)) := do
  match rem with
  | [] =>
    return .ok (cur, {
      beforeBytes   := initialBytes
      afterBytes    := ByteOffset.ofProof cur.size cur.valid
      acceptedEdits := accepted.reverse
      rejectedEdits := rejected.reverse
    })
  | edit :: rest =>
    if hInBounds : edit.anchor.span.endByte.val ≤ cur.size then
      let shrunk := applySpanEditSource cur edit hInBounds
      match ← (verify shrunk).toBaseIO with
      | .error err =>
        return .error s!"verification oracle raised IO error on '{fileName}': {err}"
      | .ok true =>
        -- After deleting a declaration/have, re-harvest targeted candidates against `shrunk`.
        -- Shift-sensitive `modifiedSpans` are cleared once an outer span shrinks (dead private
        -- names and orphaned `have`/`let` checks remain exact).
        match ← harvestTargetedCandidateEditsWithEnv env fileName deadPrivateNames [] shrunk with
        | .error e => return .error e
        | .ok fresh =>
          contractTargetedLoop env fileName deadPrivateNames [] verify initialBytes shrunk fresh
            (edit :: accepted) rejected
      | .ok false =>
        contractTargetedLoop env fileName deadPrivateNames modifiedSpans verify initialBytes cur rest
          accepted (edit :: rejected)
    else
      contractTargetedLoop env fileName deadPrivateNames modifiedSpans verify initialBytes cur rest
        accepted (edit :: rejected)
termination_by (cur.size, rem.length)
decreasing_by
  all_goals simp_wf
  · exact Prod.Lex.left _ _ (applySpanEditSource_strictly_shrinks cur edit hInBounds)
  · exact Prod.Lex.right _ (Nat.lt_succ_self rest.length)
  · exact Prod.Lex.right _ (Nat.lt_succ_self rest.length)

/-- Attempt to apply and verify a batch of disjoint `SpanEdit`s in a single `verify` call. -/
private def tryBatchDeleteEdits (curSrc : SourceBytes) (verify : SourceBytes → IO Bool)
    (edits : List SpanEdit) : IO (Option SourceBytes) := do
  match applyBatchDeleteEditsUnchecked curSrc edits with
  | none => return none
  | some batchSrc =>
    match ← (verify batchSrc).toBaseIO with
    | .ok true => return some batchSrc
    | _ => return none

/-- Deterministically contract a Lean source buffer in memory using `env` directly, probing ONLY
    statically dead private declarations and orphaned/modified `have`/`let` statements. Performs
    ZERO `verify` calls on clean buffers. -/
def contractTargetedSourceWith (env : Lean.Environment) (fileName : String)
    (deadPrivateNames : Std.HashSet String) (modifiedSpans : List ByteSpan)
    (verify : SourceBytes → IO Bool) (initSrc : SourceBytes) :
    IO (Except String (SourceBytes × ContractionReport)) := do
  let initCandidates ←
    match ← harvestTargetedCandidateEditsWithEnv env fileName deadPrivateNames modifiedSpans initSrc with
    | .ok cs => pure cs
    | .error e => return .error e
  let initOffset := ByteOffset.ofProof initSrc.size initSrc.valid
  if initCandidates.isEmpty then
    return .ok (initSrc, {
      beforeBytes   := initOffset
      afterBytes    := initOffset
      acceptedEdits := []
      rejectedEdits := []
    })
  -- Fast path: batch top-level dead private deletions and nested `have`/`let` deletions
  -- separately so a single implicit-hyp `have` never defeats batching all dead private decls.
  let topCands := initCandidates.filter fun e =>
    isRemovableTopLevelKind e.anchor.nodeKind.raw.toName
  let nestedCands := initCandidates.filter fun e =>
    !isRemovableTopLevelKind e.anchor.nodeKind.raw.toName
  let mut curSrc := initSrc
  let mut batchAccepted : List SpanEdit := []
  let mut fallbackCands : List SpanEdit := []
  if topCands.length > 1 then
    match ← tryBatchDeleteEdits curSrc verify topCands with
    | some nextSrc =>
      curSrc := nextSrc
      batchAccepted := topCands
    | none =>
      fallbackCands := topCands
  else
    fallbackCands := topCands
  if nestedCands.length > 1 && fallbackCands.isEmpty then
    match ← tryBatchDeleteEdits curSrc verify nestedCands with
    | some nextSrc =>
      curSrc := nextSrc
      batchAccepted := batchAccepted ++ nestedCands
    | none =>
      fallbackCands := nestedCands
  else
    fallbackCands := fallbackCands ++ nestedCands
  if fallbackCands.isEmpty then
    return .ok (curSrc, {
      beforeBytes   := initOffset
      afterBytes    := ByteOffset.ofProof curSrc.size curSrc.valid
      acceptedEdits := batchAccepted
      rejectedEdits := []
    })
  if curSrc.raw != initSrc.raw then
    -- Refresh byte spans after an accepted batch before falling back to sequential contraction.
    match ← harvestTargetedCandidateEditsWithEnv env fileName deadPrivateNames [] curSrc with
    | .ok refreshed =>
      contractTargetedLoop env fileName deadPrivateNames [] verify initOffset curSrc
        refreshed batchAccepted []
    | .error e => return .error e
  else
    contractTargetedLoop env fileName deadPrivateNames modifiedSpans verify initOffset curSrc
      fallbackCands batchAccepted []

private def writeFileBytes (filePath : System.FilePath) (bs : ByteArray) : IO (Except String Unit) := do
  match ← (IO.FS.writeBinFile filePath bs).toBaseIO with
  | .ok () => return .ok ()
  | .error e => return .error s!"failed writing '{filePath}': {e}"

/-- Well-founded HDD/Perses contraction loop over real files on disk:
    - On an accepted shrink (`verify = true`), commits the strictly smaller buffer and re-harvests
      fresh CST byte spans (`cur.size` strictly decreases by `applySpanEditSource_strictly_shrinks`).
    - On a rejected shrink (`verify = false`), restores the previous bytes immediately and advances
      to the next candidate (`rem.length` strictly decreases). -/
private def contractLoop (env : Lean.Environment) (verify : System.FilePath → IO Bool)
    (filePath : System.FilePath) (initialBytes : ByteOffset) (cur : SourceBytes) (rem : List SpanEdit)
    (accepted rejected : List SpanEdit) : IO (Except String ContractionReport) := do
  match rem with
  | [] =>
    return .ok {
      beforeBytes   := initialBytes
      afterBytes    := ByteOffset.ofProof cur.size cur.valid
      acceptedEdits := accepted.reverse
      rejectedEdits := rejected.reverse
    }
  | edit :: rest =>
    if hInBounds : edit.anchor.span.endByte.val ≤ cur.size then
      let shrunk := applySpanEditSource cur edit hInBounds
      match ← writeFileBytes filePath shrunk.raw with
      | .error e => return .error e
      | .ok () =>
        match ← (verify filePath).toBaseIO with
        | .error err =>
          let _ ← writeFileBytes filePath cur.raw
          return .error s!"verification oracle raised IO error on '{filePath}': {err}"
        | .ok true =>
          match ← harvestCandidateEditsWithEnv env filePath shrunk with
          | .error e =>
            let _ ← writeFileBytes filePath cur.raw
            return .error e
          | .ok fresh =>
            contractLoop env verify filePath initialBytes shrunk fresh (edit :: accepted) rejected
        | .ok false =>
          match ← writeFileBytes filePath cur.raw with
          | .error e => return .error e
          | .ok () =>
            contractLoop env verify filePath initialBytes cur rest accepted (edit :: rejected)
    else
      contractLoop env verify filePath initialBytes cur rest accepted (edit :: rejected)
termination_by (cur.size, rem.length)
decreasing_by
  all_goals simp_wf
  · exact Prod.Lex.left _ _ (applySpanEditSource_strictly_shrinks cur edit hInBounds)
  · exact Prod.Lex.right _ (Nat.lt_succ_self rest.length)
  · exact Prod.Lex.right _ (Nat.lt_succ_self rest.length)

/-- Deterministically contract a real `.lean` file in place using `verify` as the soundness oracle.
    Tries harvested CST `SpanEdit`s in descending byte-span order, commits a shrink only when
    `verify` returns `true`, and immediately restores the previous bytes on `false` (or IO error). -/
def contractLeanFileWith (verify : System.FilePath → IO Bool) (filePath : System.FilePath) :
    IO (Except String ContractionReport) := do
  let rawBytes ←
    match ← (IO.FS.readBinFile filePath).toBaseIO with
    | .ok bs => pure bs
    | .error e => return .error s!"failed reading '{filePath}': {e}"
  let initSrc ←
    match SourceBytes.parse rawBytes with
    | .ok sb => pure sb
    | .error e => return .error s!"cannot contract '{filePath}': {e}"
  let env ← loadParserEnv
  let initCandidates ←
    match ← harvestCandidateEditsWithEnv env filePath initSrc with
    | .ok cs => pure cs
    | .error e => return .error e
  let initOffset := ByteOffset.ofProof initSrc.size initSrc.valid
  contractLoop env verify filePath initOffset initSrc initCandidates [] []

/-- Parse a `.lean` source buffer using `env` + `Lean.Parser.parseHeader` +
    `Lean.Parser.parseCommand` and harvest Type-2-normalized `CstBlockEntry` records for
    Engine 5 (`AspergillusV2.Dedupe.CstClones`). -/
def harvestCstBlocksWithEnv (env : Lean.Environment) (filePath : System.FilePath)
    (src : SourceBytes)
    (minTacticNodes : Nat := AspergillusV2.Dedupe.CstClones.defaultMinTacticCstNodes)
    (minFixtureNodes : Nat := AspergillusV2.Dedupe.CstClones.defaultMinFixtureCstNodes) :
    IO (Except String (List AspergillusV2.Dedupe.CstClones.CstBlockEntry)) := do
  let some srcStr := String.fromUTF8? src.raw
    | return .error s!"file '{filePath}' is not valid UTF-8"
  let fpText := NonEmptyText.ofOr "<file>" filePath.toString
  let inputCtx := Lean.Parser.mkInputContext srcStr fpText.raw
  let (_, initSt, _) ←
    match ← (Lean.Parser.parseHeader inputCtx).toBaseIO with
    | .ok r => pure r
    | .error e => return .error s!"Lean.Parser.parseHeader failed on '{filePath}': {e}"
  return .ok (harvestCstBlocksPure env inputCtx fpText src initSt minTacticNodes minFixtureNodes)

/-- Parse a list of real `.lean` files using one shared `Init`-hydrated parser environment and
    produce an Engine 5 `CstCloneReport` (Type-2 tactic-block and fixture-builder clones). -/
def analyzeCstClonesFiles (filePaths : List System.FilePath)
    (minTacticNodes : Nat := AspergillusV2.Dedupe.CstClones.defaultMinTacticCstNodes)
    (minFixtureNodes : Nat := AspergillusV2.Dedupe.CstClones.defaultMinFixtureCstNodes) :
    IO (Except String AspergillusV2.Dedupe.CstClones.CstCloneReport) := do
  let env ← loadParserEnv
  let pathsArr := filePaths.toArray
  if pathsArr.isEmpty then
    return .ok (AspergillusV2.Dedupe.CstClones.analyzeCstClones 0 [])
  let nThreads := Nat.min 8 pathsArr.size
  let nextIdx ← Std.Mutex.new (0 : Nat)
  let outRef ← Std.Mutex.new (Array.replicate pathsArr.size (false, ([] : List AspergillusV2.Dedupe.CstClones.CstBlockEntry)))
  let workerLoop : IO Unit := do
    let rec loop : Nat → IO Unit
      | 0 => pure ()
      | rem + 1 => do
        let idx ← nextIdx.atomically do
          let i ← get
          set (i + 1)
          pure i
        if h : idx < pathsArr.size then
          let fp := pathsArr[idx]
          let item : Bool × List AspergillusV2.Dedupe.CstClones.CstBlockEntry ←
            match ← (IO.FS.readBinFile fp).toBaseIO with
            | .error _ => pure (false, [])
            | .ok rawBytes =>
              match SourceBytes.parse rawBytes with
              | .error _ => pure (false, [])
              | .ok src =>
                match ← harvestCstBlocksWithEnv env fp src minTacticNodes minFixtureNodes with
                | .error _ => pure (false, [])
                | .ok entries => pure (true, entries)
          outRef.atomically do
            let arr ← get
            set (arr.setIfInBounds idx item)
          loop rem
        else
          pure ()
    loop pathsArr.size
  let mut tasks : Array (Task (Except IO.Error Unit)) := #[]
  for _ in List.range nThreads do
    let t ← IO.asTask (prio := .dedicated) workerLoop
    tasks := tasks.push t
  for t in tasks do
    let _ ← IO.wait t
  let results ← outRef.atomically get
  let mut allEntriesRev : List AspergillusV2.Dedupe.CstClones.CstBlockEntry := []
  let mut scanned : Nat := 0
  for (ok, entries) in results do
    if ok then
      scanned := scanned + 1
      allEntriesRev := entries.reverse ++ allEntriesRev
  return .ok (AspergillusV2.Dedupe.CstClones.analyzeCstClones scanned allEntriesRev.reverse)

/-- Load the compiled `.olean` modules listed in `targetModules` from `searchPath` (with an empty
    plugin array `#[]`, zero `ExternalTool` / `IO.Process` calls) and compute their deterministic
    elaborated-`Lean.Expr` complexity and ranked `AbstractionOpportunity` report. -/
def analyzeOleanComplexity (searchPath : Lean.SearchPath) (targetModules : List Lean.Name)
    (minSubtreeNodes : Nat := 4) (maxOpportunities : Nat := 25) :
    IO (Except String ElaborationComplexityReport) := do
  if targetModules.isEmpty then
    return .error "analyzeOleanComplexity: targetModules must be non-empty"
  let prevSearchPath ← Lean.searchPathRef.get
  try
    if !searchPath.isEmpty then
      Lean.searchPathRef.set searchPath
    let imports : Array Lean.Import :=
      (targetModules.map fun m => { module := m : Lean.Import }).toArray
    match ← (Lean.importModules imports {}).toBaseIO with
    | .error err =>
      return .error s!"analyzeOleanComplexity: Lean.importModules failed: {err}"
    | .ok env =>
      return .ok (analyzeEnvironmentComplexity env targetModules minSubtreeNodes maxOpportunities)
  finally
    Lean.searchPathRef.set prevSearchPath

end AspergillusV2Shell.ContractionOps
