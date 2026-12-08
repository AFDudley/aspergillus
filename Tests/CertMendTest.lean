import Lean
import AspergillusV2.Certificate
import AspergillusV2.Mend.Classify
import AspergillusV2.Mend.Graph

/-!
  Real-surface tests for `AspergillusV2.Certificate.compare`, `AspergillusV2.Mend.classify`, and
  `AspergillusV2.Mend.topoOrder`. Diagnostics are verbatim `lean --json` lines captured from real
  Lean v4.35.0 runs (`lean-mend/tests/fixtures/diagnostics/`).
  Run: `lake env lean --run Tests/CertMendTest.lean`.
-/

open Lean AspergillusV2.Types.Values AspergillusV2.Certificate AspergillusV2.Mend

private def check (label : String) (cond : Bool) : IO Unit := do
  if !cond then throw (IO.userError s!"FAIL: {label}")
  IO.println s!"PASS: {label}"

private def txt (s : String) : IO NonEmptyText :=
  match NonEmptyText.parse s with
  | .ok v => pure v
  | .error e => throw (IO.userError s!"FAIL: {e}")

-- ───────────────────────── Certificate.compare ─────────────────────────

private def decl (name mod : String) (kind : DeclKind) (stmt : String) (body : Option String)
    (axs : List String) : IO DeclRecord := do
  let bodyHash ← match body with
    | none => pure OptionalHash.absent
    | some b => OptionalHash.hash <$> txt b
  pure { name := ← txt name, module := ← txt mod, kind, statementHash := ← txt stmt, bodyHash,
         axioms := ← axs.mapM txt }

private def cert (built followed : List String) (ds : List DeclRecord) : IO StatementCertificate := do
  pure { built := ← built.mapM txt, followed := ← followed.mapM txt, decls := ds }

private def judgment (k : CardKind) (subject : String) (a : JudgmentAnswer) : IO Judgment := do
  pure { kind := k, subject := ← txt subject, answer := a }

private def testCompare : IO Unit := do
  let thm ← decl "Foo.thm" "Foo" .theorem_ "s1" none ["propext"]
  let fn ← decl "Foo.fn" "Foo" .defn "s2" (some "b2") []
  let st ← decl "Foo.S" "Foo" .structure_ "s3" none []
  let base ← cert ["Foo"] [] [thm, fn, st]
  check "identical certificates: no findings" (compare AliasMap.empty base base [] == [])
  -- renamed through the alias map
  let thm' ← decl "Foo.thm'" "Foo" .theorem_ "s1" none ["propext"]
  let renamed ← cert ["Foo"] [] [thm', fn, st]
  let m : AliasMap := ⟨[⟨← txt "Foo.thm", ← txt "Foo.thm'"⟩]⟩
  check "rename without alias map: missingDecl"
    (compare AliasMap.empty base renamed [] == [.missingDecl thm])
  check "rename with alias map: clean" (compare m base renamed [] == [])
  -- statement hash changed
  let thmS ← decl "Foo.thm" "Foo" .theorem_ "s1-CHANGED" none ["propext"]
  let stmtChanged ← cert ["Foo"] [] [thmS, fn, st]
  check "statement hash changed: statementChanged"
    (compare AliasMap.empty base stmtChanged [] == [.statementChanged thm])
  let followed ← cert ["Foo"] ["Foo.thm"] [thmS, fn, st]
  check "statement change followed a definition change: clean"
    (compare AliasMap.empty base followed [] == [])
  -- axiom added
  let thmA ← decl "Foo.thm" "Foo" .theorem_ "s1" none ["propext", "Classical.choice"]
  let axAdded ← cert ["Foo"] [] [thmA, fn, st]
  check "axiom added: axiomsChanged"
    (compare AliasMap.empty base axAdded [] == [.axiomsChanged thm])
  let acceptV ← judgment .violation "Foo.thm" .accept
  check "axiom added, violation card accepted: clean"
    (compare AliasMap.empty base axAdded [acceptV] == [])
  let rejectV ← judgment .violation "Foo.thm" .reject
  check "axiom added, violation card rejected: still axiomsChanged"
    (compare AliasMap.empty base axAdded [rejectV] == [.axiomsChanged thm])
  let acceptB ← judgment .behavior "Foo.thm" .accept
  check "axiom added, behavior card (wrong kind): still axiomsChanged"
    (compare AliasMap.empty base axAdded [acceptB] == [.axiomsChanged thm])
  -- body changed on a defn
  let fnB ← decl "Foo.fn" "Foo" .defn "s2" (some "b2-CHANGED") []
  let bodyChanged ← cert ["Foo"] [] [thm, fnB, st]
  check "defn body changed: bodyChanged"
    (compare AliasMap.empty base bodyChanged [] == [.bodyChanged fn])
  let acceptFn ← judgment .behavior "Foo.fn" .accept
  check "defn body changed, behavior card accepted: clean"
    (compare AliasMap.empty base bodyChanged [acceptFn] == [])
  -- body change on a theorem does not compute
  let base2 ← cert ["Foo"] [] [← decl "Foo.thm" "Foo" .theorem_ "s1" (some "tactic-proof") []]
  let after2 ← cert ["Foo"] [] [← decl "Foo.thm" "Foo" .theorem_ "s1" (some "other-proof") []]
  check "theorem proof body changed: clean" (compare AliasMap.empty base2 after2 [] == [])
  -- type change is skipped
  let stC ← decl "Foo.S" "Foo" .structure_ "s3-CHANGED" none []
  let typeChanged ← cert ["Foo"] [] [thm, fn, stC]
  check "structure statement changed: skipped" (compare AliasMap.empty base typeChanged [] == [])
  -- missing declaration, and an unbuilt module
  let missing ← cert ["Foo"] [] [thm, st]
  check "declaration removed: missingDecl"
    (compare AliasMap.empty base missing [] == [.missingDecl fn])
  let unbuilt ← cert [] [] [thm, st]
  check "module not built after run: declaration not checked"
    (compare AliasMap.empty base unbuilt [] == [])
  -- findings are reported most-serious-first per declaration and keep baseline order
  let allBad ← cert ["Foo"] [] [thmS, fnB, st]
  check "two broken declarations: both reported in baseline order"
    (compare AliasMap.empty base allBad [] == [.statementChanged thm, .bodyChanged fn])

-- ───────────────────────── Mend.classify ─────────────────────────

private def parseDiagnostic (line : String) : IO Diagnostic := do
  let j ← match Json.parse line with
    | .ok j => pure j
    | .error e => throw (IO.userError s!"FAIL: fixture is not JSON: {e}")
  let field (k : String) : IO String :=
    match j.getObjVal? k >>= Json.getStr? with
    | .ok s => pure s
    | .error e => throw (IO.userError s!"FAIL: fixture field {k}: {e}")
  let kindRaw ← field "kind"
  let kind ← if kindRaw == "[anonymous]" then pure OptionalText.absent
    else OptionalText.present <$> txt kindRaw
  pure { module := ← txt (← field "fileName"), span := .absent, severity := .error, kind,
         text := ← txt (← field "data") }

private def fixtures : List (ErrorClass × String) := [
  (.unknownNamespace, r#"{"caption":"","data":"unknown namespace `Nonexistent.Space`","endPos":{"column":22,"line":1},"fileName":"K.lean","isSilent":false,"keepFullRange":false,"kind":"[anonymous]","pos":{"column":5,"line":1},"severity":"error"}"#),
  (.unknownIdentifier, r#"{"caption":"","data":"Unknown identifier `Old.g`","endPos":{"column":20,"line":2},"fileName":"K.lean","isSilent":false,"keepFullRange":false,"kind":"lean.unknownIdentifier._namedError","pos":{"column":15,"line":2},"severity":"error"}"#),
  (.typeMismatch, r#"{"caption":"","data":"Type mismatch\n  \"s\"\nhas type\n  String\nbut is expected to have type\n  Nat","endPos":{"column":18,"line":3},"fileName":"K.lean","isSilent":false,"keepFullRange":false,"kind":"[anonymous]","pos":{"column":15,"line":3},"severity":"error"}"#),
  (.simpNoProgress, r#"{"caption":"","data":"`simp` made no progress","endPos":{"column":70,"line":4},"fileName":"K.lean","isSilent":false,"keepFullRange":false,"kind":"[anonymous]","pos":{"column":46,"line":4},"severity":"error"}"#),
  (.unsolvedGoals, r#"{"caption":"","data":"unsolved goals\n⊢ False","endPos":{"column":28,"line":5},"fileName":"K.lean","isSilent":false,"keepFullRange":false,"kind":"Tactic.unsolvedGoals","pos":{"column":21,"line":5},"severity":"error"}"#),
  (.missingDecidable, r#"{"caption":"","data":"failed to synthesize instance of type class\n  Decidable (w = 1)\n\nHint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.","endPos":{"column":53,"line":9},"fileName":"K.lean","isSilent":false,"keepFullRange":false,"kind":"lean.synthInstanceFailed._namedError","pos":{"column":24,"line":9},"severity":"error"}"#),
  (.heartbeat, r#"{"caption":"","data":"(deterministic) timeout at `isDefEq`, maximum number of heartbeats (1) has been reached\n\nNote: Use `set_option maxHeartbeats <num>` to set the limit.\n\nHint: Additional diagnostic information may be available using the `set_option diagnostics true` command.","endPos":{"column":27,"line":11},"fileName":"K.lean","isSilent":false,"keepFullRange":false,"kind":"runtime.maxHeartbeats","pos":{"column":24,"line":11},"severity":"error"}"#),
  (.noGoals, r#"{"caption":"","data":"No goals to be solved","endPos":{"column":8,"line":14},"fileName":"K.lean","isSilent":false,"keepFullRange":false,"kind":"[anonymous]","pos":{"column":2,"line":14},"severity":"error"}"#),
  (.binderOverride, r#"{"caption":"","data":"Only parameters appearing in the declaration header may have their binders kinds be overridden\n\nHint: If this is not intended to be an override, use a binder with a type: for example, `(x : _)`","endPos":{"column":9,"line":3},"fileName":"B.lean","isSilent":false,"keepFullRange":false,"kind":"[anonymous]","pos":{"column":8,"line":3},"severity":"error"}"#),
  (.tacticFailed, r#"{"caption":"","data":"Tactic `split` failed: Could not split an `if` or `match` expression in the goal\n\nHint: Use `set_option trace.split.failure true` to display additional diagnostic information\n\nn : Nat\n⊢ 0 < n + 1","endPos":{"column":7,"line":2},"fileName":"T.lean","isSilent":false,"keepFullRange":false,"kind":"[anonymous]","pos":{"column":2,"line":2},"severity":"error"}"#),
  (.tacticFailed, r#"{"caption":"","data":"omega could not prove the goal:\na possible counterexample may satisfy the constraints\n  0 ≤ a ≤ 3\nwhere\n a := ↑n","endPos":{"column":7,"line":3},"fileName":"O.lean","isSilent":false,"keepFullRange":false,"kind":"[anonymous]","pos":{"column":2,"line":3},"severity":"error"}"#)
]

private def classifyText (kind : OptionalText) (text : String) : IO ErrorClass := do
  pure (classify { module := ← txt "X.lean", span := .absent, severity := .error, kind,
                   text := ← txt text })

private def testClassify : IO Unit := do
  for (expected, line) in fixtures do
    let d ← parseDiagnostic line
    check s!"classify real v4.35.0 diagnostic as {repr expected}: {(d.text.raw.splitOn "\n").head?.getD ""}"
      (classify d == expected)
  -- the two classes real Lean output does not pin down
  check "classify: wall-clock timeout" ((← classifyText .absent "elaboration timeout after 60s") == .wallclock)
  check "classify: unrecognised text is unknown" ((← classifyText .absent "something new") == .unknown)
  -- named kind precedence over contradicting text
  let k ← txt "runtime.maxHeartbeats"
  check "kind runtime.maxHeartbeats beats text"
    ((← classifyText (.present k) "unknown identifier `x`") == .heartbeat)
  let k ← txt "Tactic.unsolvedGoals"
  check "kind Tactic.unsolvedGoals beats text"
    ((← classifyText (.present k) "type mismatch") == .unsolvedGoals)
  let k ← txt "lean.synthInstanceFailed._namedError"
  check "synthInstanceFailed without Decidable is unknown"
    ((← classifyText (.present k) "failed to synthesize Foo") == .unknown)
  -- every class is covered by a test above and editability is as documented
  check "all 12 classes exercised"
    (ErrorClass.all.all fun c => c == .wallclock || c == .unknown || fixtures.any (·.1 == c))
  check "editable: exactly wallclock and unknown are not"
    (ErrorClass.all.filter (!·.editable) == [.wallclock, .unknown])

-- ───────────────────────── Mend.topoOrder ─────────────────────────

private def dep (m : String) (imports : List String) : IO ModuleDeps := do
  pure { module := ← txt m, imports := ← imports.mapM txt }

private def names (xs : List NonEmptyText) : List String := xs.map (·.raw)

private def indexOf (xs : List String) (x : String) : Nat :=
  (xs.takeWhile (· != x)).length

private def testTopo : IO Unit := do
  check "empty graph: ordered []" (topoOrder [] == .ordered [])
  -- diamond: app → {left, right} → base; `Lean` is outside the graph and ignored
  let graph ← [("App", ["Left", "Right", "Lean"]), ("Left", ["Base"]), ("Right", ["Base"]),
               ("Base", ["Lean"])].mapM fun (m, i) => dep m i
  match topoOrder graph with
  | .cycleDetected r => throw (IO.userError s!"FAIL: diamond refused: {names r}")
  | .ordered out =>
    let o := names out
    check "diamond: every module exactly once" (o.length == 4 && ["App", "Left", "Right", "Base"].all (o.contains ·))
    check "diamond: Base before Left and Right" (indexOf o "Base" < indexOf o "Left" && indexOf o "Base" < indexOf o "Right")
    check "diamond: Left and Right before App" (indexOf o "Left" < indexOf o "App" && indexOf o "Right" < indexOf o "App")
  -- 2-cycle
  let two ← [("A", ["B"]), ("B", ["A"])].mapM fun (m, i) => dep m i
  check "2-cycle: cycleDetected" (match topoOrder two with
    | .cycleDetected r => (names r).length == 2
    | .ordered _ => false)
  -- 3-cycle behind a free module: the free module is placed, the cycle is named
  let three ← [("Free", []), ("X", ["Y"]), ("Y", ["Z"]), ("Z", ["X"])].mapM fun (m, i) => dep m i
  check "3-cycle: cycleDetected naming exactly the cycle" (match topoOrder three with
    | .cycleDetected r => (names r).length == 3 && !(names r).contains "Free"
    | .ordered _ => false)
  -- a module that depends on a cycle is refused with it
  let behind ← [("Top", ["A"]), ("A", ["B"]), ("B", ["A"])].mapM fun (m, i) => dep m i
  check "module behind a cycle: cycleDetected" (match topoOrder behind with
    | .cycleDetected r => (names r).length == 3
    | .ordered _ => false)
  let self ← [("S", ["S"])].mapM fun (m, i) => dep m i
  check "self import: cycleDetected" (match topoOrder self with
    | .cycleDetected _ => true
    | .ordered _ => false)

def main : IO Unit := do
  testCompare
  testClassify
  testTopo
