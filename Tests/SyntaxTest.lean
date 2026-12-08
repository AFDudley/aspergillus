import Lean
import AspergillusV2.Syntax.Edit
import AspergillusV2.Syntax.Cst

/-!
  Real-surface tests for `AspergillusV2.Syntax.{Edit,Cst}`: real `Lean.Parser` output
  lowered to `CstNode`, contracted with real predicates, and real-source multi-span edits.
  Run: `lake env lean --run Tests/SyntaxTest.lean`.
-/

open Lean AspergillusV2.Syntax AspergillusV2.Types.Values

private def check (label : String) (cond : Bool) : IO Unit := do
  if !cond then throw (IO.userError s!"FAIL: {label}")
  IO.println s!"PASS: {label}"

private def source : String :=
  "def foo (n : Nat) : Nat := n + 1\ntheorem bar : 1 = 1 := rfl\n"

/-- Parse every command of `src` and lower each to a `CstNode`. -/
private def parseAndLower (src : String) : IO (List CstNode) := do
  let ictx := Parser.mkInputContext src "<test>"
  let (_, ps, msgs) ← Parser.parseHeader ictx
  if msgs.hasErrors then throw (IO.userError "header parse errors")
  let env ← importModules #[{ module := `Init }] {} (loadExts := true)
  let pmctx : Parser.ParserModuleContext := { env, options := {} }
  let rec loop (ps : Parser.ModuleParserState) (msgs : MessageLog) (acc : List CstNode) (fuel : Nat) :
      IO (List CstNode) := do
    match fuel with
    | 0 => throw (IO.userError "command loop fuel exhausted")
    | fuel + 1 =>
      let (stx, ps', msgs') := Parser.parseCommand ictx pmctx ps msgs
      if msgs'.hasErrors then
        let ms ← msgs'.toList.mapM (·.toString)
        throw (IO.userError s!"command parse errors: {ms}")
      if Parser.isTerminalCommand stx then return acc.reverse
      match lowerSyntax stx with
      | some n => loop ps' msgs' (n :: acc) fuel
      | none => throw (IO.userError "lowerSyntax dropped a command")
  loop ps msgs [] 100

private def mkEdit (start stop : Nat) (r : ReplacementText) : IO SpanEdit :=
  match ByteSpan.parse start stop with
  | .ok s => pure { span := s, replacement := r }
  | .error e => throw (IO.userError e)

private def isOk {α : Type} : Except String α → Bool
  | .ok _ => true
  | .error _ => false

/-- `enableInitializersExecution` is `unsafe`; confined to this test driver. -/
unsafe def main : IO UInt32 := do
  enableInitializersExecution
  -- Lowering of real Lean syntax.
  let cmds ← parseAndLower source
  check "two commands lowered" (cmds.length == 2)
  let root ← match cmds with
    | c :: _ => pure c
    | [] => throw (IO.userError "no commands")
  check "nodeCount > 1 on real syntax" (root.nodeCount > 1)
  -- Contraction: keep the tree as long as its node count stays above 5.
  let accepts : CstNode → Bool := fun t => decide (5 ≤ t.nodeCount)
  check "predicate holds initially" (accepts root)
  let small := contractFixpoint accepts root
  check "contraction strictly reduces" (small.nodeCount < root.nodeCount)
  check "contraction preserves accepts" (accepts small)
  check "contraction reaches the predicate boundary" (small.nodeCount == 5)
  let always : CstNode → Bool := fun _ => true
  check "accept-all contracts to the bare root" ((contractFixpoint always root).nodeCount == 1)
  check "root path deletion refused" ((root.deleteAtPath []).isNone)
  check "out-of-range deletion refused" ((root.deleteAtPath [1000]).isNone)
  check "valid deletion drops nodes" (match root.deleteAtPath [0] with
    | some t' => t'.nodeCount < root.nodeCount
    | none => false)
  check "classify bloat/missing"
    (SpecGap.classify accepts root == .removableBloat &&
      SpecGap.classify accepts (contractFixpoint always root) == .missingSpecClause)
  -- Multi-span edits on real source: rename `foo`→`qux` (bytes 4..7), delete `theorem bar...` line.
  let ren ← mkEdit 4 7 (.replace (NonEmptyText.ofLiteral "qux"))
  let del ← mkEdit 33 60 .delete
  let ds ← match DisjointSpans.fromList [del, ren] with
    | .ok ds => pure ds
    | .error e => throw (IO.userError e)
  check "fromList sorts edits" (ds.edits.map (·.span.start) == [4, 33])
  check "atomic multi-span application"
    (match applyDisjointEdits source ds with
     | .ok out => out == "def qux (n : Nat) : Nat := n + 1\n"
     | .error _ => false)
  -- Overlap rejection.
  let o1 ← mkEdit 4 10 .delete
  let o2 ← mkEdit 8 12 (.replace (NonEmptyText.ofLiteral "x"))
  check "overlapping spans rejected" (!isOk (DisjointSpans.fromList [o1, o2]))
  let t1 ← mkEdit 4 8 .delete
  let t2 ← mkEdit 8 12 .delete
  check "touching spans accepted" (isOk (DisjointSpans.fromList [t1, t2]))
  -- Fail-closed bounds and UTF-8 boundaries.
  let far ← mkEdit 0 1000 .delete
  check "out-of-range edit fails closed" (!isOk (applyDisjointEdits source (DisjointSpans.singleton far)))
  let mid ← mkEdit 1 2 .delete
  check "mid-codepoint edit fails closed" (!isOk (applyDisjointEdits "é!" (DisjointSpans.singleton mid)))
  check "empty edits identity" (match applyDisjointEdits source DisjointSpans.empty with
    | .ok out => out == source
    | .error _ => false)
  IO.println "ALL PASS"
  return 0
