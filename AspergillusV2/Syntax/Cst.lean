import AspergillusV2.Types.Values
import AspergillusV2.Types.Values.Span

/-!
  Pure closed concrete syntax tree, lowering from `Lean.Syntax`, kernel-proved
  strictly shrinking child deletion, and a well-founded fixpoint contraction engine
  (`AspergillusV2.Syntax.Cst`). Termination is by `nodeCount`, justified by
  `deleteAtPath_nodeCount_lt`; there is no fuel. See `docs/roadmap.md` §4 Phase 1.
-/

namespace AspergillusV2.Syntax

open AspergillusV2.Types.Values

/-- A positioned syntax node: kind, source byte span, ordered children. -/
inductive CstNode where
  | node (kind : NonEmptyText) (span : ByteSpan) (children : List CstNode)

mutual
  def CstNode.beq : CstNode → CstNode → Bool
    | .node k1 s1 cs1, .node k2 s2 cs2 => k1 == k2 && s1 == s2 && CstNode.forestBeq cs1 cs2
  def CstNode.forestBeq : List CstNode → List CstNode → Bool
    | [], [] => true
    | c1 :: cs1, c2 :: cs2 => CstNode.beq c1 c2 && CstNode.forestBeq cs1 cs2
    | _, _ => false
end

instance : BEq CstNode := ⟨CstNode.beq⟩

mutual
  def CstNode.reprPrec : CstNode → Nat → Std.Format
    | .node k s cs, prec =>
      Repr.addAppParen
        (Std.Format.group
          ("CstNode.node " ++ reprArg k ++ Std.Format.line ++ reprArg s ++
            Std.Format.line ++ "[" ++ CstNode.forestRepr cs ++ "]"))
        prec
  def CstNode.forestRepr : List CstNode → Std.Format
    | [] => Std.Format.nil
    | [c] => CstNode.reprPrec c 0
    | c :: cs => CstNode.reprPrec c 0 ++ ", " ++ CstNode.forestRepr cs
end

instance : Repr CstNode := ⟨CstNode.reprPrec⟩

mutual
  def CstNode.nodeCount : CstNode → Nat
    | .node _ _ cs => 1 + CstNode.forestCount cs
  def CstNode.forestCount : List CstNode → Nat
    | [] => 0
    | c :: cs => c.nodeCount + CstNode.forestCount cs
end

@[simp] theorem CstNode.nodeCount_node (k : NonEmptyText) (s : ByteSpan) (cs : List CstNode) :
    (CstNode.node k s cs).nodeCount = 1 + CstNode.forestCount cs := by
  rw [CstNode.nodeCount]

@[simp] theorem CstNode.forestCount_nil : CstNode.forestCount [] = 0 := by
  rw [CstNode.forestCount]

@[simp] theorem CstNode.forestCount_cons (c : CstNode) (cs : List CstNode) :
    CstNode.forestCount (c :: cs) = c.nodeCount + CstNode.forestCount cs := by
  rw [CstNode.forestCount]

theorem CstNode.nodeCount_pos (t : CstNode) : 0 < t.nodeCount := by
  cases t; simp; omega

/-! ### Lowering from `Lean.Syntax` -/

private def spanOfSyntax (stx : Lean.Syntax) : Option ByteSpan :=
  match stx.getPos?, stx.getTailPos? with
  | some p, some q =>
    match ByteSpan.parse p.byteIdx q.byteIdx with
    | .ok s => some s
    | .error _ => none
  | _, _ => none

private def kindText (s : String) : Option NonEmptyText :=
  match NonEmptyText.parse s with
  | .ok t => some t
  | .error _ => none

private def leaf (stx : Lean.Syntax) (label : String) : Option CstNode :=
  match kindText label, spanOfSyntax stx with
  | some k, some s => some (.node k s [])
  | _, _ => none

/-- Lower positioned syntax; unpositioned or empty-kind pieces are dropped. -/
def lowerSyntax (stx : Lean.Syntax) : Option CstNode :=
  match stx with
  | .missing => none
  | .atom _ val => leaf stx val
  | .ident _ _ _ _ => leaf stx "ident"
  | .node _ kind args =>
    match kindText kind.toString, spanOfSyntax stx with
    | some k, some s =>
      some (.node k s (args.attach.toList.filterMap fun ⟨a, _⟩ => lowerSyntax a))
    | _, _ => none
termination_by sizeOf stx
decreasing_by
  have := Array.sizeOf_lt_of_mem ‹_›
  simp_wf
  omega

/-! ### Closed path deletion -/

private def eraseChild : Nat → List CstNode → Option (List CstNode)
  | _, [] => none
  | 0, _ :: cs => some cs
  | i + 1, c :: cs => (eraseChild i cs).map (c :: ·)

private def updateChild (f : CstNode → Option CstNode) : Nat → List CstNode → Option (List CstNode)
  | _, [] => none
  | 0, c :: cs => (f c).map (· :: cs)
  | i + 1, c :: cs => (updateChild f i cs).map (c :: ·)

private theorem eraseChild_lt : ∀ {i : Nat} {cs cs' : List CstNode},
    eraseChild i cs = some cs' → CstNode.forestCount cs' < CstNode.forestCount cs
  | _, [], _, h => by simp [eraseChild] at h
  | 0, c :: cs, cs', h => by
    simp only [eraseChild, Option.some.injEq] at h
    subst h
    have := c.nodeCount_pos
    simp; omega
  | i + 1, c :: cs, cs', h => by
    simp only [eraseChild, Option.map_eq_some_iff] at h
    obtain ⟨r, hr, rfl⟩ := h
    have := eraseChild_lt hr
    simp; omega

private theorem updateChild_lt (f : CstNode → Option CstNode)
    (hf : ∀ c c', f c = some c' → c'.nodeCount < c.nodeCount) :
    ∀ {i : Nat} {cs cs' : List CstNode},
      updateChild f i cs = some cs' → CstNode.forestCount cs' < CstNode.forestCount cs
  | _, [], _, h => by simp [updateChild] at h
  | 0, c :: cs, cs', h => by
    simp only [updateChild, Option.map_eq_some_iff] at h
    obtain ⟨c', hc', rfl⟩ := h
    have := hf c c' hc'
    simp; omega
  | i + 1, c :: cs, cs', h => by
    simp only [updateChild, Option.map_eq_some_iff] at h
    obtain ⟨r, hr, rfl⟩ := h
    have := updateChild_lt f hf hr
    simp; omega

/-- Delete the node addressed by a child-index path (`[]` addresses the root: refused). -/
def CstNode.deleteAtPath (t : CstNode) : List Nat → Option CstNode
  | [] => none
  | [i] =>
    match t with
    | .node k s cs => (eraseChild i cs).map (CstNode.node k s)
  | i :: j :: p =>
    match t with
    | .node k s cs =>
      (updateChild (fun c => c.deleteAtPath (j :: p)) i cs).map (CstNode.node k s)

@[simp] theorem CstNode.deleteAtPath_nil (t : CstNode) : t.deleteAtPath [] = none := by
  rw [CstNode.deleteAtPath]

theorem CstNode.deleteAtPath_nodeCount_lt {p : List Nat} {t t' : CstNode}
    (h : t.deleteAtPath p = some t') : t'.nodeCount < t.nodeCount := by
  induction p generalizing t t' with
  | nil => simp at h
  | cons i p ih =>
    cases p with
    | nil =>
      cases t with
      | node k s cs =>
        simp only [CstNode.deleteAtPath, Option.map_eq_some_iff] at h
        obtain ⟨r, hr, rfl⟩ := h
        have := eraseChild_lt hr
        simp; omega
    | cons j p =>
      cases t with
      | node k s cs =>
        simp only [CstNode.deleteAtPath, Option.map_eq_some_iff] at h
        obtain ⟨r, hr, rfl⟩ := h
        have := updateChild_lt _ (fun c c' hc => ih hc) hr
        simp; omega

/-! ### Contraction -/

/-- Why a deletion candidate was (or was not) tolerated by the spec. -/
inductive SpecGap where
  | removableBloat
  | missingSpecClause
  deriving Repr, BEq, DecidableEq

/-- A deletion the predicate still accepts is bloat; one it rejects points at a missing spec clause. -/
def SpecGap.classify (accepts : CstNode → Bool) (deleted : CstNode) : SpecGap :=
  if accepts deleted then .removableBloat else .missingSpecClause

@[simp] theorem SpecGap.classify_eq_removableBloat (accepts : CstNode → Bool) (t : CstNode) :
    SpecGap.classify accepts t = .removableBloat ↔ accepts t = true := by
  cases h : accepts t <;> simp [SpecGap.classify, h]

@[simp] theorem SpecGap.classify_eq_missingSpecClause (accepts : CstNode → Bool) (t : CstNode) :
    SpecGap.classify accepts t = .missingSpecClause ↔ accepts t = false := by
  cases h : accepts t <;> simp [SpecGap.classify, h]

mutual
  /-- Every non-root child-index path, outermost subtrees first. -/
  def CstNode.paths : CstNode → List (List Nat)
    | .node _ _ cs => CstNode.pathsFrom 0 cs
  def CstNode.pathsFrom (i : Nat) : List CstNode → List (List Nat)
    | [] => []
    | c :: cs => [i] :: (c.paths.map (i :: ·)) ++ CstNode.pathsFrom (i + 1) cs
end

/-- First single deletion (in `paths` order) that `accepts` still tolerates. -/
def CstNode.firstAcceptedDeletion (accepts : CstNode → Bool) (t : CstNode) : Option CstNode :=
  t.paths.findSome? fun p => (t.deleteAtPath p).filter accepts

theorem CstNode.firstAcceptedDeletion_spec {accepts : CstNode → Bool} {t t' : CstNode}
    (h : t.firstAcceptedDeletion accepts = some t') :
    t'.nodeCount < t.nodeCount ∧ accepts t' = true := by
  obtain ⟨_, p, _, _, hp, _⟩ := List.findSome?_eq_some_iff.mp h
  simp only [Option.filter_eq_some_iff] at hp
  exact ⟨CstNode.deleteAtPath_nodeCount_lt hp.1, hp.2⟩

/-- Greedy delete-while-accepted contraction; terminates because each step shrinks `nodeCount`. -/
def contractFixpoint (accepts : CstNode → Bool) (t : CstNode) : CstNode :=
  match h : t.firstAcceptedDeletion accepts with
  | none => t
  | some t' =>
    have := (CstNode.firstAcceptedDeletion_spec h).1
    contractFixpoint accepts t'
termination_by t.nodeCount

theorem contractFixpoint_nodeCount_le (accepts : CstNode → Bool) (t : CstNode) :
    (contractFixpoint accepts t).nodeCount ≤ t.nodeCount := by
  fun_induction contractFixpoint accepts t with
  | case1 t h => exact Nat.le_refl _
  | case2 t t' h hlt ih => exact Nat.le_trans ih (Nat.le_of_lt (CstNode.firstAcceptedDeletion_spec h).1)

theorem contractFixpoint_preserves_accepts (accepts : CstNode → Bool) (t : CstNode)
    (h : accepts t = true) : accepts (contractFixpoint accepts t) = true := by
  fun_induction contractFixpoint accepts t with
  | case1 t hn => exact h
  | case2 t t' hs hlt ih => exact ih (CstNode.firstAcceptedDeletion_spec hs).2

end AspergillusV2.Syntax
