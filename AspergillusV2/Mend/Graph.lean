import AspergillusV2.Types.Values
import AspergillusV2.Types.LawfulText

/-!
  Module-dependency order (`AspergillusV2.Mend.Graph`), ported from `lean-mend` `Core/Graph`.
  Build in dependency order: `topoOrder` places every module after the modules it imports.
  Imports of modules outside the graph (Lean, Mathlib) are ignored. A cycle is refused with
  `.cycleDetected`. Kahn's algorithm; each round places at least one module or stops, so
  termination is on `remaining.length`, with no fuel.
-/

namespace AspergillusV2.Mend

open AspergillusV2.Types.Values

/-- One module and the modules it imports. -/
structure ModuleDeps where
  module : NonEmptyText
  imports : List NonEmptyText
  deriving DecidableEq, Repr

inductive TopoOutcome where
  /-- Every module, each after its in-graph imports. -/
  | ordered (modules : List NonEmptyText)
  /-- The modules that could never be placed: on an import cycle or behind one. -/
  | cycleDetected (remaining : List NonEmptyText)
  deriving DecidableEq, Repr

/-- Every import of `m` is outside the graph or already placed. -/
def isReady (names done : List NonEmptyText) (m : ModuleDeps) : Bool :=
  m.imports.all fun i => decide (i ∉ names ∨ i ∈ done)

theorem length_filter_not_lt {α : Type} (p : α → Bool) (l : List α) (h : l.filter p ≠ []) :
    (l.filter fun x => !p x).length < l.length := by
  induction l with
  | nil => simp at h
  | cons x xs ih =>
    by_cases hx : p x = true
    · simp only [List.filter_cons, hx, ite_true, Bool.not_true] at h ⊢
      simp only [Bool.false_eq_true, ite_false]
      have := List.length_filter_le (fun x => !p x) xs
      simp only [List.length_cons]; omega
    · simp only [Bool.not_eq_true] at hx
      simp only [List.filter_cons, hx, Bool.false_eq_true, ite_false, Bool.not_false, ite_true,
        List.length_cons] at h ⊢
      have := ih h
      omega

theorem length_filter_add {α : Type} (p : α → Bool) (l : List α) :
    l.length = (l.filter p).length + (l.filter fun x => !p x).length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    by_cases hx : p x = true <;> simp [hx] <;> omega

/-- Place every ready module each round. `done` is the placed order so far. -/
def topoAux (names done : List NonEmptyText) (rest : List ModuleDeps) : TopoOutcome :=
  match rest with
  | [] => .ordered done
  | r :: rs =>
    match _h : (r :: rs).filter (isReady names done) with
    | [] => .cycleDetected ((r :: rs).map (·.module))
    | x :: xs =>
      topoAux names (done ++ (x :: xs).map (·.module))
        ((r :: rs).filter fun m => !isReady names done m)
termination_by rest.length
decreasing_by
  all_goals exact length_filter_not_lt _ _ (by simp_all)

/-- Modules in an order where each follows its in-graph imports, or the cycle that prevents one. -/
def topoOrder (graph : List ModuleDeps) : TopoOutcome :=
  topoAux (graph.map (·.module)) [] graph

@[simp] theorem topoOrder_nil : topoOrder [] = .ordered [] := by
  simp [topoOrder, topoAux]

@[simp] theorem topoAux_nil (names done : List NonEmptyText) :
    topoAux names done [] = .ordered done := by
  simp [topoAux]

/-- An ordered result places `done` first, then every remaining module exactly once. -/
theorem topoAux_ordered (names done : List NonEmptyText) (rest : List ModuleDeps)
    (out : List NonEmptyText) (h : topoAux names done rest = .ordered out) :
    out.length = done.length + rest.length ∧ (∀ x ∈ done, x ∈ out) ∧
      ∀ m ∈ rest, m.module ∈ out := by
  fun_induction topoAux names done rest generalizing out with
  | case1 => simp_all
  | case2 => simp_all
  | case3 done r rs x xs hm ih1 =>
    obtain ⟨hl, hd, hm'⟩ := ih1 out h
    have hlen := length_filter_add (isReady names done) (r :: rs)
    have hxs : ((x :: xs).map (·.module)).length = ((r :: rs).filter (isReady names done)).length := by
      rw [hm]; simp
    refine ⟨?_, fun y hy => hd y (List.mem_append_left _ hy), fun m hmem => ?_⟩
    · simp only [List.length_append, List.length_map] at hl hxs
      omega
    · by_cases hp : isReady names done m = true
      · apply hd
        apply List.mem_append_right
        apply List.mem_map.mpr
        exact ⟨m, by rw [← hm]; simp [hmem, hp], rfl⟩
      · apply hm'
        simp [hmem, hp]

/-- A successful order contains exactly the graph's modules, one per entry. -/
theorem topoOrder_ordered_length (graph : List ModuleDeps) (out : List NonEmptyText)
    (h : topoOrder graph = .ordered out) : out.length = graph.length := by
  simpa using (topoAux_ordered _ _ _ out h).1

theorem topoOrder_ordered_mem (graph : List ModuleDeps) (out : List NonEmptyText)
    (h : topoOrder graph = .ordered out) : ∀ m ∈ graph, m.module ∈ out :=
  (topoAux_ordered _ _ _ out h).2.2

/-- A refusal always names the modules it could not place. -/
theorem topoAux_cycle_nonempty (names done : List NonEmptyText) (rest : List ModuleDeps)
    (remaining : List NonEmptyText) (h : topoAux names done rest = .cycleDetected remaining) :
    remaining ≠ [] := by
  fun_induction topoAux names done rest generalizing remaining with
  | case1 => simp_all
  | case2 => (injection h with h; rw [← h]; simp)
  | case3 _ _ _ _ _ _ ih1 => exact ih1 remaining h

/-- `a` occurs in `l` strictly before some later occurrence of `b`. -/
def AppearsBefore (l : List NonEmptyText) (a b : NonEmptyText) : Prop :=
  ∃ pre mid suf, l = pre ++ a :: (mid ++ b :: suf)

/-- An ordered result extends the modules already placed. -/
theorem topoAux_ordered_prefix (names done : List NonEmptyText) (rest : List ModuleDeps)
    (out : List NonEmptyText) (h : topoAux names done rest = .ordered out) :
    ∃ suf, out = done ++ suf := by
  fun_induction topoAux names done rest generalizing out with
  | case1 => exact ⟨[], by simp_all⟩
  | case2 => simp_all
  | case3 done r rs x xs hm ih1 =>
    obtain ⟨suf, hs⟩ := ih1 out h
    exact ⟨(x :: xs).map (·.module) ++ suf, by rw [hs, List.append_assoc]⟩

/-- Every remaining module comes after each of its in-graph imports. -/
theorem topoAux_ordered_before (names done : List NonEmptyText) (rest : List ModuleDeps)
    (out : List NonEmptyText) (h : topoAux names done rest = .ordered out) :
    ∀ m ∈ rest, ∀ d ∈ m.imports, d ∈ names → AppearsBefore out d m.module := by
  fun_induction topoAux names done rest generalizing out with
  | case1 => simp_all
  | case2 => simp_all
  | case3 done r rs x xs hm ih1 =>
    intro m hmem d hd hdn
    by_cases hp : isReady names done m = true
    · have hdone : d ∈ done := by
        have := List.all_eq_true.mp hp d hd
        simp only [decide_eq_true_eq] at this
        exact this.resolve_left (fun hn => hn hdn)
      have hchunk : m.module ∈ (x :: xs).map (·.module) :=
        List.mem_map.mpr ⟨m, by rw [← hm]; simp [hmem, hp], rfl⟩
      obtain ⟨suf, hs⟩ := topoAux_ordered_prefix _ _ _ out h
      obtain ⟨p1, p2, hp12⟩ := List.append_of_mem hdone
      obtain ⟨q1, q2, hq12⟩ := List.append_of_mem hchunk
      refine ⟨p1, p2 ++ q1, q2 ++ suf, ?_⟩
      rw [hs, hp12, hq12]
      simp
    · exact ih1 out h m (by simp [hmem, hp]) d hd hdn

/-- A successful order places every module after each of its imports that lies in the graph. -/
theorem topoOrder_ordered_before (graph : List ModuleDeps) (out : List NonEmptyText)
    (h : topoOrder graph = .ordered out) :
    ∀ m ∈ graph, ∀ d ∈ m.imports, d ∈ graph.map (·.module) → AppearsBefore out d m.module :=
  topoAux_ordered_before _ _ _ out h

end AspergillusV2.Mend
