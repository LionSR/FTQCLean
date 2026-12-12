/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

/-!
# Bipartite graphs are exactly those without odd cycles

This proves the Mathlib TODO in `Mathlib.Combinatorics.SimpleGraph.Bipartite`.
Mathlib already shows that 2-colourability is equivalent to all closed walks being even
(`two_colorable_iff_forall_loop_even`). The missing step is to turn an odd closed walk into an
odd *cycle*.

* `OddCycle.odd_cycle_or_path` : every walk either produces an odd cycle, or can be shortened to
  a path with the same endpoints and length parity. The proof is induction on the walk. When
  the new start vertex `u` already lies on the path `q`, split `q` at `u`. If the first piece
  has even length, closing it up with the new edge gives an odd cycle. Otherwise, keep the
  second piece.
* `OddCycle.exists_odd_cycle` : an odd closed walk contains an odd cycle.
* `OddCycle.isBipartite_iff_forall_cycle_even`.
* `OddCycle.isBipartite_iff_forall_cycleGraph_free` :
  `G.IsBipartite ↔ ∀ n, (cycleGraph (2 * n + 3)).Free G`. The TODO is stated with
  `2 * n + 1`, which is false for `n = 0`: `cycleGraph 1` is a single vertex.
-/

namespace OddCycle

open SimpleGraph Walk

variable {V : Type*} {G : SimpleGraph V}

/-- A path from `a` to `b` using the edge `ab` is that edge. -/
lemma length_eq_one_of_mem_edges {a b : V} {p : G.Walk a b} (hp : p.IsPath)
    (he : s(a, b) ∈ p.edges) : p.length = 1 := by
  cases p with
  | nil => simp at he
  | @cons _ c _ h p =>
    rw [cons_isPath_iff] at hp
    rw [edges_cons, List.mem_cons] at he
    rcases he with he | he
    · rcases Sym2.eq_iff.1 he with ⟨-, rfl⟩ | ⟨rfl, -⟩
      · rw [length_cons, (isPath_iff_nil.1 hp.1).length_eq_zero]
      · exact absurd h (G.irrefl)
    · exact absurd (p.fst_mem_support_of_mem_edges he) hp.2

/-- Every walk either contains an odd cycle somewhere in the graph, or can be replaced by a
path with the same endpoints and the same length parity. -/
theorem odd_cycle_or_path {u v : V} (p : G.Walk u v) :
    (∃ x, ∃ c : G.Walk x x, c.IsCycle ∧ Odd c.length) ∨
      ∃ q : G.Walk u v, q.IsPath ∧ (Even q.length ↔ Even p.length) := by
  classical
  induction p with
  | nil => exact Or.inr ⟨nil, IsPath.nil, Iff.rfl⟩
  | @cons u w v h p ih =>
    rcases ih with hc | ⟨q, hq, hpar⟩
    · exact Or.inl hc
    by_cases hu : u ∈ q.support
    · have hlen := congrArg length (q.take_spec hu)
      rw [length_append] at hlen
      rcases Nat.even_or_odd (q.takeUntil u hu).length with he | ho
      · left
        refine ⟨u, cons h (q.takeUntil u hu), ?_, ?_⟩
        · rw [cons_isCycle_iff]
          refine ⟨hq.takeUntil hu, fun hmem => ?_⟩
          have := length_eq_one_of_mem_edges (hq.takeUntil hu) (Sym2.eq_swap ▸ hmem)
          rw [this] at he
          exact Nat.not_even_one he
        · rw [length_cons]
          exact he.add_one
      · right
        refine ⟨q.dropUntil u hu, hq.dropUntil hu, ?_⟩
        rw [length_cons, Nat.even_add_one, ← hpar, ← hlen, Nat.even_add]
        have : ¬Even (q.takeUntil u hu).length := Nat.not_even_iff_odd.2 ho
        tauto
    · right
      refine ⟨cons h q, hq.cons hu, ?_⟩
      rw [length_cons, length_cons, Nat.even_add_one, Nat.even_add_one, hpar]

/-- A closed walk of odd length yields an odd cycle. -/
theorem exists_odd_cycle {u : V} (p : G.Walk u u) (hp : Odd p.length) :
    ∃ x, ∃ c : G.Walk x x, c.IsCycle ∧ Odd c.length := by
  rcases odd_cycle_or_path p with hc | ⟨q, hq, hpar⟩
  · exact hc
  · rw [(isPath_iff_nil.1 hq).length_eq_zero] at hpar
    exact absurd (hpar.1 (by decide)) (Nat.not_even_iff_odd.2 hp)

/-- A graph is bipartite iff all its cycles have even length. -/
theorem isBipartite_iff_forall_cycle_even :
    G.IsBipartite ↔ ∀ x (c : G.Walk x x), c.IsCycle → Even c.length := by
  classical
  rw [IsBipartite, two_colorable_iff_forall_loop_even]
  refine ⟨fun h x c _ => h x c, fun h u w => ?_⟩
  by_contra hw
  obtain ⟨x, c, hc, hodd⟩ := exists_odd_cycle w (Nat.not_even_iff_odd.1 hw)
  exact Nat.not_even_iff_odd.2 hodd (h x c hc)

/-- **Bipartite iff no odd cycle**: `G.IsBipartite ↔ ∀ n, (cycleGraph (2 * n + 3)).Free G`. -/
theorem isBipartite_iff_forall_cycleGraph_free :
    G.IsBipartite ↔ ∀ n : ℕ, (cycleGraph (2 * n + 3)).Free G := by
  rw [isBipartite_iff_forall_cycle_even]
  constructor
  · intro h n hc
    obtain ⟨x, c, hc, hlen⟩ := (cycleGraph_isContained_iff (by omega)).1 hc
    have := h x c hc
    rw [hlen] at this
    exact Nat.not_even_iff_odd.2 ⟨n + 1, by omega⟩ this
  · intro h x c hc
    by_contra hodd
    obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.1 hodd
    have h3 := hc.three_le_length
    refine h (k - 1) ((cycleGraph_isContained_iff (by omega)).2 ⟨x, c, hc, by omega⟩)

end OddCycle
