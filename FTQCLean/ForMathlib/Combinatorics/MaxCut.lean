/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Combinatorics.DistinctSums
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

/-!
# Large cuts

**Theorem** (`MaxCut.exists_bipartite_subgraph`; Erdős 1965). Every graph with `m` edges has a
bipartite subgraph with at least `m / 2` edges.

**Proof.** Put each vertex into `X` with probability `1/2`. An edge `uv` is cut, from `u ∈ X` to
`v ∉ X`, with probability `1/2 - 1/4 = 1/4`; the `2m` ordered adjacent pairs give an expected
`m / 2` cut edges (`MaxCut.sum_weight_cut`), so some `X` cuts at least `m / 2` edges
(`MaxCut.exists_cut`). The cut edges form a bipartite subgraph.

## References

* P. Erdős, *On some extremal problems in graph theory*, Israel J. Math. 3 (1965).
* N. Alon and J. H. Spencer, *The Probabilistic Method*, Theorem 2.2.1.
-/

open Finset DominatingSet DistinctSums

namespace MaxCut

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

variable (G) in
/-- The edges cut by `X`, oriented out of `X`. -/
def cut (X : Finset V) : Finset (V × V) := {p | G.Adj p.1 p.2 ∧ p.1 ∈ X ∧ p.2 ∉ X}

omit [DecidableEq V] in
/-- The ordered adjacent pairs number `2m`. -/
theorem card_adj_pairs : #{p : V × V | G.Adj p.1 p.2} = 2 * #G.edgeFinset := by
  rw [← G.sum_degrees_eq_twice_card_edges, card_filter, Fintype.sum_prod_type]
  refine sum_congr rfl fun v _ => ?_
  rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter,
    card_filter]

/-- `u ∈ X` and `v ∉ X` with probability `p - p²`. -/
theorem sum_weight_mem_not_mem (p : ℝ) {u v : V} (huv : u ≠ v) :
    ∑ X : Finset V, (if u ∈ X ∧ v ∉ X then weight p X else 0) = p - p ^ 2 := by
  have : ∀ X : Finset V, (if u ∈ X ∧ v ∉ X then weight p X else 0) =
      (if u ∈ X then weight p X else 0) - (if u ∈ X ∧ v ∈ X then weight p X else 0) :=
    fun X => by by_cases hu : u ∈ X <;> by_cases hv : v ∈ X <;> simp [hu, hv]
  rw [sum_congr rfl fun X _ => this X, sum_sub_distrib, sum_weight_mem, sum_weight_mem_mem _ huv]

/-- **The expected cut** is `m / 2`. -/
theorem sum_weight_cut :
    ∑ X : Finset V, weight (1 / 2) X * #(cut G X) = #G.edgeFinset / 2 := by
  have : ∀ X : Finset V, weight (1 / 2) X * #(cut G X) = ∑ q ∈ univ.filter
      (fun p : V × V => G.Adj p.1 p.2), (if q.1 ∈ X ∧ q.2 ∉ X then weight (1 / 2) X else 0) :=
    fun X => by
      rw [cut, ← filter_filter, card_filter, Nat.cast_sum, mul_sum]
      refine sum_congr rfl fun q _ => ?_
      split_ifs <;> simp
  rw [sum_congr rfl fun X _ => this X, sum_comm]
  rw [sum_congr rfl fun q hq => sum_weight_mem_not_mem _ (G.ne_of_adj (mem_filter.1 hq).2),
    sum_const, card_adj_pairs, nsmul_eq_mul]
  push_cast
  ring

/-- **Erdős.** Some `X` cuts at least half of the edges. -/
theorem exists_cut : ∃ X : Finset V, #G.edgeFinset ≤ 2 * #(cut G X) := by
  by_contra hcon
  push Not at hcon
  have hlt : ∀ X : Finset V,
      weight (1 / 2) X * #(cut G X) < weight (1 / 2) X * (#G.edgeFinset / 2) :=
    fun X => mul_lt_mul_of_pos_left (by
      have : (2 * #(cut G X) : ℝ) < #G.edgeFinset := by exact_mod_cast hcon X
      linarith) (by unfold weight; positivity)
  have := sum_lt_sum_of_nonempty univ_nonempty fun X _ => hlt X
  rw [sum_weight_cut, ← sum_mul, sum_weight, one_mul] at this
  exact lt_irrefl _ this

omit [DecidableEq V] [DecidableRel G.Adj] in
/-- **Erdős.** Every graph has a bipartite subgraph with at least half of its edges. -/
theorem exists_bipartite_subgraph [DecidableRel G.Adj] : ∃ H : SimpleGraph V, H ≤ G ∧
    H.Colorable 2 ∧ #G.edgeFinset ≤ 2 * Nat.card H.edgeSet := by
  classical
  obtain ⟨X, hX⟩ := exists_cut (G := G)
  let H : SimpleGraph V :=
    { Adj := fun u v => G.Adj u v ∧ (u ∈ X ↔ v ∉ X)
      symm := ⟨fun u v ⟨h, h'⟩ => ⟨h.symm, by tauto⟩⟩
      loopless := ⟨fun v h => G.loopless.irrefl v h.1⟩ }
  have hcol : H.Colorable 2 := by
    refine ⟨SimpleGraph.Coloring.mk (fun v => if v ∈ X then (0 : Fin 2) else 1) ?_⟩
    intro u v huv
    by_cases hu : u ∈ X <;> by_cases hv : v ∈ X <;> simp_all [H]
  refine ⟨H, fun u v h => h.1, hcol, hX.trans ?_⟩
  have hdart : #{p : V × V | H.Adj p.1 p.2} = 2 * #(cut G X) := by
    have : ({p : V × V | H.Adj p.1 p.2} : Finset _) = cut G X ∪ (cut G X).image Prod.swap := by
      ext ⟨u, v⟩
      simp only [H, cut, mem_filter, mem_univ, true_and, mem_union, mem_image, Prod.exists,
        Prod.swap_prod_mk, Prod.mk.injEq]
      constructor
      · rintro ⟨h, h'⟩
        by_cases hu : u ∈ X
        · exact Or.inl ⟨h, hu, h'.1 hu⟩
        · exact Or.inr ⟨v, u, ⟨h.symm, by tauto, hu⟩, rfl, rfl⟩
      · rintro (⟨h, hu, hv⟩ | ⟨a, b, ⟨h, ha, hb⟩, rfl, rfl⟩)
        · exact ⟨h, by tauto⟩
        · exact ⟨h.symm, by tauto⟩
    rw [this, card_union_of_disjoint, card_image_of_injective _ Prod.swap_injective, two_mul]
    rw [disjoint_left]
    rintro ⟨u, v⟩ h1 h2
    simp only [cut, mem_filter, mem_univ, true_and, mem_image, Prod.exists, Prod.swap_prod_mk,
      Prod.mk.injEq] at h1 h2
    obtain ⟨a, b, ⟨-, ha, -⟩, rfl, rfl⟩ := h2
    exact h1.2.2 ha
  have := card_adj_pairs (G := H)
  rw [hdart, SimpleGraph.edgeFinset_card] at this
  rw [Nat.card_eq_fintype_card]
  omega

end MaxCut
