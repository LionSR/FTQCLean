/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# The Erdős–Gallai and Gale–Ryser inequalities (necessity)

**Theorem** (`ErdosGallai.erdos_gallai`; Erdős–Gallai 1960). In a simple graph, every set `S`
of `k` vertices satisfies
`∑_{v ∈ S} deg v ≤ k (k - 1) + ∑_{v ∉ S} min(deg v, k)`.

Taking `S` to be the `k` vertices of largest degree gives the classical condition on a sorted
degree sequence `d₁ ≥ ⋯ ≥ dₙ`: `∑_{i ≤ k} dᵢ ≤ k(k-1) + ∑_{i > k} min(dᵢ, k)`.

**Proof.** Split each degree of `v ∈ S` into neighbours inside `S` (at most `k - 1`, no loops)
and neighbours outside `S`. Double counting the edges between `S` and its complement, the
latter total is `∑_{w ∉ S} |N(w) ∩ S|`, and `|N(w) ∩ S| ≤ min(deg w, k)`.

**Theorem** (`ErdosGallai.gale_ryser`; Gale 1957, Ryser 1957). For a bipartite relation
`r ⊆ α × β` and any `k` left vertices `S`, `∑_{u ∈ S} deg u ≤ ∑_{v ∈ β} min(deg v, k)`.

## References

* P. Erdős, T. Gallai, *Gráfok előírt fokú pontokkal*, Mat. Lapok 11 (1960).
* D. Gale, *A theorem on flows in networks*, Pacific J. Math. 7 (1957).
* H. J. Ryser, *Combinatorial properties of matrices of zeros and ones*, Canad. J. Math. 9
  (1957).
-/

open Finset

namespace ErdosGallai

section Bipartite

variable {α β : Type*} (r : α → β → Prop) [∀ a b, Decidable (r a b)]

/-- Double counting edges between `S` and `T`. -/
theorem sum_card_filter_comm (S : Finset α) (T : Finset β) :
    ∑ u ∈ S, #{v ∈ T | r u v} = ∑ v ∈ T, #{u ∈ S | r u v} := by
  simp only [card_filter]
  exact sum_comm

/-- **Gale–Ryser inequality** (necessity). -/
theorem gale_ryser [Fintype α] [Fintype β] (S : Finset α) :
    ∑ u ∈ S, #{v | r u v} ≤ ∑ v, min #{u | r u v} #S := by
  rw [sum_card_filter_comm r S univ]
  refine sum_le_sum fun v _ => le_min ?_ (card_filter_le _ _)
  exact card_le_card (filter_subset_filter _ (subset_univ S))

end Bipartite

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

omit [DecidableEq V] in
theorem degree_eq (v : V) : G.degree v = #{w | G.Adj v w} := by
  rw [← G.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]

theorem card_filter_split (S : Finset V) (v : V) :
    #{w | G.Adj v w} = #{w ∈ S | G.Adj v w} + #{w ∈ Sᶜ | G.Adj v w} := by
  rw [← card_union_of_disjoint (disjoint_filter_filter disjoint_compl_right), ← filter_union,
    union_compl]

omit [Fintype V] [DecidableEq V] in
theorem card_inside_le (S : Finset V) (v : V) (hv : v ∈ S) :
    #{w ∈ S | G.Adj v w} ≤ #S - 1 := by
  classical
  rw [← card_erase_of_mem hv]
  refine card_le_card fun w hw => ?_
  rw [mem_filter] at hw
  exact mem_erase.mpr ⟨fun h => by subst h; exact G.irrefl hw.2, hw.1⟩

/-- **Erdős–Gallai inequality** (necessity), set form. -/
theorem erdos_gallai (S : Finset V) :
    ∑ v ∈ S, G.degree v ≤ #S * (#S - 1) + ∑ v ∈ Sᶜ, min (G.degree v) #S := by
  simp only [degree_eq, card_filter_split G S]
  rw [sum_add_distrib]
  refine add_le_add ?_ ?_
  · calc ∑ v ∈ S, #{w ∈ S | G.Adj v w} ≤ ∑ _v ∈ S, (#S - 1) :=
          sum_le_sum fun v hv => card_inside_le G S v hv
      _ = #S * (#S - 1) := by rw [sum_const, smul_eq_mul]
  · rw [sum_card_filter_comm G.Adj S Sᶜ]
    refine sum_le_sum fun w _ => le_min ?_ (card_filter_le _ _)
    calc #{u ∈ S | G.Adj u w} = #{u ∈ S | G.Adj w u} := by simp only [G.adj_comm]
      _ ≤ #{u | G.Adj w u} := card_le_card (filter_subset_filter _ (subset_univ S))
      _ = #{u ∈ S | G.Adj w u} + #{u ∈ Sᶜ | G.Adj w u} := card_filter_split G S w

end ErdosGallai
