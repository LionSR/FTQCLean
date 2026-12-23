/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# The Caro–Wei bound on the independence number

**Theorem** (`CaroWei.exists_isIndepSet`, Caro 1979, Wei 1981). Every finite graph has an
independent set of size at least `∑_v 1 / (deg v + 1)`.

**Proof (greedy).** Pick a vertex `v` of minimum degree, put it in the set and delete its closed
neighbourhood `N[v]`. The `deg v + 1` deleted vertices contribute at most
`(deg v + 1) / (deg v + 1) = 1` to the sum, since their degrees are at least `deg v`, and the
degrees of the remaining vertices only drop (`CaroWei.exists_indep_subset`).

**Corollaries.**

* **Average degree** (`CaroWei.exists_isIndepSet_sq`): by Cauchy–Schwarz,
  `∑ 1 / (deg v + 1) ≥ n² / (2 |E| + n)`, so `α(G) ≥ n / (d̄ + 1)` for average degree `d̄`.
* **Turán's bound** (`CaroWei.card_edges_le_of_cliqueFree`): applied to the complement, a graph
  without a clique on `r + 1` vertices has at most `(1 - 1 / r) n² / 2` edges.

## References

* Y. Caro, *New results on the independence number*, Tech. report, Tel Aviv Univ. (1979).
* V. K. Wei, *A lower bound on the stability number of a simple graph*, Bell Labs memo (1981).
* N. Alon and J. H. Spencer, *The Probabilistic Method*, 4th ed., Wiley (2016), §6.
-/

open Finset

namespace CaroWei

variable {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The degree of `v` inside the vertex set `s`. -/
def degIn (s : Finset V) (v : V) : ℕ := #(s.filter (G.Adj v))

theorem degIn_mono {s t : Finset V} (h : s ⊆ t) (v : V) : degIn G s v ≤ degIn G t v :=
  card_le_card (filter_subset_filter _ h)

/-- **Greedy step**, in any vertex set `s`. -/
theorem exists_indep_subset (s : Finset V) :
    ∃ I ⊆ s, G.IsIndepSet (I : Set V) ∧
      ∑ v ∈ s, (1 : ℝ) / (degIn G s v + 1) ≤ #I := by
  classical
  induction s using Finset.strongInduction with
  | H s ih =>
  rcases s.eq_empty_or_nonempty with rfl | hs
  · exact ⟨∅, subset_refl _, by simp [SimpleGraph.IsIndepSet], by simp⟩
  obtain ⟨v, hv, hmin⟩ := exists_min_image s (degIn G s) hs
  set N := insert v (s.filter (G.Adj v)) with hN
  have hNs : N ⊆ s := insert_subset hv (filter_subset _ _)
  have hvN : v ∉ s.filter (G.Adj v) := fun h => G.irrefl (mem_filter.mp h).2
  have hNcard : #N = degIn G s v + 1 := by rw [hN, card_insert_of_notMem hvN]; rfl
  set s' := s \ N
  have hss' : s' ⊂ s := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨sdiff_subset, fun h => ?_⟩
    have : v ∈ s' := by rw [h]; exact hv
    exact (mem_sdiff.mp this).2 (mem_insert_self _ _)
  obtain ⟨I', hI's, hI', hsum'⟩ := ih s' hss'
  have hvI' : v ∉ I' := fun h => (mem_sdiff.mp (hI's h)).2 (mem_insert_self _ _)
  have hnadj : ∀ w ∈ I', ¬ G.Adj v w := fun w hw hadj =>
    (mem_sdiff.mp (hI's hw)).2 (mem_insert_of_mem (mem_filter.mpr
      ⟨(mem_sdiff.mp (hI's hw)).1, hadj⟩))
  refine ⟨insert v I', insert_subset hv (hI's.trans sdiff_subset), ?_, ?_⟩
  · rw [coe_insert, SimpleGraph.IsIndepSet, Set.pairwise_insert]
    refine ⟨hI', fun w hw _ => ⟨hnadj w hw, fun h => hnadj w hw h.symm⟩⟩
  · rw [card_insert_of_notMem hvI', Nat.cast_add, Nat.cast_one, ← sum_sdiff hNs]
    have h1 : ∑ u ∈ N, (1 : ℝ) / (degIn G s u + 1) ≤ 1 := by
      calc ∑ u ∈ N, (1 : ℝ) / (degIn G s u + 1) ≤ ∑ _u ∈ N, (1 : ℝ) / (degIn G s v + 1) :=
            sum_le_sum fun u hu => one_div_le_one_div_of_le
              (a := (degIn G s v : ℝ) + 1) (by positivity)
              (by exact_mod_cast Nat.add_le_add_right (hmin u (hNs hu)) 1)
        _ = 1 := by
            rw [sum_const, hNcard, nsmul_eq_mul]
            push_cast
            field_simp
    have h2 : ∑ u ∈ s', (1 : ℝ) / (degIn G s u + 1) ≤ ∑ u ∈ s', (1 : ℝ) / (degIn G s' u + 1) :=
      sum_le_sum fun u _ => one_div_le_one_div_of_le (a := (degIn G s' u : ℝ) + 1)
        (by positivity)
        (by exact_mod_cast Nat.add_le_add_right (degIn_mono G sdiff_subset u) 1)
    linarith

/-- **Caro–Wei.** Every finite graph has an independent set of size at least
`∑_v 1 / (deg v + 1)`. -/
theorem exists_isIndepSet [Fintype V] :
    ∃ I : Finset V, G.IsIndepSet (I : Set V) ∧ ∑ v, (1 : ℝ) / (G.degree v + 1) ≤ #I := by
  obtain ⟨I, -, hI, hsum⟩ := exists_indep_subset G univ
  refine ⟨I, hI, le_of_eq_of_le (sum_congr rfl fun v _ => ?_) hsum⟩
  rw [degIn, ← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter]

/-- **Average-degree form.** There is an independent set of size at least `n² / (2|E| + n)`. -/
theorem exists_isIndepSet_sq [Fintype V] :
    ∃ I : Finset V, G.IsIndepSet (I : Set V) ∧
      (Fintype.card V : ℝ) ^ 2 / (2 * #G.edgeFinset + Fintype.card V) ≤ #I := by
  obtain ⟨I, hI, hsum⟩ := exists_isIndepSet G
  refine ⟨I, hI, le_trans ?_ hsum⟩
  have h := sq_sum_div_le_sum_sq_div univ (fun _ => (1 : ℝ))
    (g := fun v => (G.degree v : ℝ) + 1) fun v _ => Nat.cast_add_one_pos _
  simp only [sum_const, card_univ, nsmul_eq_mul, mul_one, one_pow] at h
  have hdeg : ∑ v, ((G.degree v : ℝ) + 1) = 2 * #G.edgeFinset + Fintype.card V := by
    rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one]
    exact_mod_cast congrArg (· + Fintype.card V) G.sum_degrees_eq_twice_card_edges
  rw [hdeg] at h
  exact h

/-- **Turán's bound via Caro–Wei.** A graph on `n` vertices with no clique on `r + 1` vertices
has at most `(1 - 1/r) n² / 2` edges: `2 r |E| ≤ (r - 1) n²`. -/
theorem card_edges_le_of_cliqueFree [Fintype V] {r : ℕ} (hG : G.CliqueFree (r + 1)) :
    2 * r * #G.edgeFinset ≤ (r - 1) * Fintype.card V ^ 2 := by
  classical
  set n := Fintype.card V
  rcases isEmpty_or_nonempty V with hV | ⟨⟨v0⟩⟩
  · have he : #G.edgeFinset = 0 :=
      Nat.le_zero.mp (by simpa [Fintype.card_eq_zero] using G.card_edgeFinset_le_card_choose_two)
    rw [he]; simp
  obtain ⟨I, hI, hsum⟩ := exists_isIndepSet Gᶜ
  rw [SimpleGraph.isIndepSet_compl] at hI
  -- the clique `I` has at most `r` vertices
  have hIr : #I ≤ r := by
    by_contra! h
    obtain ⟨t, htI, ht⟩ := exists_subset_card_eq (show r + 1 ≤ #I by omega)
    exact hG t ⟨hI.subset (by exact_mod_cast htI), ht⟩
  have hdeg : ∀ v, ((Gᶜ.degree v : ℕ) : ℝ) + 1 = n - G.degree v := by
    intro v
    have h1 := G.degree_lt_card_verts v
    rw [SimpleGraph.degree_compl]
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast; ring
  have hpos : ∀ v, (0 : ℝ) < n - G.degree v := fun v => by
    rw [← hdeg]; positivity
  have h := sq_sum_div_le_sum_sq_div univ (fun _ => (1 : ℝ))
    (g := fun v => (n : ℝ) - G.degree v) fun v _ => hpos v
  simp only [sum_const, card_univ, nsmul_eq_mul, mul_one, one_pow] at h
  have hsumg : ∑ v, ((n : ℝ) - G.degree v) = (n : ℝ) ^ 2 - 2 * #G.edgeFinset := by
    rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
    have := G.sum_degrees_eq_twice_card_edges
    have h' : ∑ v, (G.degree v : ℝ) = 2 * #G.edgeFinset := by exact_mod_cast this
    rw [h']; ring
  rw [hsumg] at h
  have hsum' : ∑ v, (1 : ℝ) / (n - G.degree v) ≤ r := by
    calc ∑ v, (1 : ℝ) / (n - G.degree v) = ∑ v, (1 : ℝ) / (Gᶜ.degree v + 1) :=
          sum_congr rfl fun v _ => by rw [hdeg]
      _ ≤ #I := hsum
      _ ≤ r := by exact_mod_cast hIr
  have hden : (0 : ℝ) < (n : ℝ) ^ 2 - 2 * #G.edgeFinset := by
    rw [← hsumg]
    exact sum_pos (fun v _ => hpos v) ⟨v0, mem_univ _⟩
  have key : (n : ℝ) ^ 2 ≤ r * ((n : ℝ) ^ 2 - 2 * #G.edgeFinset) := by
    have := h.trans hsum'
    rwa [div_le_iff₀ hden] at this
  have hn : (0 : ℝ) < n := by
    have : Nonempty V := ⟨v0⟩
    exact_mod_cast Fintype.card_pos (α := V)
  have hr : 1 ≤ r := by
    by_contra! hr
    have : r = 0 := by omega
    subst this
    simp only [Nat.cast_zero, zero_mul] at key
    nlinarith
  have h2 : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by rw [Nat.cast_sub hr]; simp
  have h3 : (2 * r * #G.edgeFinset : ℝ) ≤ ((r : ℝ) - 1) * n ^ 2 := by nlinarith
  have h4 : ((2 * r * #G.edgeFinset : ℕ) : ℝ) ≤ (((r - 1) * n ^ 2 : ℕ) : ℝ) := by
    push_cast [h2]; linarith
  exact_mod_cast h4

end CaroWei
