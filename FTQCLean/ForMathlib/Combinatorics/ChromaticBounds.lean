/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Combinatorics.PerfectGraph
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Degeneracy colouring and the Nordhaus–Gaddum inequalities

We use the colourings `PerfectGraph.Col G s k` of induced subgraphs `G[s]` and write
`χ(s) = ChromaticBounds.chi G s` for the least `k` with `G[s]` `k`-colourable.

**Theorem** (`ChromaticBounds.col_of_degenerate`; Szekeres and Wilf 1968). If every nonempty
`t ⊆ s` has a vertex with fewer than `k` neighbours in `t`, then `G[s]` is `k`-colourable: colour
`s - v` by induction, where `v` has fewer than `k` neighbours, and give `v` a free colour. In
particular a graph of maximum degree `Δ` is `(Δ + 1)`-colourable
(`ChromaticBounds.col_of_degree_le`).

**Theorem** (`ChromaticBounds.col_of_form`; Wilf 1967). If the adjacency form satisfies
`xᵀ A x ≤ μ ‖x‖²` for all real `x`, then `χ(G) ≤ ⌊μ⌋ + 1`: on the indicator of `t` the form counts
twice the edges inside `t`, so some vertex of `t` has at most `μ` neighbours in `t`.

**Theorem** (`ChromaticBounds.chi_add_chi_compl_le`, `ChromaticBounds.card_le_chi_mul_chi_compl`;
Nordhaus and Gaddum 1956). For every `s`,
`|s| ≤ χ_G(s) χ_{Gᶜ}(s)` and `χ_G(s) + χ_{Gᶜ}(s) ≤ |s| + 1`.

The first holds because colour classes of `G` are independent, so `|s| ≤ χ_G α_G`, and an
independent set of `G` is a clique of `Gᶜ`, so `α_G ≤ χ_{Gᶜ}`. For the second remove a vertex `v`:
both chromatic numbers grow by at most one, and if both grow then `v` has at least `χ_G(s - v)`
neighbours in `G` and at least `χ_{Gᶜ}(s - v)` in `Gᶜ`, which together number `|s| - 1`.

## References

* G. Szekeres and H. S. Wilf, *An inequality for the chromatic number of a graph*, J. Combin.
  Theory 4 (1968).
* H. S. Wilf, *The eigenvalues of a graph and its chromatic number*, J. London Math. Soc. 42
  (1967).
* E. A. Nordhaus and J. W. Gaddum, *On complementary graphs*, Amer. Math. Monthly 63 (1956).
-/

open Finset PerfectGraph

namespace ChromaticBounds

variable {V : Type*} {G : SimpleGraph V}

/-- A colouring of `s - v` extends to `s` if the neighbours of `v` in `s` are fewer than the
number of colours. -/
theorem col_insert [DecidableEq V] [DecidableRel G.Adj] {s : Finset V} {v : V} {k : ℕ}
    (h : Col G (s.erase v) k)
    (hdeg : #(s.filter (G.Adj v)) < k) : Col G s k := by
  obtain ⟨f, hfk, hf⟩ := h
  have hU : #((s.filter (G.Adj v)).image f) < k := card_image_le.trans_lt hdeg
  obtain ⟨j, hj, hjU⟩ : ∃ j ∈ range k, j ∉ (s.filter (G.Adj v)).image f := by
    by_contra hcon
    push Not at hcon
    have := card_le_card hcon
    rw [card_range] at this
    omega
  have hnb : ∀ w ∈ s, G.Adj v w → f w ≠ j := fun w hw hvw hfw =>
    hjU (mem_image.2 ⟨w, mem_filter.2 ⟨hw, hvw⟩, hfw⟩)
  refine ⟨Function.update f v j, fun u hu => ?_, fun u hu w hw huw => ?_⟩
  · by_cases huv : u = v
    · subst huv; simpa using mem_range.1 hj
    · rw [Function.update_of_ne huv]; exact hfk u (mem_erase.2 ⟨huv, hu⟩)
  · by_cases huv : u = v <;> by_cases hwv : w = v
    · subst huv; subst hwv; exact absurd huw G.irrefl
    · subst huv
      rw [Function.update_self, Function.update_of_ne hwv]
      exact (hnb w hw huw).symm
    · subst hwv
      rw [Function.update_self, Function.update_of_ne huv]
      exact hnb u hu huw.symm
    · rw [Function.update_of_ne huv, Function.update_of_ne hwv]
      exact hf u (mem_erase.2 ⟨huv, hu⟩) w (mem_erase.2 ⟨hwv, hw⟩) huw

theorem col_empty (k : ℕ) : Col G ∅ k := ⟨fun _ => 0, by simp, by simp⟩

/-- **Szekeres–Wilf.** If every nonempty `t ⊆ s` has a vertex with fewer than `k` neighbours in
`t`, then `G[s]` is `k`-colourable. -/
theorem col_of_degenerate [DecidableRel G.Adj] {k : ℕ} (s : Finset V)
    (h : ∀ t ⊆ s, t.Nonempty → ∃ v ∈ t, #(t.filter (G.Adj v)) < k) : Col G s k := by
  classical
  induction s using Finset.strongInduction with
  | H s ih =>
  rcases s.eq_empty_or_nonempty with rfl | hs
  · exact col_empty k
  obtain ⟨v, hv, hdeg⟩ := h s Subset.rfl hs
  have := ih (s.erase v) (erase_ssubset hv) fun t ht htne => h t (ht.trans (erase_subset _ _)) htne
  exact col_insert this hdeg

/-- A graph of maximum degree at most `Δ` is `(Δ + 1)`-colourable. -/
theorem col_of_degree_le [Fintype V] [DecidableRel G.Adj] {Δ : ℕ} (hΔ : ∀ v, G.degree v ≤ Δ)
    (s : Finset V) :
    Col G s (Δ + 1) := by
  classical
  refine col_of_degenerate s fun t _ ⟨v, hv⟩ => ⟨v, hv, ?_⟩
  calc #(t.filter (G.Adj v)) ≤ G.degree v := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        exact card_le_card fun w hw => (G.mem_neighborFinset v w).2 (mem_filter.1 hw).2
    _ < Δ + 1 := Nat.lt_succ_of_le (hΔ v)

variable (G)

/-- The chromatic number `χ(G[s])`. -/
noncomputable def chi (s : Finset V) : ℕ := sInf {k | Col G s k}

variable {G}

theorem col_card [Fintype V] (s : Finset V) : Col G s (Fintype.card V) :=
  ⟨fun v => Fintype.equivFin V v, fun v _ => (Fintype.equivFin V v).isLt,
    fun _ _ _ _ h heq => G.ne_of_adj h ((Fintype.equivFin V).injective (Fin.ext heq))⟩

theorem col_chi [Finite V] (s : Finset V) : Col G s (chi G s) := by
  have := Fintype.ofFinite V
  exact Nat.sInf_mem (s := {k | Col G s k}) ⟨_, col_card s⟩

theorem chi_le {s : Finset V} {k : ℕ} (h : Col G s k) : chi G s ≤ k := Nat.sInf_le h

theorem chi_empty : chi G ∅ = 0 := Nat.eq_zero_of_le_zero (chi_le (col_empty 0))

theorem card_filter_add_card_filter_compl [DecidableEq V] [DecidableRel G.Adj] (s : Finset V)
    {v : V} (hv : v ∈ s) :
    #(s.filter (G.Adj v)) + #(s.filter (Gᶜ.Adj v)) + 1 = #s := by
  have h1 : s.filter (G.Adj v) = (s.erase v).filter (G.Adj v) := by
    ext w
    simp only [mem_filter, mem_erase]
    exact ⟨fun ⟨hw, h⟩ => ⟨⟨(G.ne_of_adj h).symm, hw⟩, h⟩, fun ⟨⟨_, hw⟩, h⟩ => ⟨hw, h⟩⟩
  have h2 : s.filter (Gᶜ.Adj v) = (s.erase v).filter fun w => ¬ G.Adj v w := by
    ext w
    simp only [mem_filter, mem_erase, SimpleGraph.compl_adj]
    exact ⟨fun ⟨hw, hne, h⟩ => ⟨⟨Ne.symm hne, hw⟩, h⟩, fun ⟨⟨hne, hw⟩, h⟩ => ⟨hw, Ne.symm hne, h⟩⟩
  rw [h1, h2, card_filter_add_card_filter_not, card_erase_add_one hv]

/-- **Nordhaus–Gaddum, upper bound.** `χ_G(s) + χ_{Gᶜ}(s) ≤ |s| + 1`. -/
theorem chi_add_chi_compl_le [Finite V] (s : Finset V) : chi G s + chi Gᶜ s ≤ #s + 1 := by
  classical
  induction s using Finset.strongInduction with
  | H s ih =>
  rcases s.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
  · simp [chi_empty]
  have ih' := ih (s.erase v) (erase_ssubset hv)
  rw [card_erase_of_mem hv] at ih'
  have hsplit := card_filter_add_card_filter_compl (G := G) s hv
  have hsd : s \ {v} = s.erase v := sdiff_singleton_eq_erase v s
  have hind : ∀ H : SimpleGraph V, Ind H {v} := fun H => by simp [Ind]
  have hG1 : chi G s ≤ chi G (s.erase v) + 1 :=
    chi_le (col_of_sdiff (hind G) (by rw [hsd]; exact col_chi _))
  have hG2 : chi Gᶜ s ≤ chi Gᶜ (s.erase v) + 1 :=
    chi_le (col_of_sdiff (hind Gᶜ) (by rw [hsd]; exact col_chi _))
  by_cases ha : #(s.filter (G.Adj v)) < chi G (s.erase v)
  · have := chi_le (col_insert (col_chi (G := G) (s.erase v)) ha)
    omega
  by_cases hb : #(s.filter (Gᶜ.Adj v)) < chi Gᶜ (s.erase v)
  · have := chi_le (col_insert (col_chi (G := Gᶜ) (s.erase v)) hb)
    omega
  omega

/-- An independent set of `G` is a clique of `Gᶜ`, so it needs distinct colours in `Gᶜ`. -/
theorem alpha_le_chi_compl [Fintype V] [DecidableEq V] [DecidableRel G.Adj] (s : Finset V) :
    alpha G s ≤ chi Gᶜ s := by
  obtain ⟨t, hts, hti, htc⟩ := exists_indep (G := G) s
  obtain ⟨f, hfk, hf⟩ := col_chi (G := Gᶜ) s
  rw [← htc, ← card_range (chi Gᶜ s)]
  refine card_le_card_of_injOn f (fun u hu => mem_range.2 (hfk u (hts hu)))
    fun u hu w hw hfuw => ?_
  by_contra huw
  exact hf u (hts hu) w (hts hw) ((SimpleGraph.compl_adj G u w).2 ⟨huw, hti u hu w hw⟩) hfuw

/-- **Nordhaus–Gaddum, lower bound.** `|s| ≤ χ_G(s) χ_{Gᶜ}(s)`. -/
theorem card_le_chi_mul_chi_compl [Finite V] (s : Finset V) : #s ≤ chi G s * chi Gᶜ s := by
  classical
  have := Fintype.ofFinite V
  exact (card_le_of_col (col_chi s)).trans (Nat.mul_le_mul_left _ (alpha_le_chi_compl s))

/-- Consequently `4 |s| ≤ (χ_G + χ_{Gᶜ})²` and `4 χ_G χ_{Gᶜ} ≤ (|s| + 1)²`. -/
theorem nordhaus_gaddum [Finite V] (s : Finset V) :
    4 * #s ≤ (chi G s + chi Gᶜ s) ^ 2 ∧ 4 * (chi G s * chi Gᶜ s) ≤ (#s + 1) ^ 2 := by
  have h1 := card_le_chi_mul_chi_compl (G := G) s
  have h2 := chi_add_chi_compl_le (G := G) s
  set a := chi G s
  set b := chi Gᶜ s
  constructor
  · nlinarith [sq_nonneg ((a : ℤ) - b)]
  · have : (a + b) ^ 2 ≤ (#s + 1) ^ 2 := Nat.pow_le_pow_left h2 2
    nlinarith [sq_nonneg ((a : ℤ) - b)]

/-! ### Wilf's spectral bound -/


/-- The adjacency form on the indicator vector of `t` counts the ordered edges inside `t`. -/
theorem form_ind [Fintype V] [DecidableEq V] [DecidableRel G.Adj] (t : Finset V) :
    ∑ u, ∑ v, (if G.Adj u v then (if u ∈ t then (1:ℝ) else 0) * (if v ∈ t then 1 else 0)
      else 0) = ∑ u ∈ t, ((#(t.filter (G.Adj u)) : ℕ) : ℝ) := by
  simp only [mul_ite, mul_one, mul_zero, sum_ite, sum_const_zero, add_zero,
    sum_const, nsmul_eq_mul, filter_filter]
  rw [← sum_subset (subset_univ t) fun x _ hx => by simp [hx]]
  refine sum_congr rfl fun u hu => ?_
  congr 2
  ext a
  simp [hu, and_comm]

/-- **Wilf's bound.** If the adjacency form satisfies `xᵀ A x ≤ μ ‖x‖²` (so `μ` bounds the
largest adjacency eigenvalue), then `G` is `(⌊μ⌋ + 1)`-colourable. -/
theorem col_of_form [Fintype V] [DecidableRel G.Adj] {μ : ℝ}
    (h : ∀ x : V → ℝ, ∑ u, ∑ v, (if G.Adj u v then x u * x v else 0) ≤ μ * ∑ v, x v ^ 2)
    (s : Finset V) : Col G s (⌊μ⌋₊ + 1) := by
  classical
  refine col_of_degenerate s fun t _ ht => ?_
  have h1 := h fun v => if v ∈ t then 1 else 0
  rw [form_ind] at h1
  have h2 : ∑ v, (if v ∈ t then (1:ℝ) else 0) ^ 2 = ∑ _u ∈ t, (1 : ℝ) := by
    simp [ite_pow]
  rw [h2, mul_sum] at h1
  simp only [mul_one] at h1
  obtain ⟨u, hu, hle⟩ := exists_le_of_sum_le ht h1
  exact ⟨u, hu, Nat.lt_succ_of_le (Nat.le_floor (by simpa using hle))⟩

end ChromaticBounds
