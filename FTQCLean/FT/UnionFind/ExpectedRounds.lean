/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Counting.UnionFindTail
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Expected growth time of the union-find decoder, and degree bounds

`UnionFind.prob_uf_rounds_le` bounds the tail of the number of rounds of growth by half-edges. Here
the tail is summed. The random variable is the *worst case over the fault set*: `maxRounds Φ` is
the largest number of rounds for an error and an erasure inside the fault set `Φ`.

## Main statements

* `UnionFind.card_neighborFinset_edgeGraph_le`: if at most `D` edges end at every vertex that is not
  open, every edge is adjacent to at most `2 (D - 1)` others.
* `UnionFind.sum_mul_maxRounds_le`: the expected number of rounds is at most
  `3 k + 3 |E|/(eΔ) · r^(k + 1) / (1 - r)^2` for every `k`.
* `UnionFind.expected_rounds_le_log`: for rates `p ≤ (4eΔ)⁻⁴` the expected number of rounds is at
  most `6 + 3 log₂ |E|`.

## Comparison with the source

Yoshida, Lake and Yamasaki, arXiv:2602.20238, Theorem 2, bound the mean parallel runtime of the
union-find decoder by `exp O(log log n · log log log n)`. Here only the number of rounds of growth
is bounded, by `O(log n)`; a running time is not formalized.
-/

open Finset Peeling

namespace UnionFind

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable {ends : E → V × V} {O : V → Prop} [DecidablePred O]

/-! ### The degree of the edge graph -/

omit [Fintype V] [DecidablePred O] [DecidableEq E] in
/-- If at most `D` edges end at every vertex that is not open, every edge is adjacent to at most
`2 (D - 1)` other edges. -/
theorem card_neighborFinset_edgeGraph_le [DecidableRel (edgeGraph ends O).Adj] {D : ℕ}
    (hD : ∀ v, ¬ O v → #(univ.filter fun e => (ends e).1 = v ∨ (ends e).2 = v) ≤ D) (e : E) :
    #((edgeGraph ends O).neighborFinset e) ≤ 2 * (D - 1) := by
  classical
  let N : V → Finset E := fun v =>
    if O v then ∅ else (univ.filter fun f => (ends f).1 = v ∨ (ends f).2 = v).erase e
  have hN : ∀ v, ((ends e).1 = v ∨ (ends e).2 = v) → #(N v) ≤ D - 1 := by
    intro v hv
    simp only [N]
    split_ifs with h
    · simp
    · rw [card_erase_of_mem (by simpa using hv)]
      exact Nat.sub_le_sub_right (hD v h) 1
  have hsub : (edgeGraph ends O).neighborFinset e ⊆ N (ends e).1 ∪ N (ends e).2 := by
    intro f hf
    rw [SimpleGraph.mem_neighborFinset] at hf
    obtain ⟨hne, w, hw, h1, h2⟩ := hf
    rw [mem_union]
    have key : f ∈ N w := by
      simp only [N, hw, ite_false, mem_erase, mem_filter, mem_univ, true_and]
      exact ⟨hne.symm, h2⟩
    rcases h1 with h | h
    · exact Or.inl (h ▸ key)
    · exact Or.inr (h ▸ key)
  have h1 := hN _ (Or.inl rfl)
  have h2 := hN _ (Or.inr rfl)
  have h3 := (card_le_card hsub).trans (card_union_le _ _)
  omega

/-! ### The expected number of rounds -/

open Classical in
variable (ends O) in
/-- The largest number of rounds of growth for an error and an erasure inside the fault set
`Φ`. -/
noncomputable def maxRounds (Φ : Finset E) : ℕ :=
  (univ.filter fun x : (E → F2) × Finset E => faults x.1 x.2 ⊆ Φ).sup
    fun x => rounds ends O x.1 x.2

theorem lt_maxRounds_iff {Φ : Finset E} {t : ℕ} :
    t < maxRounds ends O Φ ↔ ∃ z ε, faults z ε ⊆ Φ ∧ t < rounds ends O z ε := by
  classical
  simp [maxRounds, Finset.lt_sup_iff]

theorem rounds_le_maxRounds {Φ : Finset E} {z : E → F2} {ε : Finset E} (h : faults z ε ⊆ Φ) :
    rounds ends O z ε ≤ maxRounds ends O Φ := by
  by_contra hlt
  exact lt_irrefl _ (lt_maxRounds_iff.2 ⟨z, ε, h, not_le.1 hlt⟩)

omit [DecidableEq E] in
/-- **Summing a tail**: a random variable `R` with `P(R > t) ≤ a r^(t/3 + 1)` has expectation at
most `3 k + 3 a r^(k + 1) / (1 - r)` for every `k`. -/
theorem sum_mul_le_of_tail {w : Finset E → ℝ} (hw0 : ∀ Φ, 0 ≤ w Φ) (hw1 : ∑ Φ, w Φ = 1)
    (R : Finset E → ℕ) {a r : ℝ} (ha : 0 ≤ a) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (htail : ∀ t, ∑ Φ with t < R Φ, w Φ ≤ a * r ^ (t / 3 + 1)) (k : ℕ) :
    ∑ Φ, w Φ * R Φ ≤ 3 * k + 3 * (a * r ^ (k + 1) / (1 - r)) := by
  classical
  obtain ⟨n, hn⟩ : ∃ n, ∀ Φ, R Φ ≤ 3 * k + 3 * n :=
    ⟨univ.sup R, fun Φ => by have := le_sup (f := R) (mem_univ Φ); omega⟩
  have h1 : ∀ Φ, w Φ * R Φ = ∑ t ∈ range (3 * k + 3 * n), if t < R Φ then w Φ else 0 := by
    intro Φ
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
    congr 2
    rw [show (range (3 * k + 3 * n)).filter (· < R Φ) = range (R Φ) by
      ext t; have := hn Φ; simp only [mem_filter, mem_range]; omega, card_range]
  have h2 : ∑ Φ, w Φ * R Φ = ∑ t ∈ range (3 * k + 3 * n), ∑ Φ with t < R Φ, w Φ := by
    rw [sum_congr rfl fun Φ _ => h1 Φ, sum_comm]
    exact sum_congr rfl fun t _ => (sum_filter _ _).symm
  have h3 : ∑ t ∈ range (3 * k), ∑ Φ with t < R Φ, w Φ ≤ 3 * k := by
    refine (sum_le_sum fun t _ => (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      fun Φ _ _ => hw0 Φ).trans hw1.le).trans ?_
    simp
  have h4 : ∀ n : ℕ, ∑ t ∈ range (3 * n), ∑ Φ with 3 * k + t < R Φ, w Φ ≤
      3 * (a * r ^ (k + 1)) * ∑ j ∈ range n, r ^ j := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show 3 * (n + 1) = 3 * n + 1 + 1 + 1 by ring, sum_range_succ, sum_range_succ,
        sum_range_succ, sum_range_succ (fun j => r ^ j)]
      have hb : ∀ i < 3, ∑ Φ with 3 * k + (3 * n + i) < R Φ, w Φ ≤
          a * r ^ (k + 1) * r ^ n := by
        intro i hi
        refine (htail _).trans_eq ?_
        rw [show (3 * k + (3 * n + i)) / 3 + 1 = k + 1 + n by omega, pow_add r (k + 1) n]
        ring
      have b0 := hb 0 (by norm_num)
      have b1 := hb 1 (by norm_num)
      have b2 := hb 2 (by norm_num)
      simp only [add_zero] at b0
      rw [add_assoc (3 * n) 1 1]
      linarith
  rw [h2, sum_range_add]
  refine add_le_add h3 ((h4 n).trans ?_)
  have h5 : ∑ j ∈ range n, r ^ j ≤ 1 / (1 - r) := by
    rw [le_div_iff₀ (by linarith), geom_sum_mul_neg]
    linarith [pow_nonneg hr0 n]
  calc 3 * (a * r ^ (k + 1)) * ∑ j ∈ range n, r ^ j
      ≤ 3 * (a * r ^ (k + 1)) * (1 / (1 - r)) := mul_le_mul_of_nonneg_left h5 (by positivity)
    _ = _ := by ring

variable [DecidableRel (edgeGraph ends O).Adj]

/-- **The expected number of rounds of growth.** Under the hypotheses of `prob_uf_rounds_le`, the
expectation of the largest number of rounds for an error and an erasure inside the fault set is at
most `3 k + 3 |E|/(eΔ) · r^(k + 1) / (1 - r)^2`, for every `k`. -/
theorem sum_mul_maxRounds_le {Δ : ℕ} (hΔ : ∀ e, #((edgeGraph ends O).neighborFinset e) ≤ Δ)
    (hΔ1 : 1 ≤ Δ) {w : Finset E → ℝ} {p q : ℝ} (h : IsLocalStochastic w (fun _ => p))
    (hp0 : 0 ≤ p) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hpq : p ≤ q ^ 4)
    (hr : 2 * Real.exp 1 * (Δ : ℝ) * q < 1) (k : ℕ) :
    ∑ Φ, w Φ * maxRounds ends O Φ ≤
      3 * k + 3 * ((Fintype.card E : ℝ) / (Real.exp 1 * (Δ : ℝ)) *
        (2 * Real.exp 1 * (Δ : ℝ) * q) ^ (k + 1) / (1 - 2 * Real.exp 1 * (Δ : ℝ) * q) ^ 2) := by
  classical
  have h1 : 0 < 1 - 2 * Real.exp 1 * (Δ : ℝ) * q := by linarith
  refine (sum_mul_le_of_tail h.nonneg h.sum_eq_one (maxRounds ends O)
    (a := (Fintype.card E : ℝ) / (Real.exp 1 * (Δ : ℝ)) / (1 - 2 * Real.exp 1 * (Δ : ℝ) * q))
    (by positivity) (by positivity) hr (fun t => ?_) k).trans_eq ?_
  · have := prob_uf_rounds_le hΔ hΔ1 h hp0 hq0 hq1 hpq hr t
    simp only [lt_maxRounds_iff]
    refine le_trans (le_of_eq ?_) (this.trans_eq (by ring))
    congr!
  · field_simp

/-- **The expected number of rounds of growth is logarithmic.** For local stochastic faults of rate
`p ≤ (4eΔ)⁻⁴` on a graph with at most `N ≥ 1` edges, the expectation of the largest number of
rounds of growth for an error and an erasure inside the fault set is at most `6 + 3 log₂ N`. -/
theorem expected_rounds_le_log {Δ : ℕ} (hΔ : ∀ e, #((edgeGraph ends O).neighborFinset e) ≤ Δ)
    (hΔ1 : 1 ≤ Δ) {w : Finset E → ℝ} {p : ℝ} (h : IsLocalStochastic w (fun _ => p))
    (hp0 : 0 ≤ p) (hp : p ≤ (1 / (4 * Real.exp 1 * (Δ : ℝ))) ^ 4) {N : ℕ}
    (hN : 1 ≤ N) (hE : Fintype.card E ≤ N) :
    ∑ Φ, w Φ * maxRounds ends O Φ ≤ 6 + 3 * Real.logb 2 N := by
  have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hΔ' : (1 : ℝ) ≤ Δ := by exact_mod_cast hΔ1
  have heΔ : 2 ≤ Real.exp 1 * (Δ : ℝ) := by nlinarith
  have hr : 2 * Real.exp 1 * (Δ : ℝ) * (1 / (4 * Real.exp 1 * (Δ : ℝ))) = 1 / 2 := by
    field_simp; norm_num
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  set k := ⌈Real.logb 2 N⌉₊ with hk
  have hk1 : (k : ℝ) < Real.logb 2 N + 1 :=
    Nat.ceil_lt_add_one (Real.logb_nonneg one_lt_two hN')
  have hk2 : (Fintype.card E : ℝ) ≤ 2 ^ k := by
    refine (Nat.cast_le.2 hE).trans ?_
    rw [← Real.rpow_natCast, ← Real.logb_le_iff_le_rpow one_lt_two (by linarith)]
    exact Nat.le_ceil _
  refine (sum_mul_maxRounds_le hΔ hΔ1 h hp0 (q := 1 / (4 * Real.exp 1 * (Δ : ℝ))) (by positivity)
    ?_ hp (by rw [hr]; norm_num) k).trans ?_
  · rw [div_le_one (by positivity)]; linarith
  rw [hr]
  have h1 : (Fintype.card E : ℝ) / (Real.exp 1 * (Δ : ℝ)) ≤ 2 ^ k / 2 :=
    div_le_div₀ (by positivity) hk2 (by norm_num) heΔ
  have h2 : (Fintype.card E : ℝ) / (Real.exp 1 * (Δ : ℝ)) * (1 / 2) ^ (k + 1) ≤ 1 / 4 := by
    refine (mul_le_mul_of_nonneg_right h1 (by positivity)).trans_eq ?_
    rw [pow_succ, one_div, inv_pow]
    field_simp
    norm_num
  have h3 : (Fintype.card E : ℝ) / (Real.exp 1 * (Δ : ℝ)) * (1 / 2) ^ (k + 1) / (1 - 1 / 2) ^ 2 ≤
      1 := by
    rw [div_le_one (by norm_num)]
    exact h2.trans_eq (by norm_num)
  linarith

end UnionFind
