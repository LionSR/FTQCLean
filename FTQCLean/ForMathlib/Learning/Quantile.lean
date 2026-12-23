/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Quantile regression: the pinball loss is minimized at a quantile

For `τ ∈ (0, 1)` the **pinball (check) loss** is `ρ_τ(u) = τ u` for `u ≥ 0` and `(τ - 1) u` for
`u < 0`. For data `x₁, …, x_n`, call `c` a **`τ`-quantile** if at most `τ n` points lie strictly
below `c` and at most `(1 - τ) n` strictly above.

* `Quantile.isMin_of_isQuantile`: every `τ`-quantile minimizes the empirical risk
  `c ↦ ∑ᵢ ρ_τ(xᵢ - c)`.
* `Quantile.exists_isQuantile`: a `τ`-quantile exists among the data points.
* `Quantile.median_isMin`: the case `τ = 1/2`: a median minimizes `∑ᵢ |xᵢ - c|`.
* `Quantile.sum_sq_eq` / `Quantile.mean_isMin`: for comparison, the mean minimizes the squared
  loss, with `∑ (xᵢ - c)² = ∑ (xᵢ - x̄)² + n (c - x̄)²`.

**Proof.** `c ↦ ρ_τ(x - c)` is convex and piecewise linear with slopes `-τ` and `1 - τ`; moving
`c` to the right by `δ` changes the risk by at least `δ ((1 - τ) #{xᵢ ≤ c} - τ #{xᵢ > c})`,
which is nonnegative at a quantile, and symmetrically to the left.

## References

* R. Koenker, G. Bassett, *Regression quantiles*, Econometrica 46 (1978), 33–50.
-/

open Finset

namespace Quantile

/-- The pinball loss. -/
noncomputable def rho (τ u : ℝ) : ℝ := if 0 ≤ u then τ * u else (τ - 1) * u

theorem rho_half (u : ℝ) : rho (1 / 2) u = |u| / 2 := by
  unfold rho
  split_ifs with h
  · rw [abs_of_nonneg h]; ring
  · rw [abs_of_neg (not_le.1 h)]; ring

/-- Moving right: `ρ(x - d) - ρ(x - c) ≥ (d - c) · slope`. -/
theorem rho_right (τ x : ℝ) {c d : ℝ} (hcd : c ≤ d) :
    (d - c) * (if x ≤ c then 1 - τ else -τ) ≤ rho τ (x - d) - rho τ (x - c) := by
  unfold rho
  split_ifs <;> nlinarith

/-- Moving left: `ρ(x - d) - ρ(x - c) ≥ (c - d) · slope`. -/
theorem rho_left (τ x : ℝ) {c d : ℝ} (hdc : d ≤ c) :
    (c - d) * (if c ≤ x then τ else τ - 1) ≤ rho τ (x - d) - rho τ (x - c) := by
  unfold rho
  split_ifs <;> nlinarith

variable {ι : Type*} [Fintype ι]

theorem card_split (p : ι → Prop) [DecidablePred p] :
    (#{i | p i} : ℝ) + #{i | ¬p i} = Fintype.card ι := by
  rw [← Nat.cast_add, card_filter_add_card_filter_not, card_univ]

/-- The empirical pinball risk. -/
noncomputable def risk (τ : ℝ) (x : ι → ℝ) (c : ℝ) : ℝ := ∑ i, rho τ (x i - c)

/-- `c` is a `τ`-quantile of the data. -/
def IsQuantile (τ : ℝ) (x : ι → ℝ) (c : ℝ) : Prop :=
  (#{i | x i < c} : ℝ) ≤ τ * Fintype.card ι ∧ (#{i | c < x i} : ℝ) ≤ (1 - τ) * Fintype.card ι

/-- **Quantiles minimize the pinball risk.** -/
theorem isMin_of_isQuantile {τ : ℝ} (h0 : 0 ≤ τ) {x : ι → ℝ} {c : ℝ}
    (hc : IsQuantile τ x c) (d : ℝ) : risk τ x c ≤ risk τ x d := by
  classical
  have hn := card_split fun i => x i ≤ c
  have hn' := card_split fun i => c ≤ x i
  simp only [not_le] at hn hn'
  rcases le_total c d with hcd | hdc
  · have key := sum_le_sum fun i (_ : i ∈ univ) => rho_right τ (x i) hcd
    rw [← mul_sum, sum_ite, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, sum_sub_distrib]
      at key
    simp only [risk]
    have : 0 ≤ (d - c) * (#{i | x i ≤ c} * (1 - τ) + #{i | ¬x i ≤ c} * -τ) := by
      refine mul_nonneg (by linarith) ?_
      simp only [not_le] at *
      nlinarith [hc.2]
    simp only [not_le] at key this
    linarith
  · have key := sum_le_sum fun i (_ : i ∈ univ) => rho_left τ (x i) hdc
    rw [← mul_sum, sum_ite, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, sum_sub_distrib]
      at key
    simp only [risk]
    have : 0 ≤ (c - d) * (#{i | c ≤ x i} * τ + #{i | ¬c ≤ x i} * (τ - 1)) := by
      refine mul_nonneg (by linarith) ?_
      simp only [not_le] at *
      nlinarith [hc.1]
    simp only [not_le] at key this
    linarith

/-- **A `τ`-quantile exists** (and can be taken among the data). -/
theorem exists_isQuantile [Nonempty ι] {τ : ℝ} (h0 : 0 < τ) (h1 : τ ≤ 1) (x : ι → ℝ) :
    ∃ i, IsQuantile τ x (x i) := by
  classical
  set n : ℝ := (Fintype.card ι : ℝ)
  -- the data values `v` with at least `τ n` points at or below `v`
  set S := univ.filter fun j : ι => τ * n ≤ (#{i | x i ≤ x j} : ℝ)
  obtain ⟨jmax, -, hjmax⟩ := exists_max_image univ x univ_nonempty
  have hS : S.Nonempty := by
    refine ⟨jmax, mem_filter.2 ⟨mem_univ _, ?_⟩⟩
    rw [filter_true_of_mem fun i _ => hjmax i (mem_univ _), card_univ]
    nlinarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg _]
  obtain ⟨j, hjS, hjmin⟩ := exists_min_image S x hS
  have hj := (mem_filter.1 hjS).2
  refine ⟨j, ?_, ?_⟩
  · by_contra hlt
    rw [not_le] at hlt
    have hne : (univ.filter fun i => x i < x j).Nonempty := by
      rw [← card_pos]
      have : (0 : ℝ) < #{i | x i < x j} := lt_of_le_of_lt (by positivity) hlt
      exact_mod_cast this
    obtain ⟨k, hk, hkmax⟩ := exists_max_image _ x hne
    have hkj : x k < x j := (mem_filter.1 hk).2
    have hsub : (univ.filter fun i => x i < x j) ⊆ univ.filter fun i => x i ≤ x k :=
      fun i hi => mem_filter.2 ⟨mem_univ _, hkmax i hi⟩
    have hkS : k ∈ S :=
      mem_filter.2 ⟨mem_univ _, le_trans hlt.le (by exact_mod_cast card_le_card hsub)⟩
    exact absurd (hjmin k hkS) (not_le.2 hkj)
  · have hn := card_split fun i => x i ≤ x j
    simp only [not_le] at hn
    linarith

/-- **A median minimizes the sum of absolute deviations.** -/
theorem median_isMin {x : ι → ℝ} {c : ℝ} (hc : IsQuantile (1 / 2) x c) (d : ℝ) :
    ∑ i, |x i - c| ≤ ∑ i, |x i - d| := by
  have h := isMin_of_isQuantile (by norm_num) hc d
  simp only [risk, rho_half, ← sum_div] at h
  linarith

/-- The sample mean. -/
noncomputable def mean (x : ι → ℝ) : ℝ := (∑ i, x i) / Fintype.card ι

/-- **The mean minimizes the squared loss**: `∑ (xᵢ - c)² = ∑ (xᵢ - x̄)² + n (c - x̄)²`. -/
theorem sum_sq_eq [Nonempty ι] (x : ι → ℝ) (c : ℝ) :
    ∑ i, (x i - c) ^ 2 = ∑ i, (x i - mean x) ^ 2 + Fintype.card ι * (c - mean x) ^ 2 := by
  have hn : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hs : ∑ i, x i = Fintype.card ι * mean x := by rw [mean, mul_div_cancel₀ _ hn]
  have : ∀ i, (x i - c) ^ 2 = (x i - mean x) ^ 2 + (c - mean x) ^ 2 -
      2 * (c - mean x) * (x i - mean x) := fun i => by ring
  simp only [this, sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_const, card_univ,
    nsmul_eq_mul, hs]
  ring

theorem mean_isMin [Nonempty ι] (x : ι → ℝ) (c : ℝ) :
    ∑ i, (x i - mean x) ^ 2 ≤ ∑ i, (x i - c) ^ 2 := by
  rw [sum_sq_eq x c]
  have := sq_nonneg (c - mean x)
  have : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  nlinarith

end Quantile
