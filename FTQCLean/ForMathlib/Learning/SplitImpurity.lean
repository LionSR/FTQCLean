/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Coding.ShannonEntropy
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic.FieldSimp

/-!
# Impurity decrease of decision-tree splits

A split sends a fraction `w_L` of a node's samples left and `w_R = 1 - w_L` right; the class
distributions in the children are `p_L` and `p_R`, and the parent has `p = w_L p_L + w_R p_R`.

* `SplitImpurity.gini_gain` (**CART**): the decrease of the Gini impurity `1 - ∑ₖ pₖ²` is
  exactly `w_L w_R ‖p_L - p_R‖²`; it is nonnegative, and zero iff the split is
  uninformative (`SplitImpurity.gini_gain_eq_zero_iff`).
* `SplitImpurity.entropy_gain_nonneg` (**ID3/C4.5**): the information gain
  `H(p) - w_L H(p_L) - w_R H(p_R)` is nonnegative, by concavity of `-x log x`.
* `SplitImpurity.sse_split` (**regression trees**): for real responses, the parent's sum of
  squared deviations splits as `SSE_L + SSE_R + (n_L n_R / n)(m_L - m_R)²`, so the variance
  reduction of a split is `(n_L n_R / n)(m_L - m_R)²`.

## References

* L. Breiman, J. Friedman, R. Olshen, C. Stone, *Classification and Regression Trees*,
  Wadsworth (1984), §4.3.
* J. R. Quinlan, *Induction of decision trees*, Mach. Learn. 1 (1986), 81–106.
-/

open Finset Real DiscreteEntropy

namespace SplitImpurity

variable {K : Type*} [Fintype K]

/-- The Gini impurity of a class distribution. -/
noncomputable def gini (p : K → ℝ) : ℝ := 1 - ∑ k, p k ^ 2

/-- The mixture of the children's class distributions. -/
def mix (wL wR : ℝ) (pL pR : K → ℝ) : K → ℝ := fun k => wL * pL k + wR * pR k

/-- **The Gini gain of a split is `w_L w_R ‖p_L - p_R‖²`.** -/
theorem gini_gain {wL wR : ℝ} (hw : wL + wR = 1) (pL pR : K → ℝ) :
    gini (mix wL wR pL pR) - (wL * gini pL + wR * gini pR) =
      wL * wR * ∑ k, (pL k - pR k) ^ 2 := by
  have hwR : wR = 1 - wL := by linarith
  subst hwR
  simp only [gini, mix]
  have key : ∑ k, (wL * pL k + (1 - wL) * pR k) ^ 2 = wL * ∑ k, pL k ^ 2 +
      (1 - wL) * ∑ k, pR k ^ 2 - wL * (1 - wL) * ∑ k, (pL k - pR k) ^ 2 := by
    rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun k _ => by ring
  rw [key]
  ring

theorem gini_gain_nonneg {wL wR : ℝ} (hL : 0 ≤ wL) (hR : 0 ≤ wR) (hw : wL + wR = 1)
    (pL pR : K → ℝ) : wL * gini pL + wR * gini pR ≤ gini (mix wL wR pL pR) := by
  have := gini_gain hw pL pR
  have : 0 ≤ wL * wR * ∑ k, (pL k - pR k) ^ 2 :=
    mul_nonneg (mul_nonneg hL hR) (sum_nonneg fun k _ => sq_nonneg _)
  linarith

/-- A split with both children nonempty has zero Gini gain iff it is uninformative. -/
theorem gini_gain_eq_zero_iff {wL wR : ℝ} (hL : 0 < wL) (hR : 0 < wR) (hw : wL + wR = 1)
    (pL pR : K → ℝ) :
    gini (mix wL wR pL pR) = wL * gini pL + wR * gini pR ↔ pL = pR := by
  rw [← sub_eq_zero, gini_gain hw, mul_eq_zero, or_iff_right (mul_pos hL hR).ne',
    sum_eq_zero_iff_of_nonneg fun k _ => sq_nonneg _]
  simp only [mem_univ, true_implies, pow_eq_zero_iff two_ne_zero, sub_eq_zero]
  exact ⟨funext, fun h k => congrFun h k⟩

/-- **Information gain is nonnegative.** -/
theorem entropy_gain_nonneg {wL wR : ℝ} (hL : 0 ≤ wL) (hR : 0 ≤ wR) (hw : wL + wR = 1)
    {pL pR : K → ℝ} (hpL : ∀ k, 0 ≤ pL k) (hpR : ∀ k, 0 ≤ pR k) :
    wL * H pL + wR * H pR ≤ H (mix wL wR pL pR) := by
  simp only [H, mul_sum, ← sum_add_distrib, mix]
  refine sum_le_sum fun k _ => ?_
  have := concaveOn_negMulLog.2 (Set.mem_Ici.2 (hpL k)) (Set.mem_Ici.2 (hpR k)) hL hR hw
  simpa only [smul_eq_mul] using this

/-! ### Regression trees -/

/-- The sum of squared deviations from the mean. -/
noncomputable def sse {ι : Type*} (s : Finset ι) (y : ι → ℝ) : ℝ :=
  ∑ i ∈ s, (y i - (∑ j ∈ s, y j) / #s) ^ 2

/-- The parallel-axis identity: `∑ (yᵢ - c)² = SSE + n (m - c)²`. -/
theorem sum_sq_sub {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (y : ι → ℝ) (c : ℝ) :
    ∑ i ∈ s, (y i - c) ^ 2 = sse s y + #s * ((∑ j ∈ s, y j) / #s - c) ^ 2 := by
  have hn : (#s : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hs.card_pos.ne'
  set m := (∑ j ∈ s, y j) / #s
  have hm : ∑ i ∈ s, (y i - m) = 0 := by
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
    simp only [m]
    field_simp
    ring
  have : ∀ i ∈ s, (y i - c) ^ 2 = (y i - m) ^ 2 + 2 * (m - c) * (y i - m) + (m - c) ^ 2 :=
    fun i _ => by ring
  rw [sum_congr rfl this, sum_add_distrib, sum_add_distrib, ← mul_sum, hm, sse, sum_const,
    nsmul_eq_mul]
  ring

/-- **Variance reduction of a regression-tree split.** -/
theorem sse_split {ι : Type*} [DecidableEq ι] {L R : Finset ι} (hLR : Disjoint L R)
    (hL : L.Nonempty) (hR : R.Nonempty) (y : ι → ℝ) :
    sse (L ∪ R) y = sse L y + sse R y +
      #L * #R / (#L + #R) * ((∑ j ∈ L, y j) / #L - (∑ j ∈ R, y j) / #R) ^ 2 := by
  have hnL : (0 : ℝ) < #L := Nat.cast_pos.2 hL.card_pos
  have hnR : (0 : ℝ) < #R := Nat.cast_pos.2 hR.card_pos
  set m := (∑ j ∈ L ∪ R, y j) / #(L ∪ R)
  have h1 : sse (L ∪ R) y = ∑ i ∈ L, (y i - m) ^ 2 + ∑ i ∈ R, (y i - m) ^ 2 := by
    rw [sse, sum_union hLR]
  rw [h1, sum_sq_sub L hL, sum_sq_sub R hR]
  have hm : m = ((∑ j ∈ L, y j) + ∑ j ∈ R, y j) / (#L + #R) := by
    simp only [m, sum_union hLR, card_union_of_disjoint hLR, Nat.cast_add]
  rw [hm]
  field_simp
  ring

end SplitImpurity
