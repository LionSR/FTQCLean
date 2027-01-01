/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.CodeTests.ScoreChord

/-!
# An affine traffic law for discounted tests

Account explicitly for the initial Schmidt rank and for any penalty
needed to accept a larger target. This loss shifts the point where
the exponential upper bound reaches one. The sharp secant then
interpolates between the two pointwise bounds.
-/

open Real

namespace AtomArray.Transport

variable {δ : Type} [Fintype δ] [DecidableEq δ] {pos : δ → Point}
  {E : List Link} {d r : ℕ} {m z b q y : ℝ}

/-- Cost of an allowed factor in the score bound, in bits of traffic. -/
noncomputable def scorePenalty (m b : ℝ) : ℝ := m * log b / log 2

/-- Residual score with zero paid crossings. -/
noncomputable def residualScore (m z : ℝ) : ℝ := exp (-z / m * log 2)

/-- A positive residual demand `z` may be chosen anywhere below the
nominal charge less the branch-independent penalty. -/
theorem ScoreDemand.secant (hr : 0 < r) (hm : 0 < m) (hb : 0 < b)
    (hz : 0 < z) (hfee : z + scorePenalty m b ≤ q) (hy : y ≤ 1)
    (h : 0 < y → ScoreDemand pos E d (q / r) (m / r) b y) :
    ∃ j : ℕ, CutDemand pos E d j ∧
      z / (1 - residualScore m z) * (y - residualScore m z) ≤ (j : ℝ) * r := by
  by_cases h₀ : 0 < y
  · obtain ⟨j, hj, he⟩ := h h₀
    refine ⟨j, hj, score_secant hz hm (by positivity) hy ?_⟩
    have hlog : 0 < log 2 := log_pos (by norm_num)
    have hs : (z - j * r) / m * log 2 ≤ (q / r - j) / (m / r) * log 2 - log b := by
      rw [show (q / r - j) / (m / r) = (q - j * r) / m by field_simp]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_sub_iff_add_le, le_div_iff₀ hm,
        add_mul, div_mul_cancel₀ _ hm.ne']
      rw [scorePenalty, ← le_sub_iff_add_le', div_le_iff₀ hlog] at hfee
      linarith only [hfee]
    refine (mul_le_mul_of_nonneg_right (exp_le_exp.mpr hs) h₀.le).trans ?_
    rw [exp_sub, exp_log hb, div_mul_eq_mul_div, div_le_one hb]
    exact he
  refine ⟨0, fun _ _ => Nat.zero_le _, score_secant hz hm (by positivity) hy ?_⟩
  exact (mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le (not_lt.mp h₀)).trans zero_le_one

end AtomArray.Transport
