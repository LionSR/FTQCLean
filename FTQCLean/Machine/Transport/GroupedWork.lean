/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.ScoreChord
import FTQCLean.Machine.Transport.PartitionBound

/-!
# A score pays for intact link length

A set of spatial demand estimates for one and the same history yields
a single affine bound on the score. It remains valid when averaged
with any probability law, even one changing the output carriers.
-/

open Real

namespace AtomArray.Transport

variable {δ : Type} [Fintype δ] [DecidableEq δ] {pos : δ → Point}
  {E : List Link} {d k w r l : ℕ} {y : ℝ}

private theorem demand_length {a : ℕ} (hp : Function.Injective pos)
    (hl : 0 < l) (hs : l ^ 2 < d) (hr : 0 < r) (ha : 0 < a)
    (hc : ScoreDemand pos E d (((a : ℝ) - 2 * w) * k / a / r) (a / (r : ℝ)) 1 y) :
    y ≤ exp (((2 * r * (work E : ℝ) / l) - ((a : ℝ) - 2 * w) * k / a) / a * log 2) := by
  obtain ⟨j, hj, hy⟩ := hc
  have hh : j * l ≤ 2 * work E := (hj.clipped_bound hp hl hs).trans
    (Nat.mul_le_mul_left 2 (List.sum_le_sum fun _ _ => min_le_right ..))
  have ht : (j : ℝ) * r ≤ 2 * r * (work E : ℝ) / l := by
    rw [le_div_iff₀ (by positivity)]
    have hz : (j : ℝ) * l ≤ 2 * work E := by exact_mod_cast hh
    linarith only [mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg (α := ℝ) r)]
  rw [mul_comm, ← le_div_iff₀ (exp_pos _), one_div, ← exp_neg] at hy
  refine hy.trans (exp_le_exp.mpr ?_)
  rw [← neg_mul, show -((((a : ℝ) - 2 * w) * k / a / r - j) / (a / (r : ℝ))) =
    (j * (r : ℝ) - ((a : ℝ) - 2 * w) * k / a) / a by field_simp; ring]
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (sub_le_sub ht le_rfl) (by positivity))
    (log_nonneg (by norm_num))

/-- **Uniform work bound.** The two rounding scales are chosen
internally. No relation between check weight and distance is used. -/
theorem grouped_work (hp : Function.Injective pos)
    (hl : 0 < l) (hs : l ^ 2 < d) (hr : 0 < r) (hw : 0 < w) (hy : y ≤ 1)
    (hc : 0 < y → ∀ a : ℕ, 0 < a →
      ScoreDemand pos E d (((a : ℝ) - 2 * w) * k / a / r) (a / (r : ℝ)) 1 y) :
    (l * ((k - 8 * w : ℕ) : ℝ) / (2 * r)) * (y - scoreFloor k w) ≤ work E := by
  have he : ((k - 8 * w : ℕ) : ℝ) * (y - scoreFloor k w) ≤ 2 * r * (work E : ℝ) / l := by
    apply grouped_score_le hw (by positivity) hy
    intro a ha
    by_cases h : 0 < y
    · exact demand_length hp hl hs hr ha (hc h a ha)
    exact (not_lt.mp h).trans (exp_pos _).le
  rw [le_div_iff₀ (by positivity)] at he
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith only [he]

end AtomArray.Transport
