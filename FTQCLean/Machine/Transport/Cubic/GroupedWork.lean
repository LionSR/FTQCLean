/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.CodeTests.ScoreChord
import FTQCLean.Machine.Transport.Spatial.PartitionBound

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

/-- A single demand witness works for every choice of upper bound on
cut crossings. No relation between check weight and distance is used. -/
theorem grouped_demand (hr : 0 < r) (hw : 0 < w) (hy : y ≤ 1)
    (hc : 0 < y → ∀ a : ℕ, 0 < a →
      ScoreDemand pos E d (((a : ℝ) - 2 * w) * k / a / r) (a / (r : ℝ)) 1 y) :
    ∃ j : ℕ, CutDemand pos E d j ∧
      ((k - 8 * w : ℕ) : ℝ) * (y - scoreFloor k w) ≤ (j : ℝ) * r := by
  let z := ((k - 8 * w : ℕ) : ℝ) * (y - scoreFloor k w)
  have hr' : 0 < (r : ℝ) := by positivity
  refine ⟨⌈z / r⌉₊, ?_, (div_le_iff₀ hr').mp (Nat.le_ceil _)⟩
  intro F hF
  apply Nat.ceil_le.mpr
  rw [div_le_iff₀ hr']
  apply grouped_score_le hw (by positivity) hy
  intro a ha
  by_cases h : 0 < y
  swap
  · exact (not_lt.mp h).trans (exp_pos _).le
  obtain ⟨j, hj, hq⟩ := hc h a ha
  rw [mul_comm, ← le_div_iff₀ (exp_pos _), one_div, ← exp_neg] at hq
  refine hq.trans (exp_le_exp.mpr ?_)
  rw [← neg_mul, show -((((a : ℝ) - 2 * w) * k / a / r - j) / (a / (r : ℝ))) =
    (j * (r : ℝ) - ((a : ℝ) - 2 * w) * k / a) / a by field_simp; ring]
  have hcost := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hj F hF)) hr'.le
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (sub_le_sub hcost le_rfl) (by positivity))
    (log_nonneg (by norm_num))

/-- **Uniform work bound.** The same crossing witness can also be
tested against a nonuniform family of tiles. -/
theorem demand_work {z ε : ℝ} (hp : Function.Injective pos)
    (hl : 0 < l) (hs : l ^ 2 < d) (hr : 0 < r)
    (hc : ∃ j : ℕ, CutDemand pos E d j ∧ z * (y - ε) ≤ (j : ℝ) * r) :
    (l * z / (2 * r)) * (y - ε) ≤ work E := by
  obtain ⟨j, hj, hy⟩ := hc
  have hh : j * l ≤ 2 * work E := (hj.clipped_bound hp hl hs).trans
    (Nat.mul_le_mul_left 2 (List.sum_le_sum fun _ _ => min_le_right ..))
  have hz : (j : ℝ) * l ≤ 2 * work E := by exact_mod_cast hh
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg (α := ℝ) r),
    mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg (α := ℝ) l)]

end AtomArray.Transport
