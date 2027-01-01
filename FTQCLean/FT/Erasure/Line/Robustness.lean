/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Erasure.Capacity.OptimumOrder
import FTQCLean.FT.Erasure.Line.Sparse
import FTQCLean.FT.Erasure.Line.Upper

/-!
# Stability of the optimized stabilizer rate under increasing losses

For two ordered laws the change in the optimal finite net logical
count is at most twice the change in expected erasure count. On a line
the per-site loss is at most twice the increase in trigger density wp,
independently of the width and the length of the array.
-/

open Finset PatternLoss Filter
open scoped Topology

namespace HazardLoss.Line

variable {w : ℕ} {p u : ℝ}

/-- Above the covering threshold, only the end strips can contribute
to the finite score. This also controls subsequences of good samples. -/
theorem score_at_coverage (n : ℕ) (hw : 0 < w) (hp' : p ≤ 1)
    (h : 1 ≤ (w + 1 : ℝ) * p) : score n w p ≤ 2 * ((w : ℝ) / n) := by
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  refine ((commonBound n hw hp' h).stabilizerOptimum_le (sum_faultWeight _)).trans ?_
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.sub_le _ _)) zero_le_two

theorem score_order (n w : ℕ) (hp : 0 ≤ p) (hu : p ≤ u) (hu' : u ≤ 1) :
    score n w u ≤ score n w p ∧ score n w p - score n w u ≤ 2 * (u - p) * w := by
  have ho (f : Finset (Fin n) → ℝ) (hf : Monotone f) :=
    sum_faultWeight_mono (hf.comp (lost_mono (window n w)))
      (fun _ => hp) (fun _ => hu) (fun _ => hu')
  obtain ⟨h₁, h₂⟩ := stabilizerOptimum_order (X := lost (window n w))
    (Y := lost (window n w)) (u := faultWeight fun _ => p) (v := faultWeight fun _ => u) ho
  refine ⟨div_le_div_of_nonneg_right h₁ (by positivity), ?_⟩
  have hδ := sub_nonneg.mpr hu
  rcases n.eq_zero_or_pos with rfl | hn
  · simp only [score, Nat.cast_zero, div_zero, sub_self]
    positivity
  rw [expected_card, expected_card, ← sum_sub_distrib] at h₂
  have hd (i : Fin n) :
      rate (window n w) (fun _ => u) i - rate (window n w) (fun _ => p) i ≤ (u - p) * w := by
    rw [rate_uniform _ u rfl, rate_uniform _ p rfl, sub_sub_sub_cancel_left]
    exact (power_cost hu hu' _).trans ((mul_le_of_le_one_right (by positivity)
      (pow_le_one₀ (sub_nonneg.mpr (hu.trans hu')) (sub_le_self _ hp))).trans
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_incident i)) hδ))
  have ht := sum_le_sum (s := univ) fun i _ => hd i
  rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin] at ht
  rw [score, score, ← sub_div, div_le_iff₀ (by positivity)]
  linarith only [h₂, ht]

/-- Continuity and monotonicity of the fixed-width capacity, uniformly
in the normalized trigger density. -/
theorem stabilizerRate_order (hw : 0 < w) (hp : 0 ≤ p) (hu : p ≤ u) (hu' : u ≤ 1) :
    stabilizerRate w u ≤ stabilizerRate w p ∧
    stabilizerRate w p - stabilizerRate w u ≤ 2 * (u - p) * w := by
  have h₁ := (stabilizer_limit hw hp (hu.trans hu')).1
  have h₂ := (stabilizer_limit hw (hp.trans hu) hu').1
  exact ⟨le_of_tendsto_of_tendsto h₂ h₁
    (Eventually.of_forall fun n => (score_order n w hp hu hu').1),
    le_of_tendsto (h₁.sub h₂) (Eventually.of_forall fun n => (score_order n w hp hu hu').2)⟩

end HazardLoss.Line
