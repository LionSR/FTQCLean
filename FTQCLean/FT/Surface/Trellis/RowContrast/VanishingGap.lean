/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Trellis.RowContrast.Necessary

/-!
# How a growing number of independent rows hides the parity

The accumulated row overlap controls the total advantage. Express
the resulting sufficient condition for its disappearance in log
coordinates, including the logarithmic correction from the row
length.
-/

open Finset

namespace SurfaceComputation.ToggleLaw

variable {p : ℝ} {w : ℕ}

open Filter
open scoped Topology

noncomputable def margin (p : ℝ) (m w : ℕ) :=
  Real.log (m + 1 : ℝ) - w * (-Real.log (coefficient p)) - Real.log (w + 1 : ℝ)

theorem exp_margin (hp : 0 < p) (hu : p < 1 / 2) (m w : ℕ) :
    Real.exp (margin p m w) = (m + 1 : ℝ) * coefficient p ^ w / (w + 1 : ℝ) := by
  have a := (coefficient_range hp hu).1
  rw [margin, mul_neg, sub_neg_eq_add, Real.exp_sub, Real.exp_add, ← Real.log_pow]
  simp only [Real.exp_log (by positivity : (0 : ℝ) < m + 1),
    Real.exp_log (by positivity : (0 : ℝ) < w + 1), Real.exp_log (pow_pos a w)]

theorem fading (hp : 0 < p) (hu : p < 1 / 2) (m w : ℕ) :
    contrast p (Fin w) ^ (m + 1) ≤ 1 / (p * Real.exp (margin p m w)) := by
  obtain ⟨a, b⟩ := range_contrast p (Fin w) hp (by linarith)
  have e : p * Real.exp (margin p m w) ≤ (m + 1 : ℝ) * overlap p w := by
    rw [exp_margin hp hu, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left (limits hp.le hu.le w).1
      (show (0 : ℝ) ≤ m + 1 by positivity)]
  rw [le_div_iff₀ (by positivity)]
  refine le_trans (mul_le_mul_of_nonneg_left
    (e.trans (le_add_of_nonneg_left (show (0 : ℝ) ≤ 1 by norm_num)))
    (pow_nonneg a (m + 1))) ?_
  simpa only [overlap, Nat.cast_add, Nat.cast_one] using amplify a b.le (m + 1)

theorem margin_limit (hp : 0 < p) (hu : p < 1 / 2) (width : ℕ → ℕ)
    (h : Tendsto (fun m => margin p m (width m)) atTop atTop) :
    Tendsto (fun m => contrast p (Fin (width m)) ^ (m + 1)) atTop (𝓝 0) := by
  have d := (Real.tendsto_exp_atTop.comp h).const_mul_atTop hp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_const_nhds.div_atTop d) ?_ (fun m => fading hp hu m (width m))
  exact fun m => pow_nonneg (range_contrast p _ hp (by linarith)).1 _

end SurfaceComputation.ToggleLaw
