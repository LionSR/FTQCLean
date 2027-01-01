/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.Cubic.CubicSource

/-!
# A cut demand met by a cubic moment and two recorded counts

The profile is chosen for the final location of the outputs after
the history is known. Its total price can nevertheless be eliminated
using the number of nonempty pulses on that same history.
-/

open Finset Real

namespace AtomArray.Transport.Cubic

open PhaseNoise.Feedback

variable {A δ : Type} [Fintype A] [DecidableEq A] [Fintype δ] [DecidableEq δ]
  {params : Params} {c : Conf A} {σ : List (Op A)} {tr : Trace (Machine params A)}
  {R : List (MaskedLayer A)} {pos : δ → Point} {d k : ℕ} {G : ℝ}

/-- Extra charge per matching, in units of the cubic moment. -/
noncomputable def localFee (n d t : ℕ) : ℝ :=
  n / (d : ℝ) * (25 * scale t ^ 3 * (scale t - 1))

theorem fee_nonneg (n d t : ℕ) : 0 ≤ localFee n d t := by
  have h : 1 ≤ scale t := one_le_pow₀ (Real.one_le_sqrt.mpr (by norm_num))
  exact mul_nonneg (by positivity) (mul_nonneg (by positivity) (sub_nonneg.mpr h))

theorem fee_zero (n d : ℕ) : localFee n d 0 = 0 := by simp [localFee, scale]

theorem fee_le (n d t : ℕ) :
    localFee n d t ≤ n / (d : ℝ) * (25 * ((2 : ℝ) ^ t) ^ 2) := by
  have hs := scale_pos t
  unfold localFee
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← scale_sq t]
  convert mul_le_mul_of_nonneg_left (sub_le_self (scale t) zero_le_one)
    (by positivity : 0 ≤ 25 * scale t ^ 3) using 1
  ring

/-- Cost of describing all the necessary cuts at scale `2^t`. -/
theorem cut_budget (hr : Schedule.run (Machine params A) c σ = some tr)
    (hp : Function.Injective c.pos) (hsep : 0 < params.minSep) (hd : 2 ≤ d)
    (hj : Function.Injective pos) (hG : 0 < G)
    (hc : CutDemand pos (wireNetwork params c σ R) d k) (t : ℕ) :
    (k : ℝ) ≤ 4 * (G / (3 * 2 ^ t)) *
      (((wireNetwork params c σ R).map (moment G)).sum +
        6 * (σ.map czCount).sum + 4 * localFee (Fintype.card δ) d t * (σ.map pulsing).sum) := by
  have h := hc.local_scale hj hd (local_price pos (by omega) hG t)
  rw [sum_price, ← mul_assoc] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have hs := source_bound hr (density_nonneg pos d t) R
  have hb := launches_local hr hp hsep (fee_nonneg (Fintype.card δ) d t) (sum_density pos d t)
  linarith only [hs, hb]

end AtomArray.Transport.Cubic
