/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Trellis.BandDecoder.ShortCharge

/-!
# An explicit exponentially decreasing sign error bound

Choose the effective rate so the cluster ratio is exactly one
half. For w = r + 1 reports and distance d = m + 1 at least w,
the detector volume is at most twelve times d cubed. The budget
is conservative and does not depend on the runtime after w.
-/

open Finset Matrix ZFrame SurfaceComputation
open LatticeSurgery.Seam.Persistent (shift)
open Toric.Extraction (sign_add)

namespace LatticeSurgery.Seam.Parallel.Merged.Deadline

open Memory.Extraction
open Noise (DataBits basis)

variable {m T : ℕ}

namespace Short

noncomputable def target := (1 / (40 * Real.exp 1)) ^ 2
noncomputable def rate := target ^ 17 / 357

theorem positive : 0 < target := by unfold target; positivity
theorem rate_pos : 0 < rate := by unfold rate; have := positive; positivity

theorem target_le : target ≤ 1 := by
  have a : 1 ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
  exact pow_le_one₀ (by positivity) ((div_le_one (by positivity)).mpr (by linarith))

theorem pace : 2 * Real.exp 1 * 10 * Real.sqrt target = 1 / 2 := by
  rw [target, Real.sqrt_sq (by positivity)]
  field_simp
  norm_num

theorem small : 2 * Real.exp 1 * 10 * Real.sqrt target < 1 := by rw [pace]; norm_num

theorem volume {r : ℕ} (hm : r ≤ m) :
    (Fintype.card (Time.Detector.Slot m r) : ℝ) ≤ 12 * (m + 1 : ℝ) ^ 3 := by
  have t : Fintype.card (Time.Detector.Slot m r) ≤ 12 * (m + 1) ^ 3 :=
    (Time.Detector.card_slots_le m r).trans (calc
      _ ≤ 12 * (m + 1) * (m + 1) ^ 2 := by gcongr
      _ = _ := by ring)
  exact_mod_cast t

theorem cost_bound {r : ℕ} (hm : r ≤ m) :
    cost m r target ≤ 24 * (m + 1 : ℝ) ^ 3 / 2 ^ (r + 1) := by
  have h : 1 ≤ Real.exp 1 * 10 := by linarith only [Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1)]
  have x := (div_le_self (Nat.cast_nonneg (α := ℝ) (Fintype.card (Time.Detector.Slot m r)))
    h).trans (volume hm)
  rw [cost, Time.distance, min_eq_right (Nat.succ_le_succ hm)]
  have hq : target < ((2 * Real.exp 1 * ((10 : ℕ) : ℝ)) ^ 2)⁻¹ :=
    ComposableFT.lt_inv_sq_of_two_mul_exp_mul_sqrt_lt_one (by decide) positive.le
      (by exact_mod_cast small)
  refine (ComposableFT.clusterBound_le_sqrt (by positivity) (by decide) (r + 1)
    positive.le hq).trans ?_
  simp only [Nat.cast_ofNat, pace]
  calc
    _ ≤ 12 * (m + 1 : ℝ) ^ 3 * (1 / 2) ^ (r + 1) / (1 - 1 / 2) := by
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right x (by positivity))
        (show (0 : ℝ) ≤ 1 - 1 / 2 by norm_num)
    _ = _ := by rw [div_pow, one_pow]; ring

end Short

end LatticeSurgery.Seam.Parallel.Merged.Deadline
