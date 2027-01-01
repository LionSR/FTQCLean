/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Rolling.Lookahead.Upper

/-!
# A constructive logarithmic scale

For d at least this scale, the common choice b = d suffices.
The formula also controls the readout contribution if the
distance is chosen larger and the lookahead set separately.
-/

open Finset Matrix SurfaceComputation
open SurfaceGrowth

namespace LatticeSurgery.Seam.Parallel.Initialization.Rolling.Certified

open SurfaceComputation.Window FrameDem

open SurfaceUniversal
open Memory.Extraction (Stamp)

variable {m k : ℕ} {ε : ℝ}

noncomputable def constant := 76 * 384 / Real.log 2 ^ 4

noncomputable def distance (k : ℕ) (ε : ℝ) :=
  max 1 ⌈(2 / Real.log 2) * Real.log (constant * k / ε)⌉₊

theorem fits (hk : 0 < k) (he : 0 < ε) (d : ℕ) (h : distance k ε ≤ d) :
    k * (76 * (d : ℝ) ^ 4 * (1 / 2 : ℝ) ^ d) ≤ ε := by
  let s := Real.log 2
  have hs : 0 < s := Real.log_pos (by norm_num)
  have a : 0 < constant := by change 0 < 76 * 384 / s ^ 4; positivity
  let X := Real.exp (s * d / 2)
  have pos : 0 < X := Real.exp_pos _
  have low : constant * k / ε ≤ X := by
    have t : 2 / s * Real.log (constant * k / ε) ≤ d :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right _ _).trans h))
    rw [div_mul_eq_mul_div, div_le_iff₀ hs] at t
    exact (Real.log_le_iff_le_exp (by positivity)).mp (by linarith)
  have pow : (d : ℝ) ^ 4 ≤ 384 / s ^ 4 * X := by
    have h := Real.pow_div_factorial_le_exp (x := s * d / 2) (by positivity) 4
    rw [show ((4 : ℕ).factorial : ℝ) = 24 by norm_num [Nat.factorial],
      div_le_iff₀ (by norm_num)] at h
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    unfold X
    linarith only [h]
  have e : X * X = (2 : ℝ) ^ d := by
    rw [show X * X = Real.exp (s * d / 2 + s * d / 2) from (Real.exp_add _ _).symm,
      add_halves, mul_comm, Real.exp_natCast_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  rw [one_div, inv_pow, ← mul_assoc, ← div_eq_mul_inv, div_le_iff₀ (by positivity), ← e]
  calc
    _ ≤ k * (76 * (384 / s ^ 4 * X)) := by gcongr
    _ = (constant * k) * X := by unfold constant s; ring
    _ ≤ (X * ε) * X := mul_le_mul_of_nonneg_right ((div_le_iff₀ he).mp low) pos.le
    _ = _ := by ring

theorem height (hk : 0 < k) (he : 0 < ε) (h : distance k ε ≤ m + 1) :
    k * error m (m + 1) ≤ ε := by
  refine le_trans ?_ (fits hk he (m + 1) h)
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg k)
  rw [error, cost, finalCost, ← add_mul, Nat.cast_add, Nat.cast_one]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have a : (m + 1 : ℝ) ^ 2 ≤ (m + 1 : ℝ) ^ 4 :=
    pow_le_pow_right₀ (by simp) (by decide)
  linarith

end LatticeSurgery.Seam.Parallel.Initialization.Rolling.Certified
