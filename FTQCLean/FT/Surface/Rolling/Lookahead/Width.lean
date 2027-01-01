/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Rolling.Lookahead.Scale

/-!
# An independent choice of horizon at larger distance

At a fixed requested accuracy, a distance much larger than
the logarithmic minimum does not force the controller to use
that many future reports.
-/

open Finset Matrix SurfaceComputation
open SurfaceGrowth

namespace LatticeSurgery.Seam.Parallel.Initialization.Rolling.Certified

open SurfaceComputation.Window FrameDem

open SurfaceUniversal
open Memory.Extraction (Stamp)

variable {m b k : ℕ} {ε : ℝ}

noncomputable def horizon (m k : ℕ) (ε : ℝ) :=
  max 1 ⌈Real.log (144 * (m + 1 : ℝ) ^ 4 * k / ε) / Real.log 2⌉₊

theorem width (hk : 0 < k) (he : 0 < ε) (h : horizon m k ε ≤ b) :
    k * cost m b ≤ ε / 2 := by
  let Y := 144 * (m + 1 : ℝ) ^ 4 * k / ε
  have t : Real.log Y / Real.log 2 ≤ b :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right _ _).trans h))
  rw [div_le_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))] at t
  have a := (Real.log_le_iff_le_exp (by unfold Y; positivity : 0 < Y)).mp t
  rw [Real.exp_natCast_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)] at a
  unfold Y at a
  rw [div_le_iff₀ he] at a
  rw [cost, one_div, inv_pow, ← mul_assoc, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
  linarith only [a]

theorem separate (hk : 0 < k) (he : 0 < ε) (hd : distance k (ε / 2) ≤ m + 1)
    (hb : horizon m k ε ≤ b) : k * error m b ≤ ε := by
  have a : k * finalCost m ≤ ε / 2 := by
    refine le_trans ?_ (height hk (half_pos he) hd)
    unfold error
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    exact le_add_of_nonneg_left (by unfold cost; positivity)
  rw [error, mul_add]
  exact (add_le_add (width hk he hb) a).trans_eq (add_halves _)

end LatticeSurgery.Seam.Parallel.Initialization.Rolling.Certified
