/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Rolling.Lookahead.Overflow

/-!
# The distance penalty for terminal readout

At the chosen effective rate the geometric ratio is one half.
This penalty is independent of the size of the time buffer.
-/

open Finset Matrix SurfaceComputation
open SurfaceGrowth

namespace LatticeSurgery.Seam.Parallel.Initialization.Rolling.Certified

open SurfaceComputation.Window FrameDem

open SurfaceUniversal
open Memory.Extraction (Stamp)

noncomputable def finalCost (m : ℕ) := 4 * (m + 1 : ℝ) ^ 2 * (1 / 2 : ℝ) ^ (m + 1)

noncomputable def error (m b : ℕ) := cost m b + finalCost m

theorem half : 2 * Real.exp 1 * (↑(6 : ℕ) : ℝ) * Real.sqrt Row.rate = 1 / 2 := by
  rw [Row.rate, Real.sqrt_sq (by positivity)]
  push_cast
  field_simp
  ring

theorem read_cost (m : ℕ) : Read.risk m Row.rate ≤ finalCost m := by
  have hq : Row.rate < ((2 * Real.exp 1 * ((6 : ℕ) : ℝ)) ^ 2)⁻¹ :=
    ComposableFT.lt_inv_sq_of_two_mul_exp_mul_sqrt_lt_one (by decide) Row.rate_pos.le
      (by rw [half]; norm_num)
  refine (ComposableFT.clusterBound_le_sqrt (by positivity) (by decide) (m + 1)
    Row.rate_pos.le hq).trans ?_
  rw [half, card_surfaceQubit, finalCost]
  have a : 1 ≤ Real.exp 1 * (↑(6 : ℕ) : ℝ) :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_exp zero_le_one) (by norm_num)
  rw [div_le_iff₀ (by norm_num : 0 < 1 - (1 / 2 : ℝ)), mul_right_comm _ _ (1 - _)]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  refine (div_le_self (by positivity) a).trans ?_
  push_cast
  nlinarith [Nat.cast_nonneg (α := ℝ) m]

variable {Ω : Type} {m b : ℕ} {p : ℝ} (s : Source Ω m)

theorem charged (hb : 1 ≤ b) (hp : 0 ≤ p) (h : p ≤ rate) :
    Witnessed s.path (fun _ => p) univ (fun ω => Overflow s b ω ∨ Fails s b ω) (error m b) :=
  ((overflow_bound s hb hp h).or (fun _ => hp)
    (read_bound s b hp (h.trans (min_le_left _ _)))).mono (subset_univ _)
      (fun _ a => a) (add_le_add le_rfl (read_cost m))

end LatticeSurgery.Seam.Parallel.Initialization.Rolling.Certified
