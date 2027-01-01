/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Window.Decoder.Cost
import FTQCLean.FT.Surface.Live.Bell.Ledger

/-!
# Uniform charge per preparation

Every patch and growth strip has at most three times the square
of the requested distance in data sites, counting an extra slot.
At sufficiently small fixed effective rate the two extra cluster
tests cost at most one ordinary register failure allowance.
-/

open Finset Matrix SurfaceComputation

namespace LatticeSurgery.Seam.Parallel.Initialization

open SurfaceComputation.Window

open LatticeSurgery.Seam.Parallel.Register (cost below)
open Register.Factory.Sweep.Latency.Concurrent.Live (q small)

namespace Buffer

noncomputable def t : ℝ := 1 / 10 ^ 14

theorem positive : 0 < t := by norm_num [t]
theorem low : 64 * t ≤ 1 / 2 := by norm_num [t]

private theorem lower : 1 / 10 ^ 8 ≤ Real.sqrt (effectiveRate q) := by
  apply le_of_pow_le_pow_left₀ (by decide : (8 : ℕ) ≠ 0) (by positivity)
  rw [pow_mul (Real.sqrt (effectiveRate q)) 2 4,
    Real.sq_sqrt (by unfold effectiveRate; positivity),
    effectiveRate_pow (by unfold q; positivity)]
  norm_num [q]

theorem allowance (d : ℕ) (hd : 1 ≤ d) :
    72 * (d : ℝ) ^ 4 * (64 * t) ^ d ≤ cost q d := by
  have hq : 0 ≤ q := by unfold q; positivity
  have margin := rate_lt_one hq (below (by norm_num) hq small).1
  let u := 2 * Real.exp 1 * 10 * Real.sqrt (effectiveRate q)
  have huu : u < 1 := margin
  have hu : 0 ≤ u := by unfold u; positivity
  have z : 0 ≤ t := positive.le
  have he := Real.one_le_exp (show (0 : ℝ) ≤ 1 by norm_num)
  have h : 256 * (64 * t) ≤ u := by
    have e := mul_le_mul he lower (by norm_num) (Real.exp_pos _).le
    unfold t u
    linarith
  have n : (72 : ℝ) * d ≤ 256 ^ d := by
    have a : (72 : ℝ) ≤ 128 ^ d := by
      refine le_trans (by norm_num : (72 : ℝ) ≤ 128 ^ 1) ?_
      exact pow_le_pow_right₀ (by norm_num) hd
    have b : (d : ℝ) ≤ 2 ^ d := by exact_mod_cast (Nat.lt_two_pow_self (n := d)).le
    exact (mul_le_mul a b (by positivity) (by positivity)).trans_eq (by rw [← mul_pow]; norm_num)
  have den : (d : ℝ) ^ 3 ≤ 58 * d ^ 3 / (Real.exp 1 * 10) := by
    rw [le_div_iff₀ (by positivity), mul_comm]
    exact mul_le_mul_of_nonneg_right (by linarith [Real.exp_one_lt_d9]) (by positivity)
  calc
    _ = (d : ℝ) ^ 3 * ((72 * d) * (64 * t) ^ d) := by ring
    _ ≤ (d : ℝ) ^ 3 * (256 ^ d * (64 * t) ^ d) := by gcongr
    _ ≤ 58 * (d : ℝ) ^ 3 / (Real.exp 1 * 10) * u ^ d := by
      rw [← mul_pow]
      exact mul_le_mul den (pow_le_pow_left₀ (by positivity) h _) (by positivity) (by positivity)
    _ ≤ cost q d := by
      change _ ≤ 58 * (d : ℝ) ^ 3 / (Real.exp 1 * 10) * u ^ d / (1 - u)
      exact le_div_self (by positivity) (by linarith) (by linarith)

end Buffer

end LatticeSurgery.Seam.Parallel.Initialization
