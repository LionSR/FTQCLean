/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.SurfaceRollReadNoise

/-!
# The destructive readout penalty vanishes at fixed physical rate

Use the square's actual number of measured qubits.
-/

open Finset Matrix SurfaceComputation
open SurfaceGrowth PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Initialization.Rolling.Read

open SurfaceComputation.Window FrameDem

open Filter
open scoped Topology

variable {p : ℝ}

theorem decay (hr : 2 * Real.exp 1 * 6 * Real.sqrt p < 1) :
    Tendsto (fun m => risk m p) atTop (𝓝 0) := by
  let r := 2 * Real.exp 1 * 6 * Real.sqrt p
  have t := tendsto_pow_const_mul_const_pow_of_lt_one 2 (by positivity : 0 ≤ r) hr
  have h := (((t.comp (tendsto_add_atTop_nat 1)).add (t.mul_const r)).div_const
    (Real.exp 1 * 6)).div_const (1 - r)
  simp only [zero_mul, add_zero, zero_div] at h
  refine h.congr' (Eventually.of_forall fun m => ?_)
  simp only [Function.comp_apply, risk, clusterBound, card_surfaceQubit,
    Nat.cast_add, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat, r]
  rw [pow_succ _ m]
  ring

theorem reliability_limit (hp : 0 ≤ p) (hu : p ≤ 1)
    (hr : 2 * Real.exp 1 * 6 * Real.sqrt p < 1) :
    Tendsto (fun m => reliability m p) atTop (𝓝 1) := by
  have h := (tendsto_const_nhds (x := (1 : ℝ))).sub (decay hr)
  rw [sub_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h tendsto_const_nhds
    (fun m => budget m hp hu hr) ?_
  intro m
  unfold reliability Odds.chance
  exact (sum_le_sum_of_subset_of_nonneg (subset_univ _)
    (fun L _ _ => faultWeight_nonneg (fun _ => hp) (fun _ => hu) L)).trans_eq (sum_faultWeight _)

end LatticeSurgery.Seam.Parallel.Initialization.Rolling.Read
