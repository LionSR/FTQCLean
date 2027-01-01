/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.Hamming.InterleavedScaling
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Leading constant for the smallest interleaved block

New scaling theorem. Fix an integer `c ≥ 2`. To reach distance `D`
at rate at least `1 - 1/c`, allow components on at most `2cL` qubits
where `L = ⌈log₂ D⌉`. Among all interleaved CSS codes subject to these
requirements, the minimum block length `N` satisfies
`log₂ N ~ L log₂ L`. This optimum refers to data qubits of ideal codes.
-/

open Filter Topology Real

namespace CSSCode.Length

noncomputable section

def lengths (c D : ℕ) : Set ℕ :=
  {n | ∃ k, 0 < k ∧ InterleavedParameters (2 * c * Nat.clog 2 D) D D n k ∧
    (c - 1) * n ≤ c * k}

/-- Minimum physical length. Theorems below give a witness for all
`c ≥ 2` and `D ≥ 2`. -/
def minimum (c D : ℕ) := sInf (lengths c D)

variable {c D : ℕ}

theorem size_mem (hc : 2 ≤ c) (hD : 2 ≤ D) : size c (Nat.clog 2 D) ∈ lengths c D := by
  obtain ⟨h, hk, hr⟩ := feasible hc hD rfl
  exact ⟨_, hk, h, hr⟩

theorem minimum_mem (hc : 2 ≤ c) (hD : 2 ≤ D) : minimum c D ∈ lengths c D :=
  Nat.sInf_mem ⟨_, size_mem hc hD⟩

/-- Two-sided bounds including the correction terms at finite distance. -/
theorem minimum_bounds (hc : 2 ≤ c) (hD : 2 ≤ D) :
    let L := Nat.clog 2 D
    let w := Nat.log 2 L
    L * w ≤ Nat.log 2 (minimum c D) + L * ((2 * c + 1) * (Nat.clog 2 (w + 1) + 1)) ∧
    Nat.log 2 (minimum c D) ≤ L * (w + (Nat.clog 2 (2 * c) + 1)) := by
  constructor
  · obtain ⟨k, hk, h, hr⟩ := minimum_mem hc hD
    have h1 : 1 ≤ 2 * c * Nat.clog 2 D :=
      Nat.mul_pos (by omega) (Nat.clog_pos (by decide) hD)
    have h2 : minimum c D - k ≤ 1 * k := by
      have h3 : c * k = (c - 1) * k + k := by
        rw [← Nat.succ_mul, show (c - 1).succ = c by omega]
      have h4 := Nat.le_mul_of_pos_left (minimum c D - k) (by omega : 0 < c - 1)
      rw [Nat.mul_sub_left_distrib] at h4
      omega
    simpa using log_lower h hk rfl h1 le_rfl h2
  · exact (Nat.log_mono_right (Nat.sInf_le (size_mem hc hD))).trans (log_upper c _)

private theorem levels_atTop :
    Tendsto (fun D => Nat.clog 2 D) atTop atTop := by
  refine tendsto_atTop.2 fun u => ?_
  filter_upwards [eventually_ge_atTop (2 ^ u)] with D hD
  simpa [Nat.clog_pow _ _ (by decide : 1 < 2)] using Nat.clog_mono_right 2 hD

private theorem bits_atTop :
    Tendsto (fun D => Nat.log 2 (Nat.clog 2 D)) atTop atTop := by
  refine tendsto_atTop.2 fun u => ?_
  filter_upwards [levels_atTop.eventually (eventually_ge_atTop (2 ^ u))] with D hD
  exact (Nat.le_log_iff_pow_le (by decide : 1 < 2)
    (ne_of_gt (lt_of_lt_of_le (by positivity) hD))).mpr hD

theorem clog_succ_sublinear :
    Tendsto (fun w : ℕ => ((Nat.clog 2 (w + 1) : ℝ) + 1) / w) atTop (𝓝 0) := by
  have hw : Tendsto (fun w : ℕ => (w : ℝ) + 1) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add (tendsto_const_nhds (x := 1))
  have h1 : Tendsto (fun w : ℕ => logb 2 ((w : ℝ) + 1) / w) atTop (𝓝 0) := by
    simpa [Function.comp_def, add_assoc] using
      (tendsto_pow_logb_div_mul_add_atTop (b := 2) 1 (-1) 1 one_ne_zero).comp hw
  have h2 : Tendsto (fun w : ℕ => (2 : ℝ) / w) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  apply squeeze_zero (fun _ => by positivity) _ (by simpa using h1.add h2)
  intro w
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have h3 : Nat.clog 2 (w + 1) ≤ Nat.log 2 (w + 1) + 1 :=
    Nat.clog_le_of_le_pow (Nat.lt_pow_succ_log_self (by decide) _).le
  have h4 := natLog_le_logb (w + 1) 2
  have h5 := Nat.cast_le (α := ℝ) |>.mpr h3
  push_cast at h4 h5
  linarith

/-- **Optimal leading block-size law** at rate `≥ 1-1/c` with
component length capped by `2c⌈log₂ D⌉`, for every fixed `c ≥ 2`. -/
theorem minimum_scaling (hc : 2 ≤ c) :
    Tendsto (fun D => (Nat.log 2 (minimum c D) : ℝ) /
      (Nat.clog 2 D * (Nat.log 2 (Nat.clog 2 D) : ℝ))) atTop (𝓝 1) := by
  let L (D : ℕ) := Nat.clog 2 D
  let w (D : ℕ) := Nat.log 2 (L D)
  let err (D : ℕ) := ((Nat.clog 2 (w D + 1) : ℝ) + 1) / w D
  have h0 : Tendsto err atTop (𝓝 0) := clog_succ_sublinear.comp bits_atTop
  have h1 : Tendsto (fun D => 1 - (2 * (c : ℝ) + 1) * err D) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (h0.const_mul (2 * (c : ℝ) + 1))
  have h2 : Tendsto (fun D => ((Nat.clog 2 (2 * c) : ℝ) + 1) / w D) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp bits_atTop)
  have h3 : Tendsto (fun D => 1 + ((Nat.clog 2 (2 * c) : ℝ) + 1) / w D) atTop (𝓝 1) := by
    simpa using h2.const_add 1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 h3 ?_ ?_
  · filter_upwards [eventually_ge_atTop 2, bits_atTop.eventually (eventually_gt_atTop 0)]
      with D hD hw
    have hL : 0 < L D := Nat.clog_pos (by decide) hD
    change 0 < w D at hw
    change 1 - _ * (((Nat.clog 2 (w D + 1) : ℝ) + 1) / w D) ≤
      _ / ((L D : ℝ) * w D)
    have hle := Nat.cast_le (α := ℝ) |>.mpr (minimum_bounds hc hD).1
    push_cast at hle
    field_simp
    unfold w L
    linarith
  · filter_upwards [eventually_ge_atTop 2, bits_atTop.eventually (eventually_gt_atTop 0)]
      with D hD hw
    have hL : 0 < L D := Nat.clog_pos (by decide) hD
    change 0 < w D at hw
    change _ / ((L D : ℝ) * w D) ≤ 1 + _ / (w D : ℝ)
    have hle := Nat.cast_le (α := ℝ) |>.mpr (minimum_bounds hc hD).2
    push_cast at hle
    field_simp
    unfold w L
    linarith

end

end CSSCode.Length
