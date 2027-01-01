/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.TensorCodes.LogLinearRobust
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Dependence of local code guarantees on the rate margin

The limits describe the certified constants in `SparseScale.exists_robust`,
as the minimum permitted rate or dual rate `1/E` tends to zero.
-/

open Filter Topology Real

namespace LinearCode.SparseScale

noncomputable section

theorem bits_limit : Tendsto (fun E : ℕ => (bits E : ℝ) / logb 2 E) atTop (𝓝 1) := by
  have hn : Tendsto (fun E : ℕ => logb 2 E) atTop atTop :=
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const
      (log_pos (by norm_num))
  have hu : Tendsto (fun E : ℕ => 1 + (logb 2 48 + 1) / logb 2 E) atTop (𝓝 1) := by
    simpa using (hn.const_div_atTop (logb 2 48 + 1)).const_add 1
  have he (E : ℕ) (hE : 1 < E) :
      1 ≤ (bits E : ℝ) / logb 2 E ∧
      (bits E : ℝ) / logb 2 E ≤ 1 + (logb 2 48 + 1) / logb 2 E := by
    have hE' : (1 : ℝ) < E := by exact_mod_cast hE
    have hl : 0 < logb 2 E := Real.logb_pos (by norm_num) hE'
    have h : bits E = ⌈logb 2 (48 * E)⌉₊ := by
      simpa [bits] using (natCeil_logb_natCast 2 (48 * E)).symm
    rw [h,logb_mul (by norm_num) (by positivity),le_div_iff₀ hl,one_mul,
      div_le_iff₀ hl,add_mul,one_mul,div_mul_cancel₀ _ hl.ne']
    have h48 : 0 < logb 2 48 := Real.logb_pos (by norm_num) (by norm_num)
    exact ⟨(le_add_of_nonneg_left h48.le).trans (Nat.le_ceil _),
      (Nat.ceil_lt_add_one (add_pos h48 hl).le).le.trans (by linarith)⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    ((eventually_gt_atTop 1).mono fun E h => (he E h).1)
    ((eventually_gt_atTop 1).mono fun E h => (he E h).2)

/-- The distance guarantee is asymptotic to `1/(24 E log₂ E)`. -/
theorem distance_limit :
    Tendsto (fun E : ℕ => distance E * (E * logb 2 E)) atTop (𝓝 (1/24)) := by
  have h := bits_limit.inv₀ one_ne_zero
  have hh := h.div_const 24
  rw [inv_one] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with E hE
  have := bits_pos hE
  simp only [distance,divisor,Nat.cast_mul,Nat.cast_ofNat,inv_div]
  field_simp

/-- The product expansion is asymptotic to `1/(1536 E² log₂² E)`. -/
theorem expansion_limit :
    Tendsto (fun E : ℕ => expansion E * (E * logb 2 E) ^ 2) atTop (𝓝 (1/1536)) := by
  have h := (distance_limit.pow 2).const_mul (3/8)
  norm_num at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with E hE
  have := divisor_pos hE
  unfold distance expansion
  field_simp

/-- For rates in `[1/4,3/4]` both sides have the certified
distance `1/768` and product expansion `1/1,572,864`. -/
theorem quarter :
    distance 4 = 1 / 768 ∧ expansion 4 = 1 / 1572864 := by
  have hd : divisor 4 = 768 := by decide
  norm_num [distance,expansion,hd]

/-- Compared with `exists_linear_robust_of_le` at the same dimensions. -/
theorem quarter_gain :
    21 * (1 / (1024 * (4 : ℝ)^2)) < distance 4 ∧
    682 * (1 / (2^22 * (4 : ℝ)^4)) < expansion 4 := by
  rw [quarter.1,quarter.2]
  norm_num

end

end LinearCode.SparseScale
