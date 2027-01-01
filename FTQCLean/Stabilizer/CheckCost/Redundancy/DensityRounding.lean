/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.Redundancy.SingleDensity
import FTQCLean.Quantum.Code.Qudit.RedundancyBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The logarithmic correction in optimal block length

For binary stabilizer correction of one qubit error at rate
`1-1/a` put `L = log₂(3a)`. The minimum length divided by `a`
lies between `L + log₂ L` and `L + log₂ L + 1 + o(1)`, with
an explicit finite remainder. Both logarithms and the base-three
factor inside the first are forced by packing.
-/

open Filter Real QCode.Redundancy
open scoped Topology

namespace StabCode.SingleDensity

variable {a : ℕ}

noncomputable def address (a : ℕ) := logb 2 (3 * a)

noncomputable def unitLength (a : ℕ) := (densitySize a : ℝ) / a

/-- Residual after both terms of order at least `log log a`
and the constant `log₂ 3`. -/
noncomputable def residual (a : ℕ) := unitLength a - address a - logb 2 (address a)

/-- Explicit error above one unit of rounding. -/
noncomputable def remainder (a : ℕ) :=
  logb 2 (1 + (logb 2 (address a) + 4) / address a)

theorem address_ge (ha : 2 ≤ a) : 2 ≤ address a := by
  have hw : (2 : ℝ) ≤ a := by exact_mod_cast ha
  have h := logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
    (by norm_num : (0 : ℝ) < 2 ^ 2) (by linarith : (2 : ℝ) ^ 2 ≤ 3 * a)
  rw [logb_pow, logb_self_eq_one (by norm_num)] at h
  simpa [address] using h

theorem unit_bounds (ha : 2 ≤ a) :
    (densityBase a : ℝ) ≤ unitLength a ∧ unitLength a ≤ densityBase a + (1 : ℝ) := by
  have hp : (0 : ℝ) < a := by exact_mod_cast (by omega : 0 < a)
  obtain ⟨hl, hu⟩ := densitySize_bounds ha
  rw [unitLength, le_div_iff₀ hp, div_le_iff₀ hp]
  exact ⟨by exact_mod_cast hl, by exact_mod_cast hu⟩

theorem base_precise (ha : 2 ≤ a) :
    address a + logb 2 (address a) ≤ (densityBase a : ℝ) ∧
      (densityBase a : ℝ) ≤ address a + logb 2 (address a + 2) + 1 := by
  have hp : (0 : ℝ) < a := by exact_mod_cast (by omega : 0 < a)
  have h₀ := address_ge ha
  have hl : 0 < address a := by linarith
  have h₂ : (1 : ℝ) < 2 := by norm_num
  have h₃ : 2 ≤ 2 := le_rfl
  let m := Nat.clog 2 (3 * a)
  let v := 3 * a * m + 1
  have hm : address a ≤ (m : ℝ) := by
    have ht : 3 * a ≤ 2 ^ m := Nat.le_pow_clog (by decide) _
    exact logb_le_power h₃ (by positivity) (by exact_mod_cast ht)
  have hm' : (m : ℝ) ≤ address a + 1 := by
    simpa [address] using clog_upper h₃ (3 * a)
  have hv : (v : ℝ) = 3 * a * m + 1 := by simp [v]
  have hv' : 0 < (v : ℝ) := by rw [hv]; positivity
  constructor
  · have ht : 3 * (a : ℝ) * address a ≤ (2 : ℝ) ^ densityBase a := by
      apply le_trans (b := (v : ℝ))
      · rw [hv]
        exact (mul_le_mul_of_nonneg_left hm (by positivity)).trans (by linarith)
      exact_mod_cast (show v ≤ 2 ^ densityBase a from Nat.le_pow_clog (by decide) _)
    have hh := logb_le_power h₃ (by positivity) (by simpa using ht :
      3 * (a : ℝ) * address a ≤ ((2 : ℕ) : ℝ) ^ densityBase a)
    rw [logb_mul (by positivity) hl.ne'] at hh
    simpa [address] using hh
  have hw : (v : ℝ) ≤ 3 * a * (address a + 2) := by
    rw [hv]
    have hx : 2 ≤ (a : ℝ) := by exact_mod_cast ha
    nlinarith [mul_le_mul_of_nonneg_left hm' hp.le]
  have ht := logb_le_logb_of_le h₂ hv' hw
  rw [logb_mul (by positivity) (by positivity)] at ht
  have hh : (densityBase a : ℝ) ≤ logb 2 v + 1 := by
    simpa [densityBase, v, m] using clog_upper h₃ v
  change logb 2 v ≤ address a + _ at ht
  linarith

theorem base_bounds (ha : 2 ≤ a) :
    address a + logb 2 (address a) ≤ (densityBase a : ℝ) ∧
      (densityBase a : ℝ) ≤ address a + logb 2 (address a) + 2 := by
  obtain ⟨hl, hu⟩ := base_precise ha
  have := address_ge ha
  have hp : 0 < address a := by linarith
  have hg := logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity)
    (by linarith : address a + 2 ≤ address a * 2)
  rw [logb_mul hp.ne' (by norm_num), logb_self_eq_one (by norm_num)] at hg
  exact ⟨hl, by linarith⟩

theorem residual_bounds (ha : 2 ≤ a) : 0 ≤ residual a ∧ residual a ≤ 1 + remainder a := by
  have hp : (2 : ℝ) ≤ a := by exact_mod_cast ha
  have h₀ := address_ge ha
  have hl : 0 < address a := by linarith
  obtain ⟨hb, hb'⟩ := base_bounds ha
  obtain ⟨hu, hu'⟩ := unit_bounds ha
  have h₂ : (1 : ℝ) < 2 := by norm_num
  have hx := logb_nonneg h₂ (by linarith : 1 ≤ address a)
  have hh : unitLength a ≤ address a + logb 2 (address a + logb 2 (address a) + 4) + 1 := by
    by_cases hf : SingleFits (densityBase a * a) (densityBase a)
    · have he : densitySize a ≤ densityBase a * a := by
        simpa [densityTry, hf] using (densitySize_le_try (a := a) (j := 0) (by decide))
      have hs : unitLength a ≤ (densityBase a : ℝ) := by
        rw [unitLength, div_le_iff₀ (by linarith : (0 : ℝ) < a)]
        exact_mod_cast he
      have hg := logb_le_logb_of_le h₂ (by positivity : 0 < address a + 2)
        (show _ ≤ address a + logb 2 (address a) + 4 by linarith)
      linarith [(base_precise ha).2]
    have he : 2 ^ densityBase a < 3 * (densityBase a * a) + 12 :=
      lt_of_not_ge (fun h => hf (.inr (.inr h)))
    have he' : (2 : ℝ) ^ densityBase a < 3 * ((densityBase a : ℝ) * a) + 12 :=
      by exact_mod_cast he
    have he'' : (2 : ℝ) ^ densityBase a ≤ 3 * a * (address a + logb 2 (address a) + 4) := by
      nlinarith [mul_le_mul_of_nonneg_left hb' (Nat.cast_nonneg a)]
    have ht := logb_le_logb_of_le h₂ (by positivity) he''
    rw [logb_pow, logb_self_eq_one h₂, logb_mul (by positivity) (by positivity)] at ht
    change _ ≤ address a + _ at ht
    linarith
  have hw : 1 + (logb 2 (address a) + 4) / address a =
      (address a + logb 2 (address a) + 4) / address a := by
    field_simp
    ring
  rw [residual, remainder, hw, logb_div (by positivity) hl.ne']
  constructor <;> linarith

theorem address_atTop : Tendsto address atTop atTop :=
  (tendsto_logb_atTop (by norm_num : (1 : ℝ) < 2)).comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 3))

theorem logb_ratio : Tendsto (fun t : ℝ => logb 2 t / t) atTop (𝓝 0) := by
  have h := isLittleO_log_id_atTop.tendsto_div_nhds_zero.div_const (log 2)
  simpa only [id_eq, zero_div, logb, div_right_comm (log _) (log 2)] using h

theorem remainder_limit : Tendsto remainder atTop (𝓝 0) := by
  have h := ((logb_ratio.comp address_atTop).add (address_atTop.const_div_atTop 4)).const_add 1
  have hh := h.logb (b := 2) (by norm_num)
  unfold remainder
  simpa [Function.comp_def, add_div] using hh

/-- The second term is unavoidable even when the length and
number of checks may both be optimized. -/
theorem second_order :
    Tendsto (fun a => (unitLength a - address a) / logb 2 (address a)) atTop (𝓝 1) := by
  have ht := (tendsto_logb_atTop (by norm_num : (1 : ℝ) < 2)).comp address_atTop
  have hu : Tendsto (fun a => 1 + 3 / logb 2 (address a)) atTop (𝓝 1) := by
    simpa using (ht.const_div_atTop 3).const_add 1
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
  · filter_upwards [eventually_ge_atTop 2, ht.eventually (eventually_gt_atTop 0)] with a ha h
    change 0 < logb 2 (address a) at h
    rw [le_div_iff₀ h]
    linarith [(unit_bounds ha).1, (base_bounds ha).1]
  filter_upwards [eventually_ge_atTop 2, ht.eventually (eventually_gt_atTop 0)] with a ha h
  change 0 < logb 2 (address a) at h
  rw [div_le_iff₀ h, add_mul, div_mul_cancel₀ _ h.ne']
  linarith [(unit_bounds ha).2, (base_bounds ha).2]

end StabCode.SingleDensity
