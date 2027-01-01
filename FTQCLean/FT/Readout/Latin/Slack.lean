/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Readout.Latin.Curve
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Translating a time budget into a cut

Writing the deadline as `(2u-1)e+s`, find the appropriate power
of two and number of full data layers. The number of full layers
is `s + O(log s)`, so the distinction disappears at first order.
-/

open Filter Topology

noncomputable section

namespace PauliReadout.Latin

/-- Exponent for an offset of `s` ticks past `(2u-1)e`. -/
def offset (s : ℕ) :=
  let z := Nat.log 2 s
  if s + z < 2 * 2 ^ z then z else z + 1

theorem offset_bounds {s : ℕ} (hs : 2 ≤ s) :
    2 ^ offset s < s + offset s ∧ s + offset s < 2 * 2 ^ offset s ∧
      1 ≤ offset s ∧ offset s ≤ s := by
  let z := Nat.log 2 s
  have hz : 1 ≤ z := Nat.le_log_of_pow_le (by decide) hs
  have hy : 2 ^ z ≤ s := Nat.pow_log_le_self _ (by omega)
  have hl : z < 2 ^ z := Nat.lt_two_pow_self
  have hu := Nat.lt_pow_succ_log_self (by decide : 1 < 2) s
  change s < 2 ^ (z + 1) at hu
  change _ ∧ _ ∧ _ ∧ _
  by_cases h : s + z < 2 * 2 ^ z
  · rw [show offset s = z from ite_eq_left h]
    omega
  rw [show offset s = z + 1 from ite_eq_right h, pow_succ']
  rw [pow_succ'] at hu
  omega

private theorem offset_large : Tendsto offset atTop atTop := by
  refine tendsto_atTop.mpr fun m => ?_
  filter_upwards [eventually_ge_atTop 2, eventually_ge_atTop (2 * 2 ^ m)] with s hs h
  have hh := (offset_bounds hs).2.1
  by_contra! hm
  have := Nat.pow_le_pow_right (by decide : 0 < 2) hm.le
  omega

theorem offset_small : Tendsto (fun s : ℕ => (offset s : ℝ) / s) atTop (𝓝 0) := by
  have h := (tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1 : ℝ) < 2)).comp
    offset_large
  have hh : Tendsto (fun s : ℕ => (offset s : ℝ) / (2 : ℝ) ^ offset s * 2) atTop (𝓝 0) := by
    simpa only [Function.comp_def, pow_one, zero_mul] using h.mul_const 2
  refine tendsto_const_nhds.squeeze' hh (Eventually.of_forall fun _ => by positivity) ?_
  filter_upwards [eventually_ge_atTop 2] with s hs
  have hi : 2 ^ offset s ≤ 2 * (s : ℝ) := by
    have ho := offset_bounds hs
    exact_mod_cast (show 2 ^ offset s ≤ 2 * s by omega)
  have hp : 0 < s := by omega
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg (α := ℝ) (offset s))]

/-- Converting the cut expression back to the time budget. -/
theorem offset_ratio :
    Tendsto (fun s : ℕ => (s : ℝ) / (((s + offset s : ℕ) : ℝ) - 1)) atTop (𝓝 1) := by
  have hh := ((offset_small.const_add 1).sub
    ((tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop 1))
  rw [add_zero, sub_zero] at hh
  have hl := hh.inv₀ one_ne_zero
  rw [inv_one] at hl
  refine hl.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with s hs
  have hh' : 0 < s := by omega
  rw [Nat.cast_add]
  conv_rhs => rw [← inv_div]
  congr 1
  field_simp

variable {s : ℕ → ℕ} {u : ℕ}

theorem offset_load (a : ℕ) (hs : Tendsto s atTop atTop) :
    Tendsto (fun e => load a (2 ^ offset (s e))) atTop (𝓝 (a : ℝ)) := by
  have ht := tendsto_natCast_atTop_atTop (R := ℝ) |>.comp
    ((tendsto_pow_atTop_atTop_of_one_lt (by decide : (1 : ℕ) < 2)).comp (offset_large.comp hs))
  have hh := (ht.const_div_atTop (a : ℝ)).const_sub (a : ℝ)
  rw [sub_zero] at hh
  refine hh.congr' (Eventually.of_forall fun e => ?_)
  simp only [Function.comp_apply, load]
  field_simp

theorem offset_slow (hu : 2 ≤ u) (hs : Tendsto s atTop atTop)
    (hr : Tendsto (fun e => (s e : ℝ) / ((2 : ℝ) ^ e) ^ (2 * u - 2)) atTop (𝓝 0)) :
    Tendsto (fun e => ((s e + offset (s e) : ℕ) : ℝ) / ((2 : ℝ) ^ e) ^ (2 * u - 2))
      atTop (𝓝 0) ∧
    ∀ᶠ e in atTop, 3 * u ≤ s e + offset (s e) ∧
      2 ^ offset (s e) < s e + offset (s e) ∧
      s e + offset (s e) < 2 * 2 ^ offset (s e) ∧
      offset (s e) < (2 * u - 2) * e ∧
      deadline u (offset (s e)) (s e + offset (s e)) e = (2 * u - 1) * e + s e := by
  have hd : Tendsto (fun e => ((s e + offset (s e) : ℕ) : ℝ) / ((2 : ℝ) ^ e) ^ (2 * u - 2))
      atTop (𝓝 0) := by
    have hh := hr.const_mul 2
    rw [mul_zero] at hh
    refine tendsto_const_nhds.squeeze' hh (Eventually.of_forall fun _ => by positivity) ?_
    filter_upwards [hs.eventually (eventually_ge_atTop 2)] with e he
    rw [← mul_div_assoc]
    have := (offset_bounds he).2.2.2
    gcongr
    exact_mod_cast (show s e + offset (s e) ≤ 2 * s e by omega)
  refine ⟨hd, ?_⟩
  filter_upwards [hd.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)),
    hs.eventually (eventually_ge_atTop (3 * u))] with e he hh
  obtain ⟨hl, hv, _⟩ := offset_bounds (show 2 ≤ s e by omega)
  have ht : s e + offset (s e) < 2 ^ ((2 * u - 2) * e) := by
    rw [div_lt_one (by positivity), ← pow_mul, mul_comm e] at he
    exact_mod_cast he
  have hp : offset (s e) < (2 * u - 2) * e := by
    by_contra! hi
    exact not_le_of_gt (hl.trans ht) (Nat.pow_le_pow_right (by decide) hi)
  have hq := Nat.mul_le_mul_right e (show 2 * u - 2 ≤ 2 * u - 1 by omega)
  exact ⟨by omega, hl, hv, hp, by unfold deadline; omega⟩

end PauliReadout.Latin
