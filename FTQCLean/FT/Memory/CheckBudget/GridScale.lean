/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Memory.BlockSize.Sparse
import FTQCLean.FT.Memory.BlockSize.PowerNoise
import FTQCLean.Quantum.Code.Qudit.PowerScaling

/-!
# Address length and the leading cost of aligned power checks

The leading cost is the exact number of paid moments at fixed
radius, and three moments per two errors at growing subpolynomial
radius. Both limits hold for all integer inverse check fractions.
-/

open Real Filter Topology QCode.PowerChecks

namespace StabCode.Memory.RateGrid

variable {a t : ℕ} {α : Type*} {l : Filter α} {A T : α → ℕ}

theorem small_grid (ha : Tendsto A l atTop)
    (hx : Tendsto (fun i => (extra (T i) : ℝ) / unitChecks (A i)) l (𝓝 0)) :
    ∀ᶠ i in l, dimension 2 (T i) ≤ Nat.log 2 (A i) ∧ extra (T i) ≤ Nat.log 2 (A i) := by
  filter_upwards [ha.eventually (eventually_ge_atTop 16),
    hx.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 5)] with i hi hb
  have hu := (unitChecks_range hi).1
  rw [div_lt_div_iff₀ (by positivity) (by norm_num),one_mul] at hb
  have h₁ : extra (T i) * 5 < unitChecks (A i) := by exact_mod_cast hb
  have h₂ : Nat.clog 2 (Nat.log 2 (A i)) ≤ Nat.log 2 (A i) :=
    Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  have h₃ : Nat.clog 2 (2 * T i) ≤ extra (T i) := Nat.clog_mono_right 2 (by omega)
  have h₄ : maxDigits 2 (T i) ≤ Nat.clog 2 (2 * T i) := by
    simpa using maxDigits_le (by decide : 1 < 2) (T i)
  unfold dimension
  unfold unitChecks price at h₁
  omega

theorem small_extra (ha : Tendsto A l atTop) (ht : ∀ᶠ i in l, 1 ≤ T i)
    (hl : Tendsto (fun i => log (T i) / log (A i)) l (𝓝 0)) :
    Tendsto (fun i => (extra (T i) : ℝ) / unitChecks (A i)) l (𝓝 0) := by
  have hu := log_growth ha
  have hp := log_pos (by norm_num : (1 : ℝ) < 2)
  have h₁ := (((hu.const_div_atTop (log 16)).add hl).div_const (log 2)).add
    (hu.const_div_atTop 1)
  have h₂ := h₁.div (checks_ratio ha) (by positivity)
  norm_num at h₂
  refine tendsto_const_nhds.squeeze' h₂ (Eventually.of_forall fun _ => by positivity) ?_
  filter_upwards [ht,hu.eventually (eventually_gt_atTop 0),
    (unitChecks_tendsto ha).eventually (eventually_gt_atTop 0)] with i hi hb hc
  have hv : (extra (T i) : ℝ) ≤ (log 16 + log (T i)) / log 2 + 1 := by
    have hpos : 0 < 16 * T i := by positivity
    have h : extra (T i) ≤ Nat.log 2 (16 * T i) + 1 :=
      Nat.clog_le_of_le_pow (Nat.lt_pow_succ_log_self (by decide) _).le
    have he : (2 : ℝ) ^ Nat.log 2 (16 * T i) ≤ 16 * T i := by
      exact_mod_cast Nat.pow_log_le_self 2 hpos.ne'
    have hh := log_le_log (by positivity) he
    rw [log_pow,log_mul (by norm_num) (by positivity)] at hh
    have h' : (extra (T i) : ℝ) ≤ (Nat.log 2 (16 * T i) : ℝ) + 1 := by exact_mod_cast h
    exact h'.trans (add_le_add_left ((le_div_iff₀ hp).mpr hh) _)
  simp only [Pi.div_apply]
  refine (div_le_div_of_nonneg_right hv hc.le).trans_eq ?_
  field_simp

private theorem relative_cost (ha : 16 ≤ a) (ht : 1 ≤ t)
    (hd : dimension 2 t ≤ Nat.log 2 a) (hx : extra t ≤ Nat.log 2 a) :
    0 ≤ (plan a t : ℝ) / (unitSites a * (t : ℝ)) - (count 2 2 t : ℝ) / t ∧
    (plan a t : ℝ) / (unitSites a * (t : ℝ)) - (count 2 2 t : ℝ) / t ≤
      5 / unitChecks a + 2 * ((extra t : ℝ) / unitChecks a) := by
  obtain ⟨hl,hu,_⟩ := plan_bounds ha ht hd hx
  have hc := (count_range ht).2
  have h₀ := (unitChecks_range ha).1
  have h₁ : a * count 2 2 t * unitChecks a ≤ plan a t := by
    rw [mul_assoc]
    exact (Nat.mul_le_mul_left _ (Nat.le_add_left _ _)).trans hl
  have h₂ : plan a t ≤ a * count 2 2 t * unitChecks a +
      a * t * (5 + 2 * extra t) := by
    rw [mul_assoc,mul_assoc,← mul_add]
    refine hu.trans (Nat.mul_le_mul_left _ ?_)
    have h := Nat.mul_le_mul_right (extra t) (show count 2 2 t ≤ 2 * t by omega)
    rw [mul_assoc] at h
    rw [mul_add,mul_one,mul_add,mul_add t,mul_left_comm t 2]
    omega
  have h₃ : (a : ℝ) * count 2 2 t * unitChecks a ≤ plan a t := by exact_mod_cast h₁
  have h₄ : (plan a t : ℝ) ≤ a * (count 2 2 t : ℝ) * unitChecks a +
      (a : ℝ) * t * (5 + 2 * (extra t : ℝ)) := by exact_mod_cast h₂
  rw [unitSites,Nat.cast_mul]
  constructor
  · field_simp
    linarith only [h₃]
  field_simp
  linarith only [h₄]

theorem normalized (ha : Tendsto A l atTop) (ht : ∀ᶠ i in l, 1 ≤ T i)
    (hx : Tendsto (fun i => (extra (T i) : ℝ) / unitChecks (A i)) l (𝓝 0)) :
    Tendsto (fun i => (plan (A i) (T i) : ℝ) / (unitSites (A i) * (T i : ℝ)) -
      (count 2 2 (T i) : ℝ) / T i) l (𝓝 0) := by
  have hu := ((unitChecks_tendsto ha).const_div_atTop 5).add (hx.const_mul 2)
  rw [mul_zero,add_zero] at hu
  have h := ((ha.eventually (eventually_ge_atTop 16)).and (ht.and (small_grid ha hx))).mono
    fun _ hi => relative_cost hi.1 hi.2.1 hi.2.2.1 hi.2.2.2
  exact tendsto_const_nhds.squeeze' hu (h.mono fun _ hi => hi.1) (h.mono fun _ hi => hi.2)

/-- At fixed radius the coefficient is exactly the integer number
of paid power checks, with a vanishing relative alignment loss. -/
theorem fixed_cost (ha : Tendsto A l atTop) (ht : 1 ≤ t) :
    Tendsto (fun i => (plan (A i) t : ℝ) / unitSites (A i)) l (𝓝 (count 2 2 t : ℝ)) := by
  have h := ((normalized (T := fun _ => t) ha (Eventually.of_forall fun _ => ht)
    ((unitChecks_tendsto ha).const_div_atTop (extra t))).add_const
    ((count 2 2 t : ℝ) / t)).mul_const (t : ℝ)
  simpa only [sub_add_cancel,zero_add,← div_div,div_mul_cancel₀ _
    (by positivity : (t : ℝ) ≠ 0)] using h

/-- The aligned construction costs asymptotically `3/2` nominal
steps per error as the radius grows subpolynomially. -/
theorem growing_cost (ha : Tendsto A l atTop) (ht : Tendsto T l atTop)
    (hl : Tendsto (fun i => log (T i) / log (A i)) l (𝓝 0)) :
    Tendsto (fun i => (plan (A i) (T i) : ℝ) / (unitSites (A i) * (T i : ℝ))) l
      (𝓝 (3 / 2)) := by
  have hh := ht.eventually (eventually_ge_atTop 1)
  have h := (normalized ha hh (small_extra ha hh hl)).add
    (count_limit (by decide : 2 ≤ 2) ht)
  norm_num at h
  exact h

end StabCode.Memory.RateGrid
