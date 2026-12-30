/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Analysis.CeilingFrequency

/-!
# Square-root phases with a slowly changing correction

The slope on the interval starting at `t²` is `1/(2t)` up
to a uniformly vanishing error in the values. This gives the
ceiling frequency law for `m√k + f(k)` whenever the variation
of `f` over each square interval tends to zero. In particular,
one can add an arbitrary multiple of `k^β` for `0 ≤ β < 1/2`.
-/

open Filter Real Topology

namespace CeilingGrid

/-- A vanishing change from the most recent square. -/
def Slow (f : ℕ → ℝ) : Prop :=
  Tendsto (fun k => f k - f (k.sqrt ^ 2)) atTop (𝓝 0)

variable {f : ℕ → ℝ} {β : ℝ}

theorem Slow.affine (hf : Slow f) (a b : ℝ) : Slow (fun k => a + b * f k) := by
  have ht := Tendsto.const_mul b hf
  rw [mul_zero] at ht
  exact ht.congr fun k => by ring

private theorem root_large : Tendsto (fun k : ℕ => (k.sqrt : ℝ)) atTop atTop := by
  have ht : Tendsto Nat.sqrt atTop atTop :=
    tendsto_atTop.2 fun n => (eventually_ge_atTop (n ^ 2)).mono fun _ h => Nat.le_sqrt'.mpr h
  exact tendsto_natCast_atTop_atTop.comp ht

private theorem variation {x t : ℝ} (hu : β < 1 / 2) (ht : 0 < t)
    (hx : t ^ 2 ≤ x) (he : x ≤ t ^ 2 + 2 * t) :
    x ^ β - (t ^ 2) ^ β ≤ 2 * t ^ (2 * β - 1) := by
  have hp := lt_of_lt_of_le (pow_pos ht 2) hx
  have hm := Real.rpow_le_rpow_of_nonpos (by positivity) hx (show β - 1 ≤ 0 by linarith)
  rw [Real.rpow_sub_one hp.ne', Real.rpow_sub_one (by positivity)] at hm
  rw [div_le_div_iff₀ hp (by positivity)] at hm
  rw [Real.rpow_sub_one ht.ne', Real.rpow_mul (by positivity), Real.rpow_two]
  apply le_of_mul_le_mul_right _ (pow_pos ht 2)
  have hh : 2 * ((t ^ 2) ^ β / t) * t ^ 2 = (t ^ 2) ^ β * (2 * t) := by field_simp
  rw [hh]
  linarith only [hm, mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (t ^ 2) ^ β)]

theorem slow_pow (hl : 0 ≤ β) (hu : β < 1 / 2) : Slow (fun k : ℕ => (k : ℝ) ^ β) := by
  have ht := ((tendsto_rpow_neg_atTop (by linarith : 0 < 1 - 2 * β)).comp root_large).const_mul 2
  rw [show -(1 - 2 * β) = 2 * β - 1 by ring, mul_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
  · filter_upwards with k
    exact sub_nonneg.mpr (Real.rpow_le_rpow (by positivity) (by exact_mod_cast Nat.sqrt_le' k) hl)
  filter_upwards [root_large.eventually (eventually_gt_atTop 0)] with k hk
  rw [Nat.cast_pow]
  apply variation hu hk (by exact_mod_cast Nat.sqrt_le' k)
  exact_mod_cast show k ≤ k.sqrt ^ 2 + 2 * k.sqrt by nlinarith only [Nat.lt_succ_sqrt' k]

private theorem tangent :
    Tendsto (fun k : ℕ => √(k : ℝ) - k.sqrt -
      ((k - k.sqrt ^ 2 : ℕ) : ℝ) / (2 * k.sqrt)) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (root_large.const_div_atTop (-1))
    tendsto_const_nhds ?_ ?_
  all_goals
    filter_upwards [root_large.eventually (eventually_gt_atTop 0)] with k hk
    have ha : 0 ≤ √(k : ℝ) - k.sqrt := sub_nonneg.mpr Real.nat_sqrt_le_real_sqrt
    have hb : √(k : ℝ) - k.sqrt ≤ 1 :=
      by linarith only [Real.real_sqrt_le_nat_sqrt_succ (a := k)]
    rw [Nat.cast_sub (Nat.sqrt_le' k), Nat.cast_pow]
    field_simp
    linarith only [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ k), ha, hb,
      mul_nonneg (sub_nonneg.mpr hb) ha, sq_nonneg (√(k : ℝ) - k.sqrt)]

theorem Slow.approx (hf : Slow f) (m : ℕ) :
    Approx (fun k : ℕ => (m : ℝ) * √(k : ℝ) + f k) m := by
  refine ⟨fun t => m * (t : ℝ) + f (t ^ 2), ?_⟩
  have ht := (tangent.const_mul (m : ℝ)).add hf
  rw [mul_zero, zero_add] at ht
  apply ht.congr
  intro k
  unfold walk grid
  push_cast
  ring

end CeilingGrid
