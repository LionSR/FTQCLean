/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Analysis.UniformMean
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Transferring a Cesàro limit to power weights

If the unweighted mean tends to `a`, the sum with weights `k^β`
divided by `n^(β+1)` tends to `a/(β+1)` for `-1 < β`. Subtract
the weighted sum from the last weight times the unweighted sum.
The first difference then depends only on the partial sums and
the first difference of the weight.
-/

open Filter Real Topology Finset

namespace PowerMean

section Stolz

variable {x y : ℕ → ℝ} {a : ℝ} (hx : Tendsto x atTop atTop)
  (hp : ∀ᶠ n in atTop, x n < x (n + 1))
  (hh : Tendsto (fun n => (y (n + 1) - y n) / (x (n + 1) - x n)) atTop (𝓝 a))

include hx hp hh

private theorem lower {b : ℝ} (hb : b < a) :
    ∀ᶠ n in atTop, b < y n / x n := by
  obtain ⟨c, hc, hc'⟩ := exists_between hb
  obtain ⟨m, hm⟩ := eventually_atTop.1 (hp.and (hh.eventually_const_lt hc'))
  let d := y m - c * x m
  have hu : ∀ n ≥ m, c * x n + d ≤ y n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => unfold d; linarith
    | succ n hn ih =>
      obtain ⟨h₁, h₂⟩ := hm n hn
      linarith only [(lt_div_iff₀ (sub_pos.mpr h₁)).mp h₂, ih]
  have ht := (hx.const_div_atTop d).const_add c
  rw [add_zero] at ht
  filter_upwards [ht.eventually_const_lt hc, hx.eventually (eventually_gt_atTop 0),
    eventually_ge_atTop m] with n h hp hn
  refine h.trans_le ?_
  rw [le_div_iff₀ hp, add_mul, div_mul_cancel₀ _ hp.ne']
  exact hu n hn

/-- Stolz–Cesàro with an eventually strictly increasing denominator. -/
theorem stolz : Tendsto (fun n => y n / x n) atTop (𝓝 a) := by
  refine tendsto_order.mpr ⟨fun _ hb => lower hx hp hh hb, ?_⟩
  intro b hb
  have ht : Tendsto (fun n => (-y (n + 1) - -y n) / (x (n + 1) - x n)) atTop (𝓝 (-a)) := by
    apply hh.neg.congr
    intro n
    ring
  filter_upwards [lower hx hp (y := fun n => -y n) ht (neg_lt_neg hb)] with n hn
  rwa [neg_div, neg_lt_neg_iff] at hn

end Stolz

/-- Discrete relative increment of a real power. -/
theorem increment (β : ℝ) :
    Tendsto (fun n : ℕ => (n : ℝ) * (((n : ℝ) + 1) ^ β - (n : ℝ) ^ β) / (n : ℝ) ^ β)
      atTop (𝓝 β) := by
  have ht := (hasDerivAt_rpow_const (p := β) (x := 1) (Or.inl one_ne_zero)).tendsto_slope_zero_right
  rw [Real.one_rpow (β - 1), mul_one] at ht
  apply (ht.comp (tendsto_inv_atTop_nhdsGT_zero.comp tendsto_natCast_atTop_atTop)).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [Function.comp_apply, inv_inv, smul_eq_mul, Real.one_rpow]
  rw [show (1 : ℝ) + (n : ℝ)⁻¹ = (n + 1 : ℝ) / n by field_simp,
    Real.div_rpow (by positivity) (by positivity)]
  field_simp

private theorem increment_succ (β : ℝ) :
    Tendsto (fun n : ℕ => ((n : ℝ) + 1) * (((n : ℝ) + 1) ^ β - (n : ℝ) ^ β) / (n : ℝ) ^ β)
      atTop (𝓝 β) := by
  have ht := (increment β).mul (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ) |>.const_add 1)
  rw [add_zero, mul_one] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  field_simp

open UniformMean

variable {β a : ℝ} {f : ℕ → ℝ} (hb : -1 < β) (hf : Tendsto (avg f) atTop (𝓝 a))
include hb hf

/-- Summation by parts with an arbitrary real power above `-1`. -/
theorem weighted :
    Tendsto (fun n => (∑ k ∈ range n, (k : ℝ) ^ β * f k) / (n : ℝ) ^ (β + 1))
      atTop (𝓝 (a / (β + 1))) := by
  let x (n : ℕ) := (n : ℝ) ^ (β + 1)
  let y (n : ℕ) := (n : ℝ) ^ β * ∑ i ∈ range n, f i - ∑ k ∈ range n, (k : ℝ) ^ β * f k
  have hp : 0 < β + 1 := by linarith
  have hx : Tendsto x atTop atTop := (tendsto_rpow_atTop hp).comp tendsto_natCast_atTop_atTop
  have hpos : ∀ᶠ n in atTop, x n < x (n + 1) := by
    filter_upwards with n
    exact Real.rpow_lt_rpow (by positivity) (by exact_mod_cast Nat.lt_succ_self n) hp
  have hd : Tendsto (fun n => (x (n + 1) - x n) / (n : ℝ) ^ β) atTop (𝓝 (β + 1)) := by
    apply ((increment_succ β).add_const 1).congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    unfold x
    rw [Nat.cast_add_one, Real.rpow_add (by positivity), Real.rpow_add (by positivity),
      Real.rpow_one, Real.rpow_one]
    field_simp
    ring
  have hy : Tendsto (fun n => (y (n + 1) - y n) / (n : ℝ) ^ β) atTop (𝓝 (β * a)) := by
    apply ((increment_succ β).mul (hf.comp (tendsto_add_atTop_nat 1))).congr
    intro n
    simp only [Function.comp_apply, y, avg, Nat.cast_add_one, sum_range_succ]
    rw [div_mul_eq_mul_div]
    congr 1
    field_simp
    ring
  have hh : Tendsto (fun n => y n / x n) atTop (𝓝 (β * a / (β + 1))) := by
    apply stolz hx hpos
    apply (hy.div hd hp.ne').congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [Pi.div_apply, div_div_div_cancel_right₀ (by positivity)]
  have ht := hf.sub hh
  rw [show a - β * a / (β + 1) = a / (β + 1) by field_simp; ring] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  unfold avg y x
  rw [Real.rpow_add (by positivity), Real.rpow_one]
  field_simp
  ring

/-- The value of the weighted sequence at zero may be prescribed
separately, for instance when undoing a division by a power of `k`. -/
theorem transfer {v : ℕ → ℝ} (hv : ∀ k : ℕ, 0 < k → v k = (k : ℝ) ^ β * f k) :
    Tendsto (fun n => (∑ k ∈ range n, v k) / (n : ℝ) ^ (β + 1))
      atTop (𝓝 (a / (β + 1))) := by
  let d := v 0 - (0 : ℝ) ^ β * f 0
  have ht : Tendsto (fun n : ℕ => (n : ℝ) ^ (β + 1)) atTop atTop :=
    (tendsto_rpow_atTop (show 0 < β + 1 by linarith)).comp tendsto_natCast_atTop_atTop
  have hh := (weighted hb hf).add (ht.const_div_atTop d)
  rw [add_zero] at hh
  apply hh.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [← add_div]
  congr 1
  induction n, hn using Nat.le_induction with
  | base => simp [d]
  | succ n hn ih =>
    rw [sum_range_succ, sum_range_succ, add_right_comm, ih, hv n hn]

end PowerMean
