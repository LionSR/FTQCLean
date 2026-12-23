/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Halpern iteration

For a nonexpansive map `T` on a real normed space and an anchor `x₀`, the Halpern
(anchored) iteration is
`x_{k+1} = β_k x₀ + (1 - β_k) T x_k` with `β_k = 1 / (k + 2)`.
Unlike Krasnosel'skiĭ–Mann, it pulls back towards the anchor with a vanishing weight.
This holds in any normed space, with no inner product.

## Main results

* `dist_fixed_le`: the iterates stay in the ball of radius `‖x₀ - x*‖` around any fixed point.
* `anchor_le`: `‖x₀ - T x_k‖ ≤ 2 ‖x₀ - x*‖`.
* `step_rec`: `(k+3) d_{k+1} ≤ M / (k+2) + (k+2) d_k` for the step lengths
  `d_k = ‖x_{k+1} - x_k‖`.
* `step_le`: `(k+2) d_k ≤ 2 d_0 + M Σ_{j<k} 1/(j+2)`.
* `residual_le`: **rate** `‖x_k - T x_k‖ ≤ M (2 + Σ_{j<k} 1/(j+2)) / (k+2)`, i.e.
  `O(log k / k)`, where `M = 2 ‖x₀ - x*‖`.
* `tendsto_residual`: hence `‖x_k - T x_k‖ → 0`.
-/

open Finset Filter Topology

namespace Halpern

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Anchoring weights `β_k = 1 / (k + 2)`. -/
noncomputable def β (k : ℕ) : ℝ := 1 / (k + 2)

theorem β_pos (k : ℕ) : 0 < β k := by unfold β; positivity

theorem β_le_one (k : ℕ) : β k ≤ 1 := by
  unfold β
  rw [div_le_one (by positivity)]
  linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]

/-- The shifted harmonic sum is logarithmic. -/
theorem sum_le_log (k : ℕ) : ∑ j ∈ range k, 1 / ((j : ℝ) + 2) ≤ 1 + Real.log k := by
  refine le_trans ?_ (harmonic_le_one_add_log k)
  simp only [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
  refine sum_le_sum fun j _ => ?_
  rw [one_div]
  push_cast
  gcongr
  linarith

/-- The Halpern iterates. -/
noncomputable def iter (T : E → E) (x₀ : E) : ℕ → E
  | 0 => x₀
  | k + 1 => β k • x₀ + (1 - β k) • T (iter T x₀ k)

theorem iter_succ (T : E → E) (x₀ : E) (k : ℕ) :
    iter T x₀ (k + 1) = β k • x₀ + (1 - β k) • T (iter T x₀ k) := rfl

variable {T : E → E} (hT : ∀ x y, ‖T x - T y‖ ≤ ‖x - y‖) {x₀ p : E} (hp : T p = p)
include hT hp

/-- **Boundedness.**  The iterates never leave the ball `B(p, ‖x₀ - p‖)`. -/
theorem dist_fixed_le (k : ℕ) : ‖iter T x₀ k - p‖ ≤ ‖x₀ - p‖ := by
  induction k with
  | zero => simp [iter]
  | succ k ih =>
    have e : iter T x₀ (k + 1) - p = β k • (x₀ - p) + (1 - β k) • (T (iter T x₀ k) - T p) := by
      rw [iter_succ, hp]; module
    have h0 := β_pos k
    have h1 := β_le_one k
    rw [e]
    calc ‖β k • (x₀ - p) + (1 - β k) • (T (iter T x₀ k) - T p)‖
        ≤ β k * ‖x₀ - p‖ + (1 - β k) * ‖T (iter T x₀ k) - T p‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul, norm_smul, Real.norm_of_nonneg h0.le,
            Real.norm_of_nonneg (by linarith)]
      _ ≤ β k * ‖x₀ - p‖ + (1 - β k) * ‖x₀ - p‖ := by
          have : 0 ≤ 1 - β k := by linarith
          gcongr
          exact (hT _ _).trans ih
      _ = ‖x₀ - p‖ := by ring

/-- The anchor stays within `2 ‖x₀ - p‖` of every `T x_k`. -/
theorem anchor_le (k : ℕ) : ‖x₀ - T (iter T x₀ k)‖ ≤ 2 * ‖x₀ - p‖ := by
  calc ‖x₀ - T (iter T x₀ k)‖ = ‖(x₀ - p) - (T (iter T x₀ k) - T p)‖ := by
        rw [hp]; congr 1; abel
    _ ≤ ‖x₀ - p‖ + ‖T (iter T x₀ k) - T p‖ := norm_sub_le _ _
    _ ≤ ‖x₀ - p‖ + ‖x₀ - p‖ := by
        gcongr; exact (hT _ _).trans (dist_fixed_le hT hp k)
    _ = 2 * ‖x₀ - p‖ := by ring

/-- **Step recursion.**  With `d_k = ‖x_{k+1} - x_k‖` and `M = 2 ‖x₀ - p‖`,
`(k+3) d_{k+1} ≤ M/(k+2) + (k+2) d_k`. -/
theorem step_rec (k : ℕ) :
    (k + 3) * ‖iter T x₀ (k + 2) - iter T x₀ (k + 1)‖ ≤
      2 * ‖x₀ - p‖ / (k + 2) + (k + 2) * ‖iter T x₀ (k + 1) - iter T x₀ k‖ := by
  set a := iter T x₀ k
  set b := iter T x₀ (k + 1)
  have hb : iter T x₀ (k + 2) = β (k + 1) • x₀ + (1 - β (k + 1)) • T b := iter_succ T x₀ (k + 1)
  have hb' : b = β k • x₀ + (1 - β k) • T a := iter_succ T x₀ k
  have e : iter T x₀ (k + 2) - b =
      (β (k + 1) - β k) • (x₀ - T a) + (1 - β (k + 1)) • (T b - T a) := by
    rw [hb]; nth_rewrite 2 [hb']; module
  have hβ : β k - β (k + 1) = 1 / ((k + 2) * (k + 3)) := by
    unfold β; push_cast; field_simp; ring
  have hβ1 : 1 - β (k + 1) = (k + 2) / (k + 3) := by
    unfold β; push_cast; field_simp; ring
  have hk : (0 : ℝ) < k + 2 := by positivity
  have hk3 : (0 : ℝ) < k + 3 := by positivity
  have hA := anchor_le hT hp (x₀ := x₀) k
  have hTb := hT b a
  have hn : ‖iter T x₀ (k + 2) - b‖ ≤
      1 / ((k + 2) * (k + 3)) * (2 * ‖x₀ - p‖) + (k + 2) / (k + 3) * ‖b - a‖ := by
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, hβ1, Real.norm_eq_abs, abs_sub_comm, hβ,
      abs_of_pos (by positivity), Real.norm_of_nonneg (by positivity)]
    gcongr
  calc (k + 3) * ‖iter T x₀ (k + 2) - b‖
      ≤ (k + 3) * (1 / ((k + 2) * (k + 3)) * (2 * ‖x₀ - p‖) + (k + 2) / (k + 3) * ‖b - a‖) := by
        gcongr
    _ = 2 * ‖x₀ - p‖ / (k + 2) + (k + 2) * ‖b - a‖ := by field_simp

/-- **Telescoped step bound.**  `(k+2) d_k ≤ 2 d_0 + M Σ_{j<k} 1/(j+2)`. -/
theorem step_le (k : ℕ) :
    (k + 2) * ‖iter T x₀ (k + 1) - iter T x₀ k‖ ≤
      2 * ‖iter T x₀ 1 - x₀‖ + 2 * ‖x₀ - p‖ * ∑ j ∈ range k, 1 / ((j : ℝ) + 2) := by
  induction k with
  | zero => simp [iter]
  | succ k ih =>
    have h := step_rec hT hp (x₀ := x₀) k
    rw [sum_range_succ]
    push_cast
    have : (k : ℝ) + 1 + 2 = k + 3 := by ring
    rw [this]
    calc (k + 3) * ‖iter T x₀ (k + 1 + 1) - iter T x₀ (k + 1)‖
        ≤ 2 * ‖x₀ - p‖ / (k + 2) + (k + 2) * ‖iter T x₀ (k + 1) - iter T x₀ k‖ := h
      _ ≤ 2 * ‖x₀ - p‖ / (k + 2) + (2 * ‖iter T x₀ 1 - x₀‖ +
            2 * ‖x₀ - p‖ * ∑ j ∈ range k, 1 / ((j : ℝ) + 2)) := by linarith
      _ = _ := by ring

/-- The first step is at most half of `M`. -/
theorem first_step_le : 2 * ‖iter T x₀ 1 - x₀‖ ≤ 2 * ‖x₀ - p‖ := by
  have e : iter T x₀ 1 - x₀ = (1 / 2 : ℝ) • (T x₀ - x₀) := by
    rw [iter_succ]; simp only [iter, β]; norm_num; module
  rw [e, norm_smul, norm_sub_rev]
  have := anchor_le hT hp (x₀ := x₀) 0
  simp only [iter] at this
  rw [Real.norm_of_nonneg (by norm_num)]
  linarith

/-- **Rate of the Halpern iteration.**
`‖x_k - T x_k‖ ≤ 2 ‖x₀ - p‖ (2 + Σ_{j<k} 1/(j+2)) / (k + 2)`, which is `O(log k / k)`. -/
theorem residual_le (k : ℕ) :
    ‖iter T x₀ k - T (iter T x₀ k)‖ ≤
      2 * ‖x₀ - p‖ * (2 + ∑ j ∈ range k, 1 / ((j : ℝ) + 2)) / (k + 2) := by
  have hk : (0 : ℝ) < k + 2 := by positivity
  have e : iter T x₀ k - T (iter T x₀ k) =
      (iter T x₀ k - iter T x₀ (k + 1)) + β k • (x₀ - T (iter T x₀ k)) := by
    rw [iter_succ]; module
  have h1 := step_le hT hp (x₀ := x₀) k
  have h2 := first_step_le hT hp (x₀ := x₀)
  have h3 := anchor_le hT hp (x₀ := x₀) k
  rw [le_div_iff₀ hk, e]
  calc ‖(iter T x₀ k - iter T x₀ (k + 1)) + β k • (x₀ - T (iter T x₀ k))‖ * (k + 2)
      ≤ (‖iter T x₀ (k + 1) - iter T x₀ k‖ + β k * ‖x₀ - T (iter T x₀ k)‖) * (k + 2) := by
        gcongr
        refine (norm_add_le _ _).trans_eq ?_
        rw [norm_sub_rev, norm_smul, Real.norm_of_nonneg (β_pos k).le]
    _ = (k + 2) * ‖iter T x₀ (k + 1) - iter T x₀ k‖ + ‖x₀ - T (iter T x₀ k)‖ := by
        unfold β; field_simp
    _ ≤ _ := by nlinarith

/-- **Convergence of the residual.**  `‖x_k - T x_k‖ → 0`. -/
theorem tendsto_residual :
    Tendsto (fun k => ‖iter T x₀ k - T (iter T x₀ k)‖) atTop (𝓝 0) := by
  have hl := (Real.tendsto_pow_log_div_mul_add_atTop 1 2 1 one_ne_zero).comp
    tendsto_natCast_atTop_atTop
  have h0 := (Real.tendsto_pow_log_div_mul_add_atTop 1 2 0 one_ne_zero).comp
    tendsto_natCast_atTop_atTop
  have hsum := (h0.const_mul (6 * ‖x₀ - p‖)).add (hl.const_mul (2 * ‖x₀ - p‖))
  simp only [mul_zero, add_zero] at hsum
  refine squeeze_zero (fun k => norm_nonneg _) (fun k => ?_) hsum
  simp only [Function.comp, pow_zero, pow_one, one_mul]
  have hk : (0 : ℝ) < k + 2 := by positivity
  have hR := norm_nonneg (x₀ - p)
  calc ‖iter T x₀ k - T (iter T x₀ k)‖
      ≤ 2 * ‖x₀ - p‖ * (2 + ∑ j ∈ range k, 1 / ((j : ℝ) + 2)) / (k + 2) := residual_le hT hp k
    _ ≤ 2 * ‖x₀ - p‖ * (3 + Real.log k) / (k + 2) := by
        have := sum_le_log k
        refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) hk.le
        linarith
    _ = 6 * ‖x₀ - p‖ * (1 / (k + 2)) + 2 * ‖x₀ - p‖ * (Real.log k / (k + 2)) := by
        field_simp; ring

end Halpern
