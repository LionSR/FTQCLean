/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Interpolation across the layers of a circuit

Assign nonnegative weights to the terms in an orthogonal decomposition.
An exponential moment at each layer gives a linear inequality for the mean
number of excitations. A single opposite moment converts these inequalities
into a bound on the weight of the sectors with no last-layer excitation.
All sums here are finite. The proof does not divide by the probability of
an event unless that event has positive mass.
-/

namespace Reliability

open Finset Real

variable {X : Type*} [Fintype X]

/-- Jensen's inequality for an unnormalised finite exponential moment. -/
theorem log_moment {w g : X → ℝ} {M : ℝ} (hw : ∀ x, 0 ≤ w x)
    (hW : 0 < ∑ x, w x) (h : ∑ x, w x * exp (g x) ≤ M) :
    0 < M ∧ (∑ x, w x * g x) ≤ (∑ x, w x) * (log M - log (∑ x, w x)) := by
  let W := ∑ x, w x
  have hn : ∀ x ∈ univ, 0 ≤ w x / W := fun x _ ↦ div_nonneg (hw x) hW.le
  have hsum : ∑ x, w x / W = 1 := by rw [← sum_div, div_self hW.ne']
  have hj := convexOn_exp.map_sum_le (p := g) hn hsum (fun _ _ ↦ Set.mem_univ _)
  simp_rw [smul_eq_mul, div_mul_eq_mul_div, ← sum_div] at hj
  have he := (le_div_iff₀ hW).mp hj
  have he' := he.trans h
  have hM : 0 < M := lt_of_lt_of_le (mul_pos (exp_pos _) hW) he'
  have hl := log_le_log (mul_pos (exp_pos _) hW) he'
  rw [log_mul (exp_pos _).ne' hW.ne', log_exp] at hl
  exact ⟨hM, by rw [mul_comm]; exact (div_le_iff₀ hW).mp (le_sub_iff_add_le.mpr hl)⟩

/-- Dual coefficient for the jth local inequality, with index zero reserved for the input. -/
noncomputable def multiplier (a b : ℝ) : ℕ → ℝ
  | 0 => 0
  | j + 1 => (1 + b * multiplier a b j) / a

/-- Total cost of propagating the local inequalities across t layers. -/
noncomputable def cost (a b : ℝ) (t : ℕ) : ℝ :=
  ∑ j ∈ range t, multiplier a b (j + 1)

theorem multiplier_nonneg {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (j : ℕ) :
    0 ≤ multiplier a b j := by
  induction j with
  | zero => simp [multiplier]
  | succ j ih =>
    rw [multiplier]
    positivity

theorem cost_nonneg {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (t : ℕ) :
    0 ≤ cost a b t :=
  sum_nonneg fun j _ ↦ multiplier_nonneg ha hb (j + 1)

/-- The coefficient of each internal degree is one. The two boundary terms
are explicit. This identity allows real-valued degrees of either sign. -/
theorem telescope {a : ℝ} (ha : 0 < a) (b : ℝ) (m : ℕ → ℝ) (t : ℕ) :
    (∑ j ∈ range t, multiplier a b (j + 1) * (a * m j - b * m (j + 1))) =
      (∑ j ∈ range t, m j) - b * multiplier a b t * m t := by
  induction t with
  | zero => simp [multiplier]
  | succ t ih =>
    rw [sum_range_succ, ih, sum_range_succ, multiplier]
    field_simp
    ring

/-- A dual bound for varying layer means. The last mean is zero, as one
has already restricted to the terms with an unexcited terminal layer. -/
theorem sum_means_le {a b L : ℝ} {t : ℕ} {m : ℕ → ℝ}
    (ha : 0 < a) (hb : 0 ≤ b) (hlast : m t = 0)
    (h : ∀ j < t, a * m j - b * m (j + 1) ≤ L) :
    ∑ j ∈ range t, m j ≤ cost a b t * L := by
  have htel := telescope ha b m t
  rw [hlast, mul_zero, sub_zero] at htel
  rw [← htel, cost, sum_mul]
  exact sum_le_sum fun j hj ↦
    mul_le_mul_of_nonneg_left (h j (mem_range.mp hj)) (multiplier_nonneg ha hb (j + 1))

/-- The extra exponent in a small-set estimate for a t-layer suffix. -/
noncomputable def gain (a b Λ : ℝ) (t : ℕ) : ℝ :=
  1 / (2 * (1 + Λ * cost a b t))

theorem gain_pos {a b Λ : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hΛ : 0 ≤ Λ) (t : ℕ) :
    0 < gain a b Λ t := by
  have hc := cost_nonneg ha hb t
  unfold gain
  positivity

private theorem close_bound {W q r n c Λ : ℝ} (hW : 0 < W) (hq : 0 < q) (hr : 0 < r)
    (hc : 0 ≤ c) (hΛ : 0 ≤ Λ)
    (hneg : -Λ * n ≤ W * (log (q * √r) - log W))
    (hpos : n ≤ c * (W * (log q - log W))) :
    W ≤ q * r ^ (1 / (2 * (1 + Λ * c))) := by
  rw [Real.log_mul hq.ne' (sqrt_pos_of_pos hr).ne', log_sqrt hr.le] at hneg
  have hl : (log W - log q) * (2 * (1 + Λ * c)) ≤ log r := by
    apply le_of_mul_le_mul_left _ hW
    linarith [mul_le_mul_of_nonneg_left hpos hΛ]
  rw [rpow_def_of_pos hr, ← exp_log hq, ← exp_add, ← exp_log hW, exp_le_exp]
  rw [← sub_le_iff_le_add', mul_one_div, le_div_iff₀ (by positivity)]
  exact hl

/-- Layer-by-layer interpolation. The coefficient weight w has already been
restricted to sectors with no last-layer excitation. There may be no such
weight at all. The case t = 0 is included. -/
theorem interpolate {a b Λ q r : ℝ} {w : X → ℝ} {n : ℕ → X → ℝ} {t : ℕ}
    (ha : 0 < a) (hb : 0 ≤ b) (hΛ : 0 ≤ Λ) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (hw : ∀ x, 0 ≤ w x) (hlast : ∀ x, w x * n t x = 0)
    (hstep : ∀ j < t, ∑ x, w x * exp (a * n j x - b * n (j + 1) x) ≤ q)
    (hneg : ∑ x, w x * exp (-Λ * ∑ j ∈ range t, n j x) ≤ q * √r) :
    ∑ x, w x ≤ q * r ^ gain a b Λ t := by
  rcases le_or_gt (∑ x, w x) 0 with hz | hW
  · exact hz.trans (by positivity)
  have hn := log_moment hw hW hneg
  have hq' : 0 < q := pos_of_mul_pos_left hn.1 (sqrt_nonneg _)
  have hr' : 0 < r := sqrt_pos.mp (pos_of_mul_pos_right hn.1 hq)
  let m := fun j ↦ ∑ x, w x * n j x
  have hm : m t = 0 := sum_eq_zero fun x _ ↦ hlast x
  have hlin (j : ℕ) (hj : j < t) :
      a * m j - b * m (j + 1) ≤ (∑ x, w x) * (log q - log (∑ x, w x)) := by
    refine le_trans (le_of_eq ?_) (log_moment hw hW (hstep j hj)).2
    unfold m
    rw [mul_sum, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun x _ ↦ ?_
    ring
  refine close_bound hW hq' hr' (cost_nonneg ha hb t) hΛ ?_ (sum_means_le ha hb hm hlin)
  refine le_trans (le_of_eq ?_) hn.2
  unfold m
  rw [sum_comm, mul_sum]
  exact sum_congr rfl fun x _ ↦ by rw [← mul_sum, mul_left_comm]

/-- An elementary exponential upper bound for the reciprocal gain.
This form avoids any asymptotic notation and needs no lower bound on b/a. -/
theorem cost_bound {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (t : ℕ) :
    cost a b t + multiplier a b (t + 1) ≤ (2 + 2 * b / a) ^ t / a := by
  induction t with
  | zero => simp [cost, multiplier]
  | succ t ih =>
    have hstep : cost a b (t + 1) = cost a b t + multiplier a b (t + 1) := by
      rw [cost, cost, sum_range_succ]
    have hn := cost_nonneg ha hb t
    have hm := multiplier_nonneg ha hb (t + 1)
    have hbase : 1 ≤ (2 + 2 * b / a) ^ t := one_le_pow₀ (by
      linarith [div_nonneg (mul_nonneg (show (0 : ℝ) ≤ 2 by norm_num) hb) ha.le])
    have hrec : multiplier a b (t + 2) = (1 + b * multiplier a b (t + 1)) / a :=
      multiplier.eq_2 ..
    rw [hstep, hrec, pow_succ]
    have hmul := mul_le_mul_of_nonneg_left
      ((le_add_of_nonneg_left hn).trans ih) (div_nonneg hb ha.le)
    have hbase' := div_le_div_of_nonneg_right hbase ha.le
    have hextra := mul_nonneg (div_nonneg hb ha.le) (hm.trans ((le_add_of_nonneg_left hn).trans ih))
    simp only [div_eq_mul_inv] at ih hmul hbase' hextra ⊢
    linarith

end Reliability
