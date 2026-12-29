/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Comparing the two parts of a renewal cycle

Weight each composition into positive parts at most w by t to the
number of parts. For a cycle of length r the first run has length h
at least w with weight equal to the composition count for h−w. The
remaining positive gap has length r−h. We prove stochastic domination
of the gap by the run when wt is just below one and r is not too large.
The scale of the cutoff is w divided by the square root of 1−wt.
-/

open Finset

namespace Renewal

variable {w n m : ℕ} {t : ℝ}

/-- Weighted compositions into positive steps of size at most w. -/
noncomputable def count (w : ℕ) (t : ℝ) : ℕ → ℝ
  | 0 => 1
  | j + 1 => t * ∑ i ∈ range (min w (j + 1)), count w t (j - i)
termination_by j => j
decreasing_by omega

/-- Cumulative mass, with the endpoint excluded. -/
noncomputable def mass (w : ℕ) (t : ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ range n, count w t i

@[simp] theorem count_zero (w : ℕ) (t : ℝ) : count w t 0 = 1 := by rw [count]

@[simp] theorem mass_zero (w : ℕ) (t : ℝ) : mass w t 0 = 0 := by simp [mass]

theorem mass_succ (w : ℕ) (t : ℝ) (n : ℕ) :
    mass w t (n + 1) = mass w t n + count w t n := sum_range_succ _ _

theorem count_nonneg (ht : 0 ≤ t) (w n : ℕ) : 0 ≤ count w t n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp
    | succ n =>
      rw [count]
      exact mul_nonneg ht (sum_nonneg fun i _ => ih _ (by omega))

theorem mass_nonneg (ht : 0 ≤ t) (w n : ℕ) : 0 ≤ mass w t n :=
  sum_nonneg fun _ _ => count_nonneg ht _ _

theorem mass_mono (ht : 0 ≤ t) (w : ℕ) : Monotone (mass w t) :=
  fun _ _ h => sum_le_sum_of_subset_of_nonneg (range_mono h) fun _ _ _ => count_nonneg ht _ _

theorem recurrence (w : ℕ) (t : ℝ) (n : ℕ) :
    mass w t (n + 1) = 1 + t * ∑ i ∈ range w, mass w t (n - i) := by
  induction n with
  | zero => simp [mass_succ]
  | succ n ih =>
    have hs (i : ℕ) : mass w t (n + 1 - i) =
        mass w t (n - i) + if i < n + 1 then count w t (n - i) else 0 := by
      split_ifs with hi
      · rw [show n + 1 - i = n - i + 1 by omega, mass_succ]
      rw [show n + 1 - i = 0 by omega, show n - i = 0 by omega, add_zero]
    have hr : (range w).filter (fun i => i < n + 1) = range (min w (n + 1)) := by
      ext i
      simp
    simp_rw [hs, sum_add_distrib, ← sum_filter, hr]
    rw [mass_succ, ih, count]
    ring

private theorem truncate (w : ℕ) (t : ℝ) (n : ℕ) :
    ∑ i ∈ range w, mass w t (n - i) = ∑ i ∈ range (min w n), mass w t (n - i) := by
  refine (sum_subset (range_mono (min_le_left w n)) ?_).symm
  intro i hi hi'
  simp only [mem_range] at hi hi'
  rw [show n - i = 0 by omega, mass_zero]

private theorem affine_sum (h : m ≤ n) (a : ℝ) :
    ∑ i ∈ range m, (2 * ((n - i : ℕ) : ℝ) + a) = m * (2 * n + a + 1 - m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih (by omega), Nat.cast_sub (by omega : m ≤ n)]
    push_cast
    ring

/-- Upper estimate from the affine solution of the full recurrence. -/
theorem mass_upper (hw : 0 < w) (ht : 0 ≤ t) (h : w * t ≤ 1) (n : ℕ) :
    (w + 1 : ℝ) * mass w t n ≤ 2 * n + (w - 1 : ℝ) := by
  have hw' : (1 : ℝ) ≤ w := by exact_mod_cast hw
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simpa only [mass_zero, Nat.cast_zero, mul_zero, zero_add] using sub_nonneg.2 hw'
    | succ n =>
      let m := min w n
      have hs := sum_le_sum (s := range m) fun i _ => ih (n - i) (by omega)
      rw [← mul_sum, affine_sum (min_le_right w n)] at hs
      have hh : (m : ℝ) * (2 * n + (w - 1 : ℝ) + 1 - m) ≤ 2 * w * n := by
        unfold m
        rcases le_total w n with hl | hl
        · rw [min_eq_left hl]
          exact le_of_eq (by ring)
        rw [min_eq_right hl]
        have : (n : ℝ) ≤ w := by exact_mod_cast hl
        nlinarith only [this, Nat.cast_nonneg (α := ℝ) n]
      rw [recurrence, truncate, Nat.cast_add, Nat.cast_one]
      apply le_of_mul_le_mul_left _ (show 0 < (w : ℝ) by positivity)
      have hn : 0 ≤ (w + 1 : ℝ) * ∑ i ∈ range m, mass w t (n - i) :=
        mul_nonneg (by positivity) (sum_nonneg fun i _ => mass_nonneg ht _ _)
      linarith only [mul_le_mul_of_nonneg_right h hn, hs.trans hh]

private theorem quadratic_nonneg (n : ℕ) : 0 ≤ (n : ℝ) * (n - 1 : ℝ) := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  exact mul_nonneg (Nat.cast_nonneg n) (sub_nonneg.2 (by exact_mod_cast hn))

private theorem initial (hw : 0 < w) (hn : n ≤ w) :
    2 * (w : ℝ) ^ 2 + 2 * n * w + n * (n - 1 : ℝ) ≤
      2 * w ^ 2 * mass w (1 / w) (n + 1) := by
  have hw' : 0 < (w : ℝ) := by positivity
  induction n with
  | zero => simp [mass_succ]
  | succ n ih =>
    have he : mass w (1 / w) (n + 1 + 1) =
        (1 + 1 / w : ℝ) * mass w (1 / w) (n + 1) := by
      conv_lhs =>
        rw [recurrence, truncate, min_eq_right hn, sum_range_succ']
      simp only [Nat.sub_zero, Nat.succ_sub_succ_eq_sub]
      have h := recurrence w (1 / w) n
      rw [truncate, min_eq_right (by omega : n ≤ w)] at h
      linarith only [h]
    rw [he]
    push_cast
    apply le_of_mul_le_mul_left _ hw'
    have h : (w : ℝ) * (1 + 1 / w) = w + 1 := by field_simp
    linarith only [mul_le_mul_of_nonneg_left (ih (by omega))
      (show 0 ≤ (w : ℝ) + 1 by positivity), quadratic_nonneg n,
      congrArg (fun x => 2 * (w : ℝ) ^ 2 * x * mass w (1 / w) (n + 1)) h]

private theorem lower_initial (hw : 2 ≤ w) (hn : n + 1 ≤ w) :
    2 * ((n : ℝ) + 1) + ((w : ℝ) - 1) / 2 ≤ (w + 1 : ℝ) * mass w (1 / w) (n + 1) := by
  have hw' : (2 : ℝ) ≤ w := by exact_mod_cast hw
  have hd : (n : ℝ) + 1 ≤ w := by exact_mod_cast hn
  have h := quadratic_nonneg (w - (n + 1))
  rw [Nat.cast_sub hn] at h
  push_cast at h
  apply le_of_mul_le_mul_left _ (show 0 < 2 * (w : ℝ) ^ 2 by positivity)
  linarith only [mul_le_mul_of_nonneg_left (initial (by omega : 0 < w) (by omega : n ≤ w))
    (show 0 ≤ (w : ℝ) + 1 by positivity), mul_nonneg (by positivity : 0 ≤ (w : ℝ) + 1) h,
    mul_nonneg (sub_nonneg.2 hw') (show 0 ≤ (w : ℝ) - 1 by linarith), hd]

theorem mass_lower (hw : 2 ≤ w) (hn : 0 < n) :
    2 * (n : ℝ) + ((w : ℝ) - 1) / 2 ≤ (w + 1 : ℝ) * mass w (1 / w) n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    obtain _ | n := n
    · omega
    push_cast
    by_cases hn' : n + 1 ≤ w
    · exact lower_initial hw hn'
    have hh : w ≤ n := by omega
    have hs := sum_le_sum (s := range w) fun i hi => ih (n - i) (by omega)
      (by have := mem_range.1 hi; omega)
    rw [affine_sum hh, ← mul_sum] at hs
    rw [recurrence]
    have hp : 0 < (w : ℝ) := by exact_mod_cast (show 0 < w by omega)
    apply le_of_mul_le_mul_left _ hp
    have he : (w : ℝ) * (1 / w) = 1 := by field_simp
    linarith only [hs, congrArg (fun x => ((w : ℝ) + 1) * x *
      ∑ i ∈ range w, mass w (1 / w) (n - i)) he]

private theorem perturb (hw : 0 < w) (ht : 0 ≤ t) (h : w * t ≤ 1) (n : ℕ) :
    mass w (1 / w) n - mass w t n ≤ (1 - w * t) * mass w (1 / w) n ^ 2 := by
  let C := mass w (1 / w)
  let δ := 1 - w * t
  have hδ : 0 ≤ δ := sub_nonneg.2 h
  have hw' : 0 < (w : ℝ) := by positivity
  have h₀ (n) : 0 ≤ C n := mass_nonneg (by positivity) _ _
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    obtain _ | n := n
    · simp
    have he : ∑ i ∈ range w, C (n - i) = w * (C (n + 1) - 1) := by
      conv_rhs =>
        unfold C
        rw [recurrence]
      unfold C
      field_simp
      ring
    have hs : ∑ i ∈ range w, (C (n - i) - mass w t (n - i)) ≤
        ∑ i ∈ range w, δ * C (n + 1) * C (n - i) := by
      refine sum_le_sum fun i _ => (ih _ (by omega)).trans ?_
      rw [sq, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (mass_mono (by positivity) w (by omega)) hδ) (h₀ _)
    rw [sum_sub_distrib, he, ← mul_sum, he] at hs
    have hC : 0 ≤ (w : ℝ) * (C (n + 1) - 1) :=
      he ▸ sum_nonneg fun i _ => h₀ _
    have hh := (mul_le_mul_of_nonneg_left hs
      (mul_nonneg (Nat.cast_nonneg (α := ℝ) w) ht)).trans
      (mul_le_of_le_one_left (mul_nonneg (mul_nonneg hδ (h₀ _)) hC) h)
    rw [recurrence w t]
    change C (n + 1) - _ ≤ δ * C (n + 1) ^ 2
    apply le_of_mul_le_mul_left _ hw'
    unfold δ at hh hδ ⊢
    linarith only [hh, mul_nonneg hw'.le hδ]

/-- Conditional on total length r, the run stochastically dominates
the gap. Here δ = 1 − wt and the hypothesis is 24δ(r/w)² ≤ 1. -/
theorem order (hw : 2 ≤ w) (ht : 0 ≤ t) (h : w * t ≤ 1) {r : ℕ}
    (hsmall : 24 * (1 - w * t) * (r : ℝ) ^ 2 ≤ (w : ℝ) ^ 2)
    (j : ℕ) (hj : j < r) :
    mass w t (j + 1 - w) + mass w t (r - j - w) ≤ mass w t (r - w) := by
  have hw₀ : 0 < w := by omega
  have hw' : (2 : ℝ) ≤ w := by exact_mod_cast hw
  by_cases ha : j + 1 ≤ w
  · rw [Nat.sub_eq_zero_of_le ha, mass_zero, zero_add]
    exact mass_mono ht w (by omega)
  by_cases hb : r - j ≤ w
  · rw [Nat.sub_eq_zero_of_le hb, mass_zero, add_zero]
    exact mass_mono ht w (by omega)
  have hc : 0 < r - w := by omega
  have he : (w : ℝ) * (1 / w) = 1 := by field_simp
  have hu := mass_upper hw₀ (by positivity) he.le (r - w)
  rw [Nat.cast_sub (by omega : w ≤ r)] at hu
  have hn : 0 ≤ mass w (1 / w) (r - w) := mass_nonneg (by positivity) _ _
  have hm : (w : ℝ) * mass w (1 / w) (r - w) ≤ 2 * r := by linarith only [hw', hu, hn]
  have hd : (1 - w * t) * mass w (1 / w) (r - w) ^ 2 ≤ 1 / 6 := by
    apply le_of_mul_le_mul_left _ (show 0 < 6 * (w : ℝ) ^ 2 by positivity)
    linarith only [hsmall, mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg w) hn) hm 2) (sub_nonneg.2 h)]
  have hd' := (perturb hw₀ ht h (r - w)).trans hd
  have hl := mass_lower hw hc
  have hl' := mass_upper hw₀ ht h (j + 1 - w)
  have hr' := mass_upper hw₀ ht h (r - j - w)
  rw [Nat.cast_sub (by omega : w ≤ r)] at hl
  rw [Nat.cast_sub (by omega : w ≤ j + 1), Nat.cast_add, Nat.cast_one] at hl'
  rw [Nat.cast_sub (by omega : w ≤ r - j), Nat.cast_sub hj.le] at hr'
  apply le_of_mul_le_mul_left _ (show 0 < (w : ℝ) + 1 by positivity)
  linarith only [hw', hl, hl', hr', mul_le_mul_of_nonneg_left hd'
    (show 0 ≤ (w : ℝ) + 1 by positivity)]

end Renewal
