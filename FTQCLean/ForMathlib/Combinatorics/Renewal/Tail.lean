/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Combinatorics.Renewal.Clusters
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Long cycles in a finite renewal word

A cycle of length r receives weight t times the cumulative renewal mass
through r-w-1. Multiplying all weights by the corresponding power of
1-p leaves a constant normalization on nonempty valid words. This
allows a uniform tail estimate, including the exceptional last cycle
with empty suffix.
-/

open Finset Real

namespace Renewal

variable {w n : ℕ} {p t D : ℝ}

/-- Charge the full length of each cycle longer than D widths. -/
noncomputable def charge (w : ℕ) (D : ℝ) (r : ℕ) : ℝ :=
  if D * w < r then (r : ℝ) else 0

/-- Uniform bound on the average fraction charged. -/
noncomputable def tail (D : ℝ) : ℝ := 1008 * exp (-D / 4)

theorem tail_pos (D : ℝ) : 0 < tail D := by unfold tail; positivity

private theorem normal (h : (1 - p) * (1 + t) = 1) (hn : w < n) :
    (1 - p) ^ n * total w t n = p * (1 - p) ^ w := by
  have hp : (1 - p) * t = p := by linarith
  rw [total, ite_eq_right (show n ≠ 0 by omega), ite_eq_left hn]
  conv_lhs =>
    lhs
    rw [show n = w + 1 + (n - w - 1) by omega, pow_add, pow_succ]
  calc
    _ = ((1 - p) * t) * (1 - p) ^ w * ((1 - p) * (1 + t)) ^ (n - w - 1) := by
      rw [mul_pow]
      ring
    _ = _ := by rw [hp, h, one_pow, mul_one]

private theorem normal_lower (_hp : 0 ≤ p) (hq : p < 1)
    (h : (1 - p) * (1 + t) = 1) (ht : 0 ≤ t) (hu : w * t ≤ 1)
    (hl : 1 ≤ 2 * w * p) : 1 ≤ 6 * w * (p * (1 - p) ^ w) := by
  have h₁ : (1 + t) ^ w ≤ 3 := by
    refine le_trans (b := exp t ^ w) (pow_le_pow_left₀ (by positivity) ?_ w) ?_
    · simpa only [add_comm] using add_one_le_exp t
    rw [← exp_natCast_mul]
    exact (exp_le_exp.2 hu).trans exp_one_lt_three.le
  have h₂ : 1 ≤ (1 - p) ^ w * 3 := by
    refine le_trans (b := (1 - p) ^ w * (1 + t) ^ w) ?_
      (mul_le_mul_of_nonneg_left h₁ (pow_nonneg (sub_nonneg.2 hq.le) _))
    rw [← mul_pow, h, one_pow]
  have h₃ := mul_le_mul hl h₂ zero_le_one (by positivity)
  linarith

private theorem peel (x D : ℝ) (hx : 0 ≤ x) (hd : D ≤ x) :
    2 * x ^ 2 * exp (-x / 2) ≤ 72 * exp (-D / 4) * exp (-x / 8) := by
  have h₁ : x ≤ 6 * exp (x / 16) := by
    have he : (8 : ℝ) / 3 ≤ exp 1 := by linarith [exp_one_gt_d9]
    have h₂ : x / 16 ≤ exp (x / 16 - 1) := by
      linarith [add_one_le_exp (x / 16 - 1)]
    have h₃ := mul_le_mul h₂ he (by norm_num) (exp_pos _).le
    rw [← exp_add, sub_add_cancel] at h₃
    linarith
  calc
    _ ≤ 2 * (6 * exp (x / 16)) ^ 2 * exp (-x / 2) := by gcongr
    _ = 72 * exp (-x / 4) * exp (-x / 8) := by
      rw [mul_pow, sq (exp _), mul_assoc, mul_assoc, ← exp_add, ← exp_add,
        mul_assoc, ← exp_add]
      ring_nf
    _ ≤ _ := by gcongr

private theorem geometric {v : ℝ} (hv : 0 < v) (n : ℕ) :
    ∑ i ∈ range n, exp (-(↑(i + 1) : ℝ) / v) ≤ v := by
  let a (i : ℕ) := exp (-(i : ℝ) / v)
  have hs (i : ℕ) : a (i + 1) ≤ v * (a i - a (i + 1)) := by
    have he : a i = exp (1 / v) * a (i + 1) := by
      unfold a
      rw [← exp_add, Nat.cast_add, Nat.cast_one]
      ring_nf
    have hl : 1 ≤ v * (exp (1 / v) - 1) := by
      rw [mul_comm, ← div_le_iff₀ hv, le_sub_iff_add_le]
      exact add_one_le_exp _
    rw [he, ← sub_one_mul, ← mul_assoc]
    exact le_mul_of_one_le_left (exp_pos _).le hl
  refine le_trans (sum_le_sum fun i _ => hs i) ?_
  rw [← mul_sum, sum_range_sub', show a 0 = 1 by simp [a]]
  exact mul_le_of_le_one_right hv.le (sub_le_self _ (exp_pos _).le)

private theorem ratio (hq : p < 1) (ht : 0 ≤ t) (h : (1 - p) * (1 + t) = 1)
    (hn : w < n) {r : ℕ} (hr : r < n) :
    total w t (n - r) ≤ total w t n * (1 - p) ^ r := by
  rcases le_or_gt (n - r) w with he | he
  · have hh : total w t (n - r) = 0 := by
      simp only [total, ite_eq_right (by omega : n - r ≠ 0), ite_eq_right (not_lt.2 he)]
    rw [hh]
    exact mul_nonneg (total_nonneg t ht _ _) (pow_nonneg (sub_nonneg.2 hq.le) _)
  apply le_of_mul_le_mul_left _ (pow_pos (sub_pos.2 hq) (n - r))
  rw [normal h he, mul_left_comm, ← pow_add, Nat.sub_add_cancel hr.le, mul_comm (total _ _ _),
    normal h hn]

private theorem weighted (hw : 0 < w) (hq : p < 1) (ht : 0 ≤ t)
    (hu : w * t ≤ 1) (hl : 1 ≤ 2 * w * p) (D : ℝ) (r : ℕ) :
    t * mass w t (r - w) * (1 - p) ^ r * charge w D r ≤
      72 * exp (-D / 4) * exp (-(r : ℝ) / (8 * w)) := by
  unfold charge
  split_ifs with he
  swap
  · rw [mul_zero]; positivity
  have hw' : 0 < (w : ℝ) := by positivity
  have hb : mass w t (r - w) ≤ 2 * r / (w : ℝ) := by
    rcases le_or_gt w r with h | h
    · have ha := mass_upper hw ht hu (r - w)
      rw [Nat.cast_sub h] at ha
      rw [le_div_iff₀ hw']
      linarith [mass_nonneg ht w (r - w)]
    rw [Nat.sub_eq_zero_of_le h.le, mass_zero]
    positivity
  have ht' : t ≤ 1 / (w : ℝ) := by rwa [le_div_iff₀ hw', mul_comm]
  have hd : D ≤ r / (w : ℝ) := (le_div_iff₀ hw').2 he.le
  have hq' : (1 - p) ^ r ≤ exp (-(r / (w : ℝ)) / 2) := by
    have h₁ : 1 - p ≤ exp (-1 / (2 * w)) := by
      have hp' : 1 / (2 * (w : ℝ)) ≤ p := by rwa [div_le_iff₀ (by positivity), mul_comm p]
      rw [neg_div]
      linarith [add_one_le_exp (-(1 / (2 * w)))]
    refine le_trans (pow_le_pow_left₀ (sub_nonneg.2 hq.le) h₁ r) ?_
    rw [← exp_natCast_mul]
    apply le_of_eq
    congr 1
    ring
  have h₀ := mass_nonneg ht w (r - w)
  have hq₀ := sub_nonneg.2 hq.le
  calc
    _ ≤ 1 / (w : ℝ) * (2 * r / w) * exp (-(r / (w : ℝ)) / 2) * r := by gcongr
    _ = 2 * (r / (w : ℝ)) ^ 2 * exp (-(r / (w : ℝ)) / 2) := by ring
    _ ≤ _ := by
      rw [show -(r : ℝ) / (8 * w) = -(r / (w : ℝ)) / 8 by ring]
      exact peel _ D (by positivity) hd

theorem charge_nonneg (w : ℕ) (D : ℝ) (r : ℕ) : 0 ≤ charge w D r := by
  unfold charge
  split <;> positivity

/-- A single random cycle costs at most w times the tail bound in
expectation, including the case when it is the whole word. -/
theorem charge_le (hw : 0 < w) (hp : 0 ≤ p) (hq : p < 1)
    (h : (1 - p) * (1 + t) = 1) (ht : 0 ≤ t) (hu : w * t ≤ 1)
    (hl : 1 ≤ 2 * w * p) (D : ℝ) (hn : w < n) :
    ∑ r ∈ range (n + 1), t * mass w t (r - w) * total w t (n - r) * charge w D r ≤
      total w t n * w * tail D := by
  let a (r : ℕ) := t * mass w t (r - w) * total w t (n - r) * charge w D r
  let b := 72 * exp (-D / 4) * total w t n
  have h₀ := total_nonneg t ht w n
  have hb : 0 ≤ b := by unfold b; positivity
  have hc (r : ℕ) (z : ℝ) (hz : 0 ≤ z)
      (hr : total w t (n - r) ≤ total w t n * (1 - p) ^ r * z) :
      a r ≤ b * exp (-(r : ℝ) / (8 * w)) * z := by
    have hm := mass_nonneg ht w (r - w)
    have hch := charge_nonneg w D r
    unfold a b
    calc
      _ ≤ t * mass w t (r - w) * (total w t n * (1 - p) ^ r * z) * charge w D r := by
        gcongr
      _ = t * mass w t (r - w) * (1 - p) ^ r * charge w D r * total w t n * z := by ring
      _ ≤ 72 * exp (-D / 4) * exp (-(r : ℝ) / (8 * w)) * total w t n * z := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (weighted hw hq ht hu hl D r) h₀) hz
      _ = _ := by ring
  have he : a n ≤ b * (6 * w) := by
    have h₁ := normal_lower hp hq h ht hu hl
    refine le_trans (hc n (6 * w) (by positivity) ?_) ?_
    · rw [Nat.sub_self, show total w t 0 = 1 by simp [total],
        mul_comm (total _ _ _), normal h hn, mul_comm]
      exact h₁
    have h₂ : exp (-(n : ℝ) / (8 * w)) ≤ 1 := exp_le_one_iff.2
      (div_nonpos_of_nonpos_of_nonneg (by simp) (by positivity))
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hb h₂) (by positivity)
  have hi : ∑ r ∈ range n, a r ≤ b * (8 * w) := by
    rw [show n = (n - 1) + 1 by omega, sum_range_succ',
      show a 0 = 0 by simp [a], add_zero]
    refine le_trans (b := ∑ i ∈ range (n - 1), b * exp (-(↑(i + 1) : ℝ) / (8 * w))) ?_ ?_
    · refine sum_le_sum fun i h' => ?_
      have hr : i + 1 < n := by have := mem_range.1 h'; omega
      simpa only [mul_one] using hc (i + 1) 1 zero_le_one
        (by rw [mul_one]; exact ratio hq ht h hn hr)
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (geometric (by positivity) _) hb
  rw [sum_range_succ]
  refine le_trans (add_le_add hi he) ?_
  unfold b tail
  exact le_of_eq (by ring)

/-- Amortize the first cycle against the reduction in length.
The offset L is arbitrary. With a cutoff of at least two widths the
first w sites can be removed from the length budget. -/
theorem budget (hw : 0 < w) (hp : 0 ≤ p) (hq : p < 1)
    (h : (1 - p) * (1 + t) = 1) (ht : 0 ≤ t) (hu : w * t ≤ 1)
    (hl : 1 ≤ 2 * w * p) (hD : 2 ≤ D) (L : ℝ) (hn : w < n) :
    ∑ r ∈ range (n + 1), t * mass w t (r - w) * total w t (n - r) *
      (L + 2 * charge w D r + 2 * tail D * (↑(n - r - w) : ℝ)) ≤
      total w t n * (L + 2 * tail D * (↑(n - w) : ℝ)) := by
  rcases le_or_gt n (2 * w) with hn' | hn'
  · conv_rhs => rw [total_recurrence w n t (by omega), sum_mul]
    refine sum_le_sum fun r hr => ?_
    have hr' : (r : ℝ) ≤ 2 * w := by
      exact_mod_cast (Nat.le_of_lt_succ (mem_range.1 hr)).trans hn'
    have he : charge w D r = 0 := ite_eq_right (not_lt.2
      (hr'.trans (mul_le_mul_of_nonneg_right hD (Nat.cast_nonneg w))))
    rw [he, mul_zero, add_zero]
    refine mul_le_mul_of_nonneg_left (add_le_add_right (mul_le_mul_of_nonneg_left
      (Nat.cast_le.2 (by omega)) (by have := tail_pos D; positivity)) _)
      (mul_nonneg (mul_nonneg ht (mass_nonneg ht w _)) (total_nonneg t ht _ _))
  let C := L + 2 * tail D * (↑(n - w) : ℝ) - 2 * tail D * w
  let a (r) := t * mass w t (r - w) * total w t (n - r)
  calc
    _ ≤ ∑ r ∈ range (n + 1), (a r * C + a r * charge w D r * 2) := by
      refine sum_le_sum fun r _ => ?_
      unfold a C
      rcases le_or_gt w r with he | he
      · have h₀ := mul_nonneg (mul_nonneg ht (mass_nonneg ht w (r - w)))
          (total_nonneg t ht w (n - r))
        rw [mul_assoc _ (charge _ _ _), ← mul_add]
        apply mul_le_mul_of_nonneg_left _ h₀
        have he' : (↑(n - r - w) : ℝ) + w ≤ ↑(n - w) := by
          exact_mod_cast (show n - r - w + w ≤ n - w by omega)
        linarith [mul_le_mul_of_nonneg_left he' (tail_pos D).le]
      simp [Nat.sub_eq_zero_of_le he.le]
    _ ≤ total w t n * C + total w t n * w * tail D * 2 := by
      rw [sum_add_distrib, ← sum_mul, ← sum_mul,
        show ∑ r ∈ range (n + 1), a r = total w t n from
          (total_recurrence w n t (by omega)).symm]
      exact add_le_add_right (mul_le_mul_of_nonneg_right
        (charge_le hw hp hq h ht hu hl D hn) (by norm_num)) _
    _ = _ := by unfold C; ring

end Renewal
