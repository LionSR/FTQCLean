/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.Spatial.Radial

/-!
# A dual price for the third moment of length

Above a dense square, the price per site grows as the inverse
three-halves power of the side. Its integral in two dimensions is
finite at small scales. The increments telescope, so the uniform
base price need only be paid once per occupied endpoint.
-/

open Finset Real

namespace AtomArray.Transport.Cubic

/-- Square root of the side of a dyadic tile. -/
noncomputable def scale (j : ℕ) : ℝ := (√2) ^ j

theorem scale_pos (j : ℕ) : 0 < scale j := by unfold scale; positivity

theorem scale_sq (j : ℕ) : scale j ^ 2 = (2 : ℝ) ^ j := by
  rw [scale, ← pow_mul, mul_comm, pow_mul, sq_sqrt (by norm_num)]

private theorem step (j : ℕ) : scale (j + 1) = scale j * √2 := pow_succ _ _

private theorem slope : 41 ≤ 29 * √2 := by
  nlinarith [sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), sqrt_nonneg (2 : ℝ)]

private noncomputable def increment (j : ℕ) : ℝ := (1 - √2 / 4) / scale j ^ 3

private theorem inc_nonneg (j : ℕ) : 0 ≤ increment j := by
  have h := scale_pos j
  exact div_nonneg (by nlinarith [sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]) (by positivity)

private theorem inc_step (j : ℕ) :
    1 / scale (j + 1) ^ 3 + increment j = 1 / scale j ^ 3 := by
  have h := scale_pos j
  have h₂ : (√2 : ℝ) ^ 2 = 2 := sq_sqrt (by norm_num)
  rw [step, mul_pow, show (√2 : ℝ) ^ 3 = 2 * √2 by rw [pow_succ, h₂], increment]
  field_simp
  nlinarith [h₂]

/-- Incremental price inside the dyadic neighborhoods of an output. -/
noncomputable def kernel : ℕ → Point → Point → ℝ
  | 0, _, _ => 0
  | j + 1, x, p => kernel j x p +
      if span (x, p) < 2 ^ (j + 1) then increment j else 0

theorem kernel_nonneg (t : ℕ) (x p : Point) : 0 ≤ kernel t x p := by
  induction t with
  | zero => exact le_rfl
  | succ t ih =>
    rw [kernel]
    exact add_nonneg ih (by split <;> first | exact inc_nonneg _ | exact le_rfl)

theorem kernel_near {t j : ℕ} (hj : j < t) {x p : Point}
    (hx : span (x, p) < 2 ^ (j + 1)) :
    1 / scale j ^ 3 ≤ 1 / scale t ^ 3 + kernel t x p := by
  induction t with
  | zero => omega
  | succ t ih =>
    have ht := hx.trans_le (Nat.pow_le_pow_right (by decide) hj)
    rw [kernel, ite_eq_left ht, add_comm (kernel ..), ← add_assoc, inc_step]
    rcases Nat.lt_succ_iff.mp hj |>.eq_or_lt with rfl | h
    · exact le_add_of_nonneg_right (kernel_nonneg ..)
    exact ih h

/-- The coefficient follows from summing successive price increments
on at most sixteen times the squared side in occupied sites. -/
theorem sum_kernel (U : Finset Point) (x : Point) (t : ℕ) :
    ∑ p ∈ U, kernel t x p ≤ 25 * (scale t - 1) := by
  induction t with
  | zero => simp [kernel, scale]
  | succ t ih =>
    simp only [kernel, sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul]
    have h : ((U.filter fun p => span (x, p) < 2 ^ (t + 1)).card : ℝ) ≤
        (2 * (2 : ℝ) ^ (t + 1)) ^ 2 := by exact_mod_cast radial_volume U x _
    refine (add_le_add ih (mul_le_mul_of_nonneg_right h (inc_nonneg t))).trans ?_
    have ht := scale_pos t
    have he : (2 * (2 : ℝ) ^ (t + 1)) ^ 2 * increment t =
        (16 - 4 * √2) * scale t := by
      rw [pow_succ (2 : ℝ), ← scale_sq t, increment]
      field_simp
      ring
    rw [he, step]
    linarith only [mul_le_mul_of_nonneg_right slope ht.le]

end AtomArray.Transport.Cubic
