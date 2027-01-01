/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Binary.Tricolor.Entropy

/-!
# The square-root improvement in the binary third layer

An explicit binomial bound without asymptotics or Stirling
constants. At `3j ≤ r`, the last term of the binary ball is at
most `exp(r H(1/3))/√(r+1)`. The preceding terms together cost
at most one more copy. We prove the exact factorial recurrence
at multiples of three and then increase the ambient dimension.
-/

open Real Finset

namespace F2.Tricolor

private theorem recurrence (m : ℕ) :
    (3 * m + 3).choose (m + 1) * ((2 * m + 2) * (2 * m + 1)) =
      (3 * m).choose m * (3 * (3 * m + 1) * (3 * m + 2)) := by
  have h₁ := Nat.choose_mul_succ_eq (3 * m) m
  have h₂ := Nat.choose_mul_succ_eq (3 * m + 1) m
  have h₃ := Nat.add_one_mul_choose_eq (3 * m + 2) m
  rw [show 3 * m + 1 - m = 2 * m + 1 by omega] at h₁
  rw [show 3 * m + 1 + 1 - m = 2 * m + 2 by omega] at h₂
  have h : (3 * m + 3).choose (m + 1) = 3 * (3 * m + 2).choose m := by
    apply Nat.eq_of_mul_eq_mul_right (show 0 < m + 1 by omega)
    rw [← h₃]
    ring
  rw [h, ← mul_assoc, mul_assoc 3, ← h₂]
  calc
    _ = 3 * (3 * m + 2) * ((3 * m + 1).choose m * (2 * m + 1)) := by ring
    _ = _ := by rw [← h₁]; ring

private theorem advance {x y a b r s : ℝ} (ha : 0 < a) (h : y * a = x * b)
    (hstep : (s + 1) * b ^ 2 ≤ (r + 1) * exp ((s - r) * rate) ^ 2 * a ^ 2)
    (hx : (r + 1) * x ^ 2 ≤ exp (r * rate) ^ 2) :
    (s + 1) * y ^ 2 ≤ exp (s * rate) ^ 2 := by
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos ha)
  calc
    _ = (s + 1) * b ^ 2 * x ^ 2 := by rw [mul_assoc, ← mul_pow, h]; ring
    _ ≤ (r + 1) * exp ((s - r) * rate) ^ 2 * a ^ 2 * x ^ 2 :=
      mul_le_mul_of_nonneg_right hstep (sq_nonneg _)
    _ = (r + 1) * x ^ 2 * (exp ((s - r) * rate) ^ 2 * a ^ 2) := by ring
    _ ≤ exp (r * rate) ^ 2 * (exp ((s - r) * rate) ^ 2 * a ^ 2) :=
      mul_le_mul_of_nonneg_right hx (by positivity)
    _ = _ := by
      rw [← mul_assoc, ← mul_pow, ← exp_add, show r * rate + (s - r) * rate = s * rate by ring]

theorem third_exact (m : ℕ) :
    ((3 * m : ℕ) + 1 : ℝ) * ((3 * m).choose m : ℝ) ^ 2 ≤
      exp ((3 * m : ℕ) * rate) ^ 2 := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [Nat.mul_succ]
    have h : (((3 * m + 3).choose (m + 1) : ℕ) : ℝ) *
        ((2 * (m : ℝ) + 2) * (2 * m + 1)) =
        ((3 * m).choose m : ℝ) * (3 * (3 * m + 1) * (3 * m + 2)) := by
      exact_mod_cast recurrence m
    refine advance (by positivity) h ?_ ih
    push_cast
    rw [add_sub_cancel_left, show exp (3 * rate) = 27 / 4 by linarith [exp_three_rate]]
    have hp : 0 ≤ (9 / 4 : ℝ) * (3 * m + 1) * (45 * (m : ℝ) ^ 2 + 54 * m + 17) :=
      by positivity
    linarith only [hp]

/-- A matching lower bound within a constant factor. -/
theorem third_lower (m : ℕ) :
    exp ((3 * m : ℕ) * rate) ^ 2 ≤ (6 * (m : ℝ) + 1) * ((3 * m).choose m : ℝ) ^ 2 := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [Nat.mul_succ, Nat.cast_add, add_mul, exp_add, mul_pow, Nat.cast_ofNat,
      show exp (3 * rate) = 27 / 4 by linarith [exp_three_rate], Nat.cast_succ]
    let a : ℝ := (2 * (m : ℝ) + 2) * (2 * m + 1)
    let b : ℝ := 3 * (3 * (m : ℝ) + 1) * (3 * m + 2)
    have he : (((3 * m + 3).choose (m + 1) : ℕ) : ℝ) * a = ((3 * m).choose m : ℝ) * b := by
      unfold a b
      exact_mod_cast recurrence m
    have ht : (6 * (m : ℝ) + 1) * (27 / 4) ^ 2 * a ^ 2 ≤ (6 * (m + 1) + 1) * b ^ 2 := by
      have hp : (0 : ℝ) ≤ 9 / 4 *
          (54 * (m : ℝ) ^ 3 + 171 * (m : ℝ) ^ 2 + 132 * m + 31) := by positivity
      unfold a b
      linarith only [hp]
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos (by unfold a; positivity : 0 < a))
    refine (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ih (sq_nonneg _)) (sq_nonneg _)).trans ?_
    rw [mul_assoc (6 * ((m : ℝ) + 1) + 1), ← mul_pow, he]
    convert mul_le_mul_of_nonneg_right ht (sq_nonneg ((3 * m).choose m : ℝ)) using 1 <;> ring

theorem exp_rate_sq : 3 ≤ exp rate ^ 2 := by
  have hh := exp_three_rate
  rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, exp_natCast_mul] at hh
  have hl : (7 / 4 : ℝ) ≤ exp rate :=
    le_of_not_gt fun hn => by
      have ht := pow_lt_pow_left₀ hn (exp_pos _).le (by decide : 3 ≠ 0)
      linarith
  nlinarith

theorem third_term {r j : ℕ} (hj : 3 * j ≤ r) :
    ((r : ℝ) + 1) * (r.choose j : ℝ) ^ 2 ≤ exp (r * rate) ^ 2 := by
  induction r, hj using Nat.le_induction with
  | base => exact third_exact _
  | succ r hj ih =>
    have he : (((r + 1).choose j : ℕ) : ℝ) * ((r : ℝ) + 1 - j) =
        (r.choose j : ℝ) * (r + 1) := by
      rw [← Nat.cast_add_one, ← Nat.cast_sub (by omega : j ≤ r + 1)]
      exact_mod_cast (Nat.choose_mul_succ_eq r j).symm
    have hj' : 3 * (j : ℝ) ≤ r := by exact_mod_cast hj
    refine advance (by linarith) he ?_ ih
    rw [Nat.cast_succ, add_sub_cancel_left, one_mul]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      exp_rate_sq (by positivity)) (sq_nonneg _))
    have ht : (2 / 3 : ℝ) * r + 1 ≤ (r : ℝ) + 1 - j := by linarith
    apply le_trans _ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ht 2)
      (by positivity : 0 ≤ ((r : ℝ) + 1) * 3))
    have hp : 0 ≤ ((r : ℝ) + 1) * ((r : ℝ) ^ 2 / 3 + r + 1) := by positivity
    linarith only [hp]

theorem third_prefix {r j : ℕ} (hj : 3 * j ≤ r) :
    ∑ d ∈ range j, r.choose d ≤ r.choose j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [sum_range_succ]
    refine le_trans (Nat.add_le_add_right (ih (by omega)) _) ?_
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < j + 1)
    rw [Nat.choose_succ_right_eq]
    calc
      _ = r.choose j * (2 * (j + 1)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)

end F2.Tricolor
