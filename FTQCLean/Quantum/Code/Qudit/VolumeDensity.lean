/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.Qudit.VolumeEstimate
import FTQCLean.ForMathlib.Combinatorics.PermCount
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Resolving sparse binary Pauli balls at finite length

A useful intermediate factorial bound is `t! ≤ (2t / 5) ^ t` for `t≥32`.
This improves the elementary packing estimate by almost 1.32 bits
per error. At a one-percent check budget, fitting a ball requires at
least thirteen checks per unit of radius once the radius is 32.
-/

open Real Finset

namespace QCode

variable {n t r a : ℕ}

private theorem power_step (ht : 32 ≤ t) : 5 * t ^ t ≤ 2 * (t + 1) ^ t := by
  have ht' : (32 : ℝ) ≤ t := by exact_mod_cast ht
  have ht₀ : (0 : ℝ) < t := by linarith
  have hl : log (5 / 2) ≤ 19 / 20 := by
    have h := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5 / 4)
    rw [show (5 : ℝ) / 2 = 2 * (5 / 4) by norm_num,
      log_mul (by norm_num) (by norm_num)]
    linarith [log_two_lt_d9]
  have hu : (19 : ℝ) / 20 ≤ (t : ℝ) * log (1 + 1 / (t : ℝ)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (le_log_one_add_of_nonneg (by positivity)) ht₀.le)
    field_simp
    linarith
  have h := hl.trans hu
  rw [← log_pow, log_le_log_iff (by norm_num) (by positivity),
    show 1 + 1 / (t : ℝ) = ((t : ℝ)+1) / t by field_simp,div_pow,
    div_le_div_iff₀ (by norm_num) (by positivity),mul_comm _ (2 : ℝ)] at h
  exact_mod_cast h

/-- Factorial upper estimate in natural number arithmetic. -/
theorem factorial_five (ht : 32 ≤ t) : 5 ^ t * t.factorial ≤ (2 * t) ^ t := by
  induction t,ht using Nat.le_induction with
  | base => decide +kernel
  | succ t ht ih =>
    rw [pow_succ 5,Nat.factorial_succ,pow_succ (2 * (t + 1))]
    calc
      _ = (5 ^ t * t.factorial) * (5 * (t + 1)) := by ring
      _ ≤ (2 * t) ^ t * (5 * (t + 1)) := Nat.mul_le_mul_right _ ih
      _ = (5 * t ^ t) * (2 ^ t * (t + 1)) := by rw [mul_pow]; ring
      _ ≤ 2 * (t + 1) ^ t * (2 ^ t * (t + 1)) := Nat.mul_le_mul_right _ (power_step ht)
      _ = _ := by rw [mul_pow]; ring

/-- The full final shell gives at least `a ^ t` words when
`a ≤ 15(n + 1 - t) / (2t)` and `t≥32`. -/
theorem power_le_shell (ht : 32 ≤ t) (ha : a * (2 * t) ≤ 15 * (n + 1 - t)) :
    a ^ t ≤ 3 ^ t * n.choose t := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (by positivity : 0 < 5 ^ t) (Nat.factorial_pos t))
  calc
    _ ≤ a ^ t * (2 * t) ^ t := Nat.mul_le_mul_left _ (factorial_five ht)
    _ ≤ (15 * (n + 1 - t)) ^ t := by rw [← mul_pow]; exact Nat.pow_le_pow_left ha t
    _ ≤ 15 ^ t * (t.factorial * n.choose t) := by
      rw [mul_pow,← Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.mul_le_mul_left _ (Nat.pow_sub_le_descFactorial n t)
    _ = _ := by rw [show 15 = 3 * 5 by rfl,mul_pow]; ring

/-- Bound the ball from its final shell. -/
theorem power_le_volume (ht : 32 ≤ t) (ha : a * (2 * t) ≤ 15 * (n + 1 - t)) :
    a ^ t ≤ volume t n := by
  refine le_trans (b := 3 ^ t * n.choose t) (power_le_shell ht ha)
    (single_le_sum (f := fun j => 3 ^ j * n.choose j) (fun _ _ => Nat.zero_le _)
      (mem_range.mpr (Nat.lt_succ_self t)))
/-- A coarse shell bound valid at all positive weights. -/
theorem power_le_shell_of_mul_le (ht : 0 < t) (h : t ≤ n) (ha : a * t ≤ 3 * n) :
    a ^ t ≤ 3 ^ t * n.choose t := by
  have h₁ := Nat.choose_mul_pow_le_choose_mul_pow_of_le h t
  rw [Nat.choose_self,one_mul] at h₁
  apply Nat.le_of_mul_le_mul_right _ (pow_pos ht t)
  rw [← mul_pow,mul_assoc]
  exact (Nat.pow_le_pow_left ha _).trans (by rw [mul_pow]; exact Nat.mul_le_mul_left _ h₁)

private theorem coarse (h : t ≤ n) (hv : volume t n ≤ 2 ^ r)
    (ha : 2 ^ a * t ≤ 3 * n) : a * t ≤ r := by
  rcases Nat.eq_zero_or_pos t with rfl|ht
  · simp
  have h₂ : 3 ^ t * n.choose t ≤ volume t n :=
    single_le_sum (f := fun j => 3 ^ j * n.choose j) (fun _ _ => Nat.zero_le _)
      (mem_range.mpr (Nat.lt_succ_self t))
  rw [← Nat.pow_le_pow_iff_right (by decide : 1 < 2),pow_mul]
  exact (power_le_shell_of_mul_le ht h ha).trans (h₂.trans hv)

/-- A numerical consequence for either packing or a Gilbert–Varshamov
volume test. The radius has a different meaning in the two applications. -/
theorem one_percent_volume (hn : r < n) (hr : 100 * r ≤ n) (hv : volume t n ≤ 2 ^ r) :
    11 * t ≤ r ∧ (32 ≤ t → 13 * t ≤ r) := by
  have ht : t ≤ n := by
    by_contra! hf
    have h : 3 ^ n * n.choose n ≤ volume t n := single_le_sum
      (f := fun j => 3 ^ j * n.choose j) (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega))
    rw [Nat.choose_self,mul_one] at h
    exact (Nat.pow_lt_pow_right (by decide : 1 < 2) hn).not_ge
      ((Nat.pow_le_pow_left (by decide) n).trans (h.trans hv))
  have h₁ := coarse ht hv (by omega : 2 ^ 1 * t ≤ 3 * n)
  have h₂ := coarse ht hv (by omega : 2 ^ 8 * t ≤ 3 * n)
  have h₃ := coarse ht hv (by omega : 2 ^ 11 * t ≤ 3 * n)
  refine ⟨h₃,fun h => ?_⟩
  rw [← Nat.pow_le_pow_iff_right (by decide : 1 < 2),pow_mul]
  exact (power_le_volume h (by omega)).trans hv

end QCode
