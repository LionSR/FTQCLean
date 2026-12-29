/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.Qudit.QutritBridge

/-!
# A one-sided binary Krawtchouk estimate at relative weight 2/5

We need to find a word of a specified even weight in a kernel
of small codimension. Negative terms of the MacWilliams transform
are the only obstruction. The following new estimate bounds each
one by an exponentially small fraction of the value at zero.
We use the dual recurrence, first to establish positivity and
geometric decrease near zero, then to contract a quadratic form
all the way to the midpoint. Reflection uses the even weight.
-/

open Finset

namespace BinaryShell

noncomputable section

/-- The transform on a shell containing `2h` of `5h` positions. -/
def value (h j : ℕ) : ℝ := krawtchouk 1 (5 * h) (2 * h) j

variable {h j d : ℕ}

theorem pos (h : ℕ) : 0 < value h 0 := by
  have hp := Nat.choose_pos (show 2 * h ≤ 5 * h by omega)
  simp only [value, krawtchouk_zero_right, Int.natCast_one, one_pow, one_mul, Int.cast_natCast]
  positivity

theorem reflect (hj : j ≤ 5 * h) : value h (5 * h - j) = value h j := by
  unfold value krawtchouk
  rw [Nat.sub_sub_self hj]
  congr 1
  rw [← sum_range_reflect]
  apply sum_congr rfl
  intro i hi
  have hh : i ≤ 2 * h := Nat.le_of_lt_succ (mem_range.mp hi)
  have hs : (-1 : ℤ) ^ (2 * h - i) = (-1 : ℤ) ^ i := by
    apply mul_right_cancel₀ (by simp : (-1 : ℤ) ^ i ≠ 0)
    rw [← pow_add, Nat.sub_add_cancel hh, ← pow_add, ← two_mul, pow_mul, pow_mul]
    norm_num
  simp only [Nat.add_sub_cancel, Nat.sub_sub_self hh, hs, Int.natCast_one, one_pow]
  ring

theorem recurrence (hj : j ≤ 5 * h) :
    (5 * (h : ℝ) - j) * value h (j + 1) =
      h * value h j - j * value h (j - 1) := by
  have hh := congrArg (fun z : ℤ => (z : ℝ)) (QuditBridge.krawtchouk_dual 1 (5 * h) (2 * h) j hj)
  unfold value
  push_cast at hh
  linarith only [hh]

private theorem edge_step (hh : 0 < h) (hj : 20 * j ≤ h)
    (ha : 0 ≤ value h j) (hb : j = 0 ∨ value h (j - 1) ≤ 10 * value h j)
    (hc : 0 ≤ value h (j - 1)) :
    value h j ≤ 10 * value h (j + 1) ∧ 4 * value h (j + 1) ≤ value h j := by
  have h₁ : 20 * (j : ℝ) ≤ h := by exact_mod_cast hj
  have h₂ : 0 < 5 * (h : ℝ) - j := by linarith [show (0 : ℝ) < h by positivity]
  have h₃ : j * value h (j - 1) ≤ 10 * j * value h j := by
    rcases hb with rfl | he
    · simp
    linarith only [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) j)]
  have h₄ := recurrence (show j ≤ 5 * h by omega)
  have h₅ := mul_le_mul_of_nonneg_right h₁ ha
  have h₆ := mul_nonneg (Nat.cast_nonneg (α := ℝ) j) ha
  constructor
  · apply le_of_mul_le_mul_left _ h₂
    linarith only [h₃, h₄, h₅, h₆]
  apply le_of_mul_le_mul_left _ h₂
  linarith only [h₄, h₅, h₆, mul_nonneg (Nat.cast_nonneg (α := ℝ) j) hc]

/-- The values closest to the two endpoints are harmless.
In this range they stay nonnegative and lose two bits per step. -/
theorem edge (hh : 0 < h) (hj : 20 * j ≤ h) :
    0 ≤ value h j ∧ 4 * value h (j + 1) ≤ value h j ∧
      4 ^ j * value h j ≤ value h 0 ∧ value h j ≤ 10 * value h (j + 1) := by
  induction j with
  | zero =>
    obtain ⟨ha, hb⟩ := edge_step hh hj (pos h).le (.inl rfl) (pos h).le
    exact ⟨(pos h).le, hb, by simp, ha⟩
  | succ j ih =>
    obtain ⟨ha, hb, hc, hd⟩ := ih (by omega)
    have hp : 0 ≤ value h (j + 1) := by linarith
    obtain ⟨ht, hu⟩ := edge_step hh hj hp (.inr hd) ha
    refine ⟨hp, hu, ?_, ht⟩
    rw [pow_succ, mul_assoc]
    exact (mul_le_mul_of_nonneg_left hb (by positivity)).trans hc

/-- Quadratic form adapted to the dual recurrence. -/
def energy (h j : ℕ) : ℝ :=
  (5 * value h (j + 1) - value h j) ^ 2 + 24 * value h j ^ 2

theorem contract (hj : 0 < j) (hm : 2 * j ≤ 5 * h) :
    energy h j ≤ energy h (j - 1) := by
  have h₀ : (j : ℝ) ≤ 5 * (h : ℝ) - j := by
    linarith [show 2 * (j : ℝ) ≤ 5 * h by exact_mod_cast hm]
  have hp : (0 : ℝ) < j := by positivity
  have he : (5 * h - (j : ℝ)) * (5 * value h (j + 1) - value h j) =
      j * (value h j - 5 * value h (j - 1)) := by
    linarith only [recurrence (show j ≤ 5 * h by omega)]
  have hs : (5 * value h (j + 1) - value h j) ^ 2 ≤
      (value h j - 5 * value h (j - 1)) ^ 2 := by
    apply le_of_mul_le_mul_left _ (pow_pos (hp.trans_le h₀) 2)
    rw [← mul_pow, he, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp.le h₀ _) (sq_nonneg _)
  rw [energy, energy, Nat.sub_add_cancel hj]
  linarith only [hs]

theorem energy_le (hj : d ≤ j) (hm : 2 * j ≤ 5 * h) : energy h j ≤ energy h d := by
  induction j, hj using Nat.le_induction with
  | base => exact le_rfl
  | succ j hj ih =>
    have hh := contract (by omega : 0 < j + 1) hm
    exact hh.trans (ih (by omega))

private theorem middle (hh : 0 < h) (hd : 20 * d ≤ h) (hj : d ≤ j)
    (hm : 2 * j ≤ 5 * h) : value h 0 + (4 : ℝ) ^ d / 2 * value h j ≥ 0 := by
  obtain ⟨ha, hb, hc, ht⟩ := edge hh hd
  have hu : 0 ≤ value h (d + 1) := by linarith
  have he : energy h d ≤ 25 * value h d ^ 2 := by
    unfold energy
    nlinarith [mul_nonneg hu (show 0 ≤ 2 * value h d - 5 * value h (d + 1) by linarith)]
  have hs : 24 * value h j ^ 2 ≤ 25 * value h d ^ 2 :=
    le_trans (le_add_of_nonneg_left (sq_nonneg _)) ((energy_le hj hm).trans he)
  have hv : -(2 * value h d) ≤ value h j := by
    by_contra! hl
    have hp : 0 < -(2 * value h d) - value h j := by linarith
    nlinarith [mul_pos hp (show 0 < 2 * value h d - value h j by linarith)]
  linarith only [hc, mul_le_mul_of_nonneg_left hv (by positivity : (0 : ℝ) ≤ 4 ^ d)]

/-- Exponential control on the negative part over the *entire*
binary Hamming scheme. No bound near zero on the positive part
would be possible because the endpoint equals the full volume. -/
theorem lower (hd : 20 * (d / 2 + 1) ≤ h) (hj : j ≤ 5 * h) :
    0 ≤ value h 0 + 2 ^ d * value h j := by
  suffices hs : ∀ i : ℕ, 2 * i ≤ 5 * h → 0 ≤ value h 0 + 2 ^ d * value h i by
    rcases le_total (2 * j) (5 * h) with hm | hm
    · exact hs j hm
    rw [← reflect hj]
    exact hs _ (by omega)
  intro i hi
  have hh : 0 < h := by omega
  by_cases ht : 0 ≤ value h i
  · exact add_nonneg (pos h).le (mul_nonneg (by positivity) ht)
  have hu : d / 2 + 1 ≤ i := le_of_not_gt fun h' => ht (edge hh (by omega)).1
  have ha : (2 : ℝ) ^ d ≤ (4 : ℝ) ^ (d / 2 + 1) / 2 := by
    rw [le_div_iff₀ (by norm_num), ← pow_succ, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  exact le_trans (middle hh hd hu hi) (add_le_add_right
    (mul_le_mul_of_nonpos_right ha (le_of_not_ge ht)) _)

end

end BinaryShell
