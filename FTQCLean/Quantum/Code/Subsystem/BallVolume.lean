/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/
import FTQCLean.Quantum.Code.Subsystem.HarperProfile
import Mathlib.Data.Nat.Choose.Sum

/-!
# Growth and saturation of binary Hamming balls

The first radius for which a binary ball contains more than half of
the cube is ⌈n/2⌉. A ball whose radius is bounded away from n/2 grows
by a constant factor at each step. The estimates use integers so that
the results also apply at small widths.
-/

open Finset

namespace Reliability.Harper

variable {n r t w : ℕ}

theorem odd_half (m : ℕ) : hammingBallCard 2 (2 * m + 1) m = 2 ^ (2 * m) := by
  simp [hammingBallCard, Nat.sum_range_choose_halfway, pow_mul]

private theorem pascal (n r : ℕ) : hammingBallCard 2 (n + 1) (r + 1) =
    hammingBallCard 2 n r + hammingBallCard 2 n (r + 1) := by
  have he := volume_succ n (r + 1) 0
  simp only [volume, below, zero_mul, add_zero] at he
  exact_mod_cast he

theorem ball_succ (n r : ℕ) :
    hammingBallCard 2 n (r + 1) = hammingBallCard 2 n r + n.choose (r + 1) := by
  simp [hammingBallCard_succ]

/-- More than half the cube has weight at most r when n ≤ 2r. -/
theorem half_lt (h : n ≤ 2 * r) : 2 ^ n < 2 * hammingBallCard 2 n r := by
  rcases Nat.even_or_odd n with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · rw [← two_mul] at h ⊢
    have hu := odd_half j
    cases j with
    | zero =>
      have hp := hammingBallCard_pos 2 0 r
      simp only [Nat.mul_zero, pow_zero]
      omega
    | succ j =>
      rw [pascal] at hu
      have hb := hammingBallCard_mono 2 (2 * (j + 1)) (show j + 1 ≤ r by omega)
      have hh := ball_succ (2 * (j + 1)) j
      have hp := Nat.choose_pos (show j + 1 ≤ 2 * (j + 1) by omega)
      omega
  · have hb := hammingBallCard_mono 2 (2 * j + 1) (show j + 1 ≤ r by omega)
    rw [ball_succ, odd_half] at hb
    rw [pow_succ]
    have hp := Nat.choose_pos (show j + 1 ≤ 2 * j + 1 by omega)
    omega

/-- Ratio of consecutive ball volumes, from the ratios of the summands. -/
theorem ball_ratio (n r : ℕ) :
    (n - r) * hammingBallCard 2 n r ≤ (r + 1) * hammingBallCard 2 n (r + 1) := by
  have h (j : ℕ) (hj : j ∈ range (r + 1)) :
      (n - r) * n.choose j ≤ (r + 1) * n.choose (j + 1) := by
    have hle := mem_range.mp hj
    calc
      _ ≤ (n - j) * n.choose j := Nat.mul_le_mul_right _ (by omega)
      _ = (j + 1) * n.choose (j + 1) := by
        rw [Nat.mul_comm, ← Nat.choose_succ_right_eq, Nat.mul_comm]
      _ ≤ _ := Nat.mul_le_mul_right _ hle
  have hh := sum_le_sum h
  simp only [hammingBallCard, Nat.reduceSub, one_pow, one_mul]
  rw [sum_range_succ' (fun j ↦ n.choose j) (r + 1), Nat.mul_add]
  rw [← Finset.mul_sum, ← Finset.mul_sum] at hh
  exact hh.trans (Nat.le_add_right _ _)

private theorem cumulative (n r t R : ℕ) (h : r + t ≤ R) :
    R * hammingBallCard 2 n r + t * (n - 2 * R) * hammingBallCard 2 n r ≤
      R * hammingBallCard 2 n (r + t) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have h₀ := ih (by omega)
    have h₁ := hammingBallCard_mono 2 n (Nat.le_add_right r t)
    have h₂ : (R + (n - 2 * R)) * hammingBallCard 2 n (r + t) ≤
        R * hammingBallCard 2 n (r + t + 1) := by
      by_cases hr : 2 * R ≤ n
      · exact le_trans (Nat.mul_le_mul_right _ (by omega)) ((ball_ratio n (r + t)).trans
          (Nat.mul_le_mul_right _ (by omega)))
      · rw [Nat.sub_eq_zero_of_le (by omega : n ≤ 2 * R), Nat.add_zero]
        exact Nat.mul_le_mul_left R (hammingBallCard_mono _ _ (by omega))
    rw [Nat.add_mul] at h₂
    have h₃ := Nat.mul_le_mul_left (n - 2 * R) h₁
    rw [Nat.succ_mul, Nat.add_mul, ← Nat.add_assoc r t]
    omega

/-- Widening a ball by w steps frees room for another qubit, as long
as the enlarged radius is at most wn/(2w+1). -/
theorem double_ball (hw : 0 < w) (h : (r + w) * (2 * w + 1) ≤ w * n) :
    2 * hammingBallCard 2 n r ≤ hammingBallCard 2 n (r + w) := by
  let R := r + w
  have hh : R ≤ w * (n - 2 * R) := by
    rw [Nat.mul_sub]
    change R * (2 * w + 1) ≤ w * n at h
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm R, Nat.mul_assoc] at h
    rw [Nat.mul_left_comm w 2]
    omega
  have hu := cumulative n r w R le_rfl
  have hl := Nat.mul_le_mul_right (hammingBallCard 2 n r) hh
  apply Nat.le_of_mul_le_mul_left _ (show 0 < R by unfold R; omega)
  rw [two_mul, Nat.mul_add]
  omega

end Reliability.Harper
