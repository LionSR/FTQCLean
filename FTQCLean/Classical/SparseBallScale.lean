/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.TensorCodes.RandomLinearRobust

/-!
# Small Hamming balls at the logarithmic sparsity scale

The random code argument for linear robustness needs an exponential
saving `1/M`. Allow distance proportional to `n/(M log M)` by applying
the generating function at a dyadic point of order `1/M`. The same
choice, squared, controls the light words in a tensor square.
-/

open Finset

namespace LinearCode

namespace SparseScale

variable {M a n d E k : ℕ}

/-- One factor of two covers `3 M` coordinates in the generating function. -/
theorem small_factor (ha : 6 * M ≤ 2 ^ a) :
    ((1 : ℝ) + 1 / 2 ^ a) ^ (3 * M) ≤ 2 := by
  have he : (1 : ℝ) + 1 / 2 ^ a ≤ Real.exp (1 / 2 ^ a) := by
    rw [add_comm]
    exact Real.add_one_le_exp _
  have h : 2 * ((3 * M : ℕ) * ((1 : ℝ) / 2 ^ a)) ≤ 1 := by
    push_cast
    rw [← mul_assoc,mul_one_div,div_le_one (by positivity)]
    have h' : (6 : ℝ) * M ≤ 2 ^ a := by exact_mod_cast ha
    linarith
  refine (pow_le_pow_left₀ (by positivity) he _).trans ?_
  rw [← Real.exp_natCast_mul]
  apply le_of_sq_le_sq _ (by norm_num)
  rw [sq,← Real.exp_add,← two_mul]
  exact (Real.exp_le_exp.mpr h).trans (by linarith [Real.exp_one_lt_d9])

/-- The volume exponent is at most `1/M` at radius
`d ≤ 2 n / (3 M a)` with `a = ⌈log₂(6M)⌉` or greater. -/
theorem ball_pow (ha : 6 * M ≤ 2 ^ a) (hd : 3 * M * a * d ≤ 2 * n) :
    hammingBallCard 2 n d ^ M ≤ 2 ^ n := by
  have h := hammingBallCard_two_mul_pow_le n d (t := 1 / 2 ^ a) (by positivity)
    (by rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num))
  let V : ℝ := hammingBallCard 2 n d
  have hv : 0 ≤ V := Nat.cast_nonneg _
  have he : V ≤ (1 + 1 / 2 ^ a) ^ n * 2 ^ (a * d) := by
    have ht : ((1 : ℝ) / 2 ^ a) ^ d * 2 ^ (a * d) = 1 := by
      rw [pow_mul,← mul_pow,one_div,inv_mul_cancel₀ (by positivity),one_pow]
    calc
      _ = V * ((1 / 2 ^ a) ^ d * 2 ^ (a * d)) := by rw [ht,mul_one]
      _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h (by positivity)
  have hpow : (V ^ M) ^ 3 ≤ ((2 : ℝ) ^ n) ^ 3 := by
    calc
      _ = V ^ (3 * M) := by rw [← pow_mul,mul_comm M]
      _ ≤ ((1 + 1 / 2 ^ a) ^ n * 2 ^ (a * d)) ^ (3 * M) := pow_le_pow_left₀ hv he _
      _ = (((1 : ℝ) + 1 / 2 ^ a) ^ (3 * M)) ^ n * 2 ^ (3 * M * a * d) := by
        rw [mul_pow,pow_right_comm,← pow_mul (2 : ℝ),mul_comm (a * d),
          mul_assoc (3 * M)]
      _ ≤ 2 ^ n * 2 ^ (2 * n) :=
        mul_le_mul (pow_le_pow_left₀ (by positivity) (small_factor ha) _)
          (pow_le_pow_right₀ (by norm_num) hd) (by positivity) (by positivity)
      _ = _ := by rw [← pow_add,← pow_mul,show n + 2 * n = n * 3 by omega]
  have hV := le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hpow
  unfold V at hV
  exact_mod_cast hV

theorem ball (hM : 0 < M) (ha : 6 * M ≤ 2 ^ a) (hd : 3 * M * a * d ≤ 2 * n) :
    hammingBallCard 2 n d ≤ 2 ^ (n / M + 1) := by
  refine le_of_pow_le_pow_left₀ (n := M) hM.ne' (Nat.zero_le _)
    ((ball_pow ha hd).trans ?_)
  rw [← pow_mul,mul_comm]
  exact Nat.pow_le_pow_right two_pos (Nat.lt_mul_div_succ n hM).le

/-- Number of bits used in the volume bound. -/
def bits (E : ℕ) := Nat.clog 2 (48 * E)

/-- Reciprocal of the certified relative distance. -/
def divisor (E : ℕ) := 24 * E * bits E

def radius (E n : ℕ) := n / divisor E

theorem le_two_pow (E : ℕ) : 48 * E ≤ 2 ^ bits E := Nat.le_pow_clog (by decide) _

theorem bits_pos (hE : 1 ≤ E) : 0 < bits E := by
  have h := le_two_pow E
  by_contra! hn
  rw [Nat.eq_zero_of_le_zero hn,pow_zero] at h
  omega

theorem divisor_pos (hE : 1 ≤ E) : 0 < divisor E :=
  Nat.mul_pos (by omega) (bits_pos hE)

/-- Sparse rows and columns satisfy the genericity counting bound. -/
theorem sparse (hE : 1 ≤ E) (n : ℕ) :
    hammingBallCard 2 n (2 * radius E n) ≤ 2 ^ (n / (8 * E) + 1) := by
  refine ball (by omega) (a := bits E) (by linarith [le_two_pow E]) ?_
  rw [show 3 * (8 * E) * bits E * (2 * radius E n) =
    2 * (divisor E * radius E n) by unfold divisor; ring]
  exact Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)

/-- A second application to arrays, using twice as many bits, suffices
for the high-rank part of the counting argument. -/
theorem weight (h : RateRegime E n k) :
    hammingBallCard 2 (n * n) (radius E n * (radius E n + 1)) * 2 * 32 ≤
      2 ^ (n / (2 * E) * ((linT E n + 2) / 2)) := by
  have hE := h.pos
  refine h.weight_count_le (ball (by positivity) (a := 2 * bits E) ?_ ?_)
  · rw [mul_comm 2,pow_mul]
    refine le_trans ?_ (Nat.pow_le_pow_left (le_two_pow E) 2)
    nlinarith [sq_nonneg E]
  let b := radius E n
  have hbb : b * (b + 1) ≤ 2 * (b * b) := by nlinarith
  have hd : divisor E * b ≤ n := Nat.mul_div_le _ _
  have hh : bits E ≤ bits E ^ 2 := Nat.le_self_pow (by decide) _
  calc
    _ ≤ 3 * (64 * E ^ 2) * (2 * bits E) * (2 * (b * b)) := Nat.mul_le_mul_left _ hbb
    _ ≤ 3 * (64 * E ^ 2) * (2 * bits E ^ 2) * (2 * (b * b)) := by gcongr
    _ ≤ 2 * ((divisor E * b) * (divisor E * b)) := by
      unfold divisor
      ring_nf
      gcongr
      norm_num
    _ ≤ 2 * (n * n) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hd hd)

end SparseScale

end LinearCode
