/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Real.Sqrt

/-!
# Packing a square family at every length

The square grid of available block sizes loses a vanishing fraction
to rounding. The distance and error exponent remain proportional to
the square root of the requested physical length.
-/

open Real Filter

namespace PatternLoss

private theorem eventual_absorb {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) ≤ exp (c * √n) := by
  have ht := tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [ht.eventually (eventually_ge_atTop (6 / c ^ 3))] with n hn
  change 6 / c ^ 3 ≤ √n at hn
  rw [div_le_iff₀ (by positivity)] at hn
  refine le_trans ?_ (pow_div_factorial_le_exp _ (by positivity : 0 ≤ c * √n) 3)
  norm_num [Nat.factorial]
  have hf : (c * √n) ^ 3 = n * (√n * c ^ 3) := by
    rw [mul_pow, pow_succ (√n), sq_sqrt (by positivity)]
    ring
  rw [hf]
  linarith only [mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg n)]

/-- A square family with At² physical and at least Bt² logical qubits,
distance t+1 and failure at most n times 2 to the power −(t+1) gives
every rate strictly below B/A at all large enough lengths. -/
theorem square_packing {A B : ℕ} {R : ℝ} (ha : 0 < A) (hr : R * A < B) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∃ t : ℕ,
      A * t ^ 2 ≤ n ∧ R * n ≤ ((B * t ^ 2 : ℕ) : ℝ) ∧ c * √n ≤ ↑(t + 1 : ℕ) ∧
      (n : ℝ) * (1 / 2 : ℝ) ^ (t + 1) ≤ exp (-(c * √n)) := by
  let c := (1 / 4 : ℝ) / √A
  have hc : 0 < c := by unfold c; positivity
  have hgap : 0 < (B : ℝ) - R * A := by linarith
  have ht := tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  refine ⟨c, hc, ?_⟩
  filter_upwards [eventual_absorb hc, ht.eventually
    (eventually_ge_atTop (2 * (B : ℝ) * √A / (B - R * A)))] with n hn hN
  change 2 * (B : ℝ) * √A / (B - R * A) ≤ √n at hN
  rw [div_le_iff₀ hgap] at hN
  let x := √n / √A
  let t := ⌊x⌋₊
  have hx : 0 ≤ x := by unfold x; positivity
  have h₀ : (t : ℝ) ≤ x := Nat.floor_le hx
  have h₁ : x < (t : ℝ) + 1 := Nat.lt_floor_add_one x
  have hx' : (A : ℝ) * x = √n * √A := by
    unfold x
    field_simp
    rw [sq_sqrt (by positivity), mul_comm]
  have he : (A : ℝ) * x ^ 2 = n := by
    unfold x
    rw [div_pow, sq_sqrt (by positivity), sq_sqrt (by positivity),
      mul_div_cancel₀ _ (by positivity)]
  have hc' : 4 * (c * √n) < ↑(t + 1 : ℕ) := by
    push_cast
    convert h₁ using 1
    unfold c x
    ring
  refine ⟨t, ?_, ?_, by linarith [show 0 ≤ c * √n by positivity], ?_⟩
  · have h := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Nat.cast_nonneg _) h₀ 2) (Nat.cast_nonneg A)
    rw [he] at h
    exact_mod_cast h
  · have ht : x ^ 2 ≤ (t : ℝ) ^ 2 + 2 * x := by
      nlinarith only [h₀, mul_le_mul_of_nonneg_right
        (show x - t ≤ 1 by linarith) (show 0 ≤ x + t by positivity)]
    have hround : (n : ℝ) ≤ A * (t : ℝ) ^ 2 + 2 * (√n * √A) := by
      rw [← hx']
      linarith only [he, mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg A)]
    have hd := mul_le_mul_of_nonneg_left hN (sqrt_nonneg n)
    rw [← mul_assoc (√n) (√n), ← sq, sq_sqrt (by positivity)] at hd
    push_cast
    apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr ha : (0 : ℝ) < A)
    linarith only [hd, mul_le_mul_of_nonneg_left hround (Nat.cast_nonneg B)]
  have h2 : (1 / 2 : ℝ) ≤ exp (-(1 / 2)) := by linarith [add_one_le_exp (-(1 / 2))]
  refine (mul_le_mul hn (pow_le_pow_left₀ (by norm_num) h2 (t + 1))
    (by positivity) (by positivity)).trans ?_
  rw [← Real.exp_natCast_mul, ← Real.exp_add, Real.exp_le_exp]
  linarith only [hc']

end PatternLoss
