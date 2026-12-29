/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Coding.DiscreteFilter
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# A uniform quadratic exponent on a finite grid

For a degree budget `ℓ ≤ N−b` the separated values can have ratio
`exp(ℓ² / (8(N−b)))` between the exceptional ball through `b` and all
larger integer distances. This includes small exponents with no
multiplicative loss. Use continuous Chebyshev separation below the
crossover and exact zeros followed by Chebyshev separation above it.
-/

namespace Polynomial.HammingFilter

open Real

variable {N b ℓ : ℕ}

private theorem four_mul_exp_le {x y : ℝ} (h : x + 2 ≤ y) : 4 * exp x ≤ exp y := by
  have he : (4 : ℝ) ≤ exp 2 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, exp_add]
    nlinarith [add_one_le_exp 1]
  refine le_trans ?_ (exp_le_exp.mpr h)
  rw [exp_add, mul_comm _ (exp 2)]
  exact mul_le_mul_of_nonneg_right he (exp_pos _).le

private theorem small {x : ℝ} (hx : 0 ≤ x) (h : x ^ 2 ≤ 112) :
    exp (x ^ 2 / 8) ≤ cosh x ^ 2 := by
  by_cases h₁ : x ≤ 2
  · have h₂ : x ^ 2 ≤ 4 := by nlinarith
    have h₃ : x ^ 2 / 8 < 1 := by linarith
    refine (exp_bound_div_one_sub_of_interval (by positivity) h₃).trans ?_
    have he : 1 + x ^ 2 ≤ cosh x ^ 2 := by
      rw [cosh_sq, add_comm]
      exact add_le_add_left (pow_le_pow_left₀ hx (self_le_sinh_iff.mpr hx) _) _
    refine le_trans ?_ he
    rw [div_le_iff₀ (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_right h₂ (sq_nonneg x)]
  · have h₂ : x ≤ 12 := by nlinarith
    have h₃ : x ^ 2 / 8 + 2 ≤ x + x := by nlinarith
    have he := four_mul_exp_le h₃
    rw [exp_add] at he
    have h₄ : exp x ≤ 2 * cosh x := by
      rw [cosh_eq]
      linarith [exp_pos (-x)]
    nlinarith [pow_le_pow_left₀ (exp_pos _).le h₄ 2]

private theorem budget {M : ℕ} (hm : 2 ≤ M) (hl : ℓ ≤ M)
    (h : 112 ≤ (ℓ : ℝ) ^ 2 / M) :
    ∃ k j : ℕ, k + 1 < M ∧ π * √M * √k + k + j ≤ (ℓ : ℝ) ∧
      (ℓ : ℝ) ^ 2 / (7 * M) ≤ 2 * j * √(((k : ℝ) + 1) / M) := by
  have hm' : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hl' : (ℓ : ℝ) ≤ M := by exact_mod_cast hl
  have he : (ℓ : ℝ) ^ 2 ≤ ℓ * (M : ℝ) := by
    rw [sq]
    exact mul_le_mul_of_nonneg_left hl' (Nat.cast_nonneg _)
  have hℓ : (112 : ℝ) ≤ ℓ :=
    (mul_le_mul_iff_left₀ hm').mp (((le_div_iff₀ hm').mp h).trans he)
  let k := ⌊(ℓ : ℝ) ^ 2 / (49 * M)⌋₊
  let j := ⌈(ℓ : ℝ) / 2⌉₊
  have hk : (k : ℝ) * (49 * M) ≤ (ℓ : ℝ) ^ 2 :=
    (le_div_iff₀ (by positivity)).mp (Nat.floor_le (by positivity))
  have hk' : (k : ℝ) ≤ ℓ / 49 := by
    apply (mul_le_mul_iff_left₀ hm').mp
    linarith
  have hk₀ : √M * √k ≤ (ℓ : ℝ) / 7 := by
    rw [← sqrt_mul (Nat.cast_nonneg _), sqrt_le_iff]
    exact ⟨by positivity, by linarith⟩
  have hj : (j : ℝ) ≤ (ℓ : ℝ) / 2 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  refine ⟨k, j, ?_, ?_, ?_⟩
  · exact_mod_cast (show (k : ℝ) + 1 < M by linarith)
  · have ht := mul_le_mul_of_nonneg_right pi_lt_d2.le
      (show 0 ≤ √M * √k by positivity)
    linarith
  · have hk₁ : (ℓ : ℝ) ^ 2 < ((k : ℝ) + 1) * (49 * M) :=
      (div_lt_iff₀ (by positivity)).mp (Nat.lt_floor_add_one _)
    have hk₂ : (ℓ : ℝ) / (7 * M) ≤ √(((k : ℝ) + 1) / M) := by
      rw [le_sqrt (by positivity) (by positivity)]
      field_simp
      linarith
    have hj' : (ℓ : ℝ) / 2 ≤ j := Nat.le_ceil _
    rw [sq, mul_div_assoc]
    exact mul_le_mul (by linarith) hk₂ (by positivity) (by positivity)

private theorem gap_shift {k : ℕ} (hb : b ≤ N) :
    gap N (b + k) b = √(((k : ℝ) + 1) / (↑(N - b) : ℝ)) := by
  rw [gap, Nat.cast_add, Nat.cast_sub hb]
  congr 2
  ring

/-- **No-prefactor grid filter.** The ratio of the minimum through
radius `b` to the upper bound outside it is at least
`exp(ℓ² / (8(N−b)))`. -/
theorem quadratic (hb : b + 1 < N) (hl : ℓ ≤ N - b) :
    Nonempty (HammingFilter N b b ℓ (exp ((ℓ : ℝ) ^ 2 / (8 * (↑(N - b) : ℝ)))) 1) := by
  let M := N - b
  have hm : 2 ≤ M := by omega
  have hm' : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  let a := exp ((ℓ : ℝ) ^ 2 / (8 * M))
  have aux {g : ℝ} (F : HammingFilter N b b ℓ g 1) (h : a ≤ g) :
      Nonempty (HammingFilter N b b ℓ a 1) :=
    ⟨⟨F.poly, F.degree, (exp_pos _).le, zero_le_one, F.nonneg,
      fun i hi => h.trans (F.near i hi), F.far⟩⟩
  rcases le_total ((ℓ : ℝ) ^ 2 / M) 112 with h | h
  · refine aux (chebyshev le_rfl hb ℓ) ?_
    let x := (ℓ : ℝ) * gap N b b
    have hx : 0 ≤ x := mul_nonneg (by positivity) (sqrt_nonneg _)
    have he : x ^ 2 = (ℓ : ℝ) ^ 2 / M := by
      unfold x
      have hg := gap_shift (k := 0) (show b ≤ N by omega)
      simp only [Nat.add_zero, Nat.cast_zero, zero_add] at hg
      rw [mul_pow, hg, sq_sqrt (by positivity), ← mul_div_assoc, mul_one]
    have ht := gap_le_artanh (le_refl b) hb
    have hc : x ≤ ℓ * artanh (gap N b b) := mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg _)
    have hc' : cosh x ≤ cosh (ℓ * artanh (gap N b b)) := by
      rw [cosh_le_cosh, abs_of_nonneg hx, abs_of_nonneg (hx.trans hc)]
      exact hc
    have he' : a = exp (x ^ 2 / 8) := by
      rw [he, div_div, mul_comm (M : ℝ) 8]
    rw [he']
    exact (small hx (he.le.trans h)).trans (pow_le_pow_left₀ (cosh_pos _).le hc' 2)
  · obtain ⟨k, j, hk, hd, hg⟩ := budget hm hl h
    have hb' : b + k + 1 < N := by omega
    obtain ⟨F⟩ := discrete (le_refl b) hb' hd
    refine aux F ?_
    have hf := exp_le_four_gain (show b ≤ b + k by omega) hb' j
    rw [gap_shift (by omega)] at hf
    have he : (ℓ : ℝ) ^ 2 / (8 * M) + 2 ≤ (ℓ : ℝ) ^ 2 / (7 * M) := by
      rw [le_div_iff₀ hm'] at h
      field_simp
      linarith
    have hh := (four_mul_exp_le (he.trans hg)).trans hf
    exact (mul_le_mul_iff_right₀ (by norm_num : (0 : ℝ) < 4)).mp hh

/-- Available gain from the stronger of the discrete and continuous
filters. In particular, the resulting exponent contains both a
quadratic-in-degree and a square-root-in-radius contribution. -/
noncomputable def separation (N b r ℓ : ℕ) : ℝ :=
  max (exp ((ℓ : ℝ) ^ 2 / (8 * (↑(N - b) : ℝ)))) (gain N b r ℓ)

/-- A single filter witnesses the larger bound at each parameter choice. -/
theorem exists_separation {r : ℕ} (hr : r ≤ b) (hb : b + 1 < N) (hl : ℓ ≤ N - b) :
    Nonempty (HammingFilter N b r ℓ (separation N b r ℓ) 1) := by
  unfold separation
  rcases le_total (gain N b r ℓ) (exp ((ℓ : ℝ) ^ 2 / (8 * (↑(N - b) : ℝ)))) with h | h
  · rw [max_eq_left h]
    obtain ⟨F⟩ := quadratic hb hl
    exact ⟨⟨F.poly, F.degree, F.left_nonneg, F.right_nonneg, F.nonneg,
      fun i hi => F.near i (hi.trans hr), F.far⟩⟩
  · rw [max_eq_right h]
    exact ⟨chebyshev hr hb ℓ⟩

end Polynomial.HammingFilter
