/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Coding.HammingFilter
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Continuous Chebyshev separation of two Hamming balls

Map the interval `[b+1,N]` to `[1,−1]` by an affine substitution and
take `(1+T_ℓ)/2`. The minimum on the interval `[0,r]` is
`cosh²(ℓ artanh √((b+1−r)/(N−r)))` when `r ≤ b` and `b+1 < N`.
Here we use only its lower bound. This is the classical Chebyshev
polynomial method, with the normalization chosen to keep the filter
nonnegative.
-/

namespace Polynomial.HammingFilter

open Real Chebyshev

variable {N b r : ℕ}

/-- The square root of the fraction of the remaining interval removed
by ignoring the exceptional ball. -/
noncomputable def gap (N b r : ℕ) : ℝ := √(((b : ℝ) + 1 - r) / (N - r))

private theorem gap_lt_one (hr : r ≤ b) (hb : b + 1 < N) : gap N b r < 1 := by
  have h₁ : (r : ℝ) ≤ b := by exact_mod_cast hr
  have h₂ : (b : ℝ) + 1 < N := by exact_mod_cast hb
  rw [gap, sqrt_lt' (by norm_num : (0 : ℝ) < 1), div_lt_iff₀ (by linarith)]
  linarith

private theorem cosh_gap (hr : r ≤ b) (hb : b + 1 < N) :
    cosh (2 * artanh (gap N b r)) = ((N : ℝ) + b + 1 - 2 * r) / (N - b - 1) := by
  have h₁ : (r : ℝ) ≤ b := by exact_mod_cast hr
  have h₂ : (b : ℝ) + 1 < N := by exact_mod_cast hb
  have h₃ : (0 : ℝ) < N - r := by linarith
  have h₄ : (0 : ℝ) < N - b - 1 := by linarith
  have h₅ : 0 ≤ gap N b r := sqrt_nonneg _
  have h₆ : gap N b r ∈ Set.Ioo (-1) 1 := ⟨by linarith, gap_lt_one hr hb⟩
  have h₇ : gap N b r ^ 2 = ((b : ℝ) + 1 - r) / (N - r) :=
    Real.sq_sqrt (div_nonneg (by linarith) h₃.le)
  have h₈ : 0 < 1 - gap N b r ^ 2 := by nlinarith [h₆.2]
  rw [cosh_two_mul, cosh_artanh h₆, sinh_artanh h₆, div_pow, div_pow, Real.sq_sqrt h₈.le]
  have h₉ : 1 - gap N b r ^ 2 = ((N : ℝ) - b - 1) / (N - r) := by
    rw [h₇]
    field_simp
    ring
  rw [h₉, h₇]
  field_simp
  ring

private theorem cosh_sq_le_eval (ℓ : ℕ) {z θ : ℝ} (ht : 0 ≤ θ)
    (hz : cosh (2 * θ) ≤ z) :
    cosh (ℓ * θ) ^ 2 ≤ ((T ℝ ℓ).eval z + 1) / 2 := by
  have hz' := (one_le_cosh _).trans hz
  have h₁ : 2 * θ ≤ arcosh z := by
    rw [← arcosh_cosh (show 0 ≤ 2 * θ by positivity)]
    exact (arcosh_le_arcosh (cosh_pos _) (zero_lt_one.trans_le hz')).mpr hz
  have h₂ : cosh (2 * (ℓ * θ)) ≤ cosh (ℓ * arcosh z) := by
    rw [cosh_le_cosh, abs_of_nonneg (by positivity), abs_of_nonneg (mul_nonneg
      (Nat.cast_nonneg ℓ) (arcosh_nonneg hz')), mul_left_comm]
    exact mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg _)
  rw [cosh_two_mul] at h₂
  have he : (T ℝ ℓ).eval z = cosh (ℓ * arcosh z) := by
    simpa only [cosh_arcosh hz', Int.cast_natCast] using T_real_cosh (arcosh z) ℓ
  rw [he]
  linarith [cosh_sq_sub_sinh_sq (ℓ * θ)]

/-- Squared hyperbolic cosine gain for Chebyshev filtering. -/
noncomputable def gain (N b r ℓ : ℕ) : ℝ := cosh (ℓ * artanh (gap N b r)) ^ 2

theorem gap_le_artanh (hr : r ≤ b) (hb : b + 1 < N) :
    gap N b r ≤ artanh (gap N b r) := by
  simpa using sum_range_le_artanh (show 0 ≤ gap N b r from sqrt_nonneg _)
    (gap_lt_one hr hb) 1

/-- The exact Chebyshev gain is at least an exponential in the degree
times the square root of the discarded fraction. -/
theorem exp_le_four_gain (hr : r ≤ b) (hb : b + 1 < N) (ℓ : ℕ) :
    exp (2 * ℓ * gap N b r) ≤ 4 * gain N b r ℓ := by
  have ht := gap_le_artanh hr hb
  have hle := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg ℓ))
  have he : exp (ℓ * gap N b r) ≤ 2 * cosh (ℓ * artanh (gap N b r)) := by
    rw [cosh_eq]
    linarith [exp_pos (-(ℓ * artanh (gap N b r)))]
  have h := pow_le_pow_left₀ (exp_pos _).le he 2
  rw [← Real.exp_natCast_mul, mul_pow] at h
  simpa only [Nat.cast_ofNat, mul_assoc, gain, show (2 : ℝ) ^ 2 = 4 by norm_num] using h

/-- Affinely rescaled Chebyshev polynomial taking values between
zero and one on `[b+1,N]`. -/
noncomputable def chebyshevPoly (N b ℓ : ℕ) : Polynomial ℝ :=
  C (1 / 2 : ℝ) * ((T ℝ ℓ).comp
    (C ((N : ℝ) - b - 1)⁻¹ * (C ((N : ℝ) + b + 1) - C 2 * X)) + 1)

theorem natDegree_chebyshevPoly (N b ℓ : ℕ) : (chebyshevPoly N b ℓ).natDegree ≤ ℓ := by
  unfold chebyshevPoly
  refine (natDegree_C_mul_le _ _).trans ?_
  rw [natDegree_add_one, natDegree_comp, natDegree_T]
  suffices (C ((N : ℝ) - b - 1)⁻¹ *
      (C ((N : ℝ) + b + 1) - C 2 * X)).natDegree ≤ 1 by
    simpa using Nat.mul_le_mul_left ℓ this
  refine (natDegree_C_mul_le _ _).trans ((natDegree_sub_le _ _).trans ?_)
  exact max_le (by rw [natDegree_C]; decide) ((natDegree_C_mul_le _ _).trans natDegree_X.le)

theorem eval_chebyshevPoly (N b ℓ : ℕ) (z : ℝ) :
    (chebyshevPoly N b ℓ).eval z =
    ((T ℝ ℓ).eval (((N : ℝ) + b + 1 - 2 * z) / (N - b - 1)) + 1) / 2 := by
  simp only [chebyshevPoly, eval_mul, eval_add, eval_comp, eval_C, eval_sub, eval_X, eval_one]
  rw [inv_mul_eq_div]
  ring

theorem eval_chebyshevPoly_at (hr : r ≤ b) (hb : b + 1 < N) (ℓ : ℕ) :
    (chebyshevPoly N b ℓ).eval (r : ℝ) = gain N b r ℓ := by
  rw [eval_chebyshevPoly, ← cosh_gap hr hb, T_real_cosh, Int.cast_natCast, mul_left_comm,
    cosh_two_mul, gain]
  linarith [cosh_sq_sub_sinh_sq (ℓ * artanh (gap N b r))]

/-- The nonnegative Chebyshev filter on a grid of length `N` with
exceptional radius `b` and input radius `r`. -/
noncomputable def chebyshev (hr : r ≤ b) (hb : b + 1 < N) (ℓ : ℕ) :
    HammingFilter N b r ℓ (gain N b r ℓ) 1 := by
  let D := (N : ℝ) - b - 1
  let p := chebyshevPoly N b ℓ
  have h₀ : (b : ℝ) + 1 < N := by exact_mod_cast hb
  have hD : 0 < D := by unfold D; linarith
  let z (i : ℕ) := ((N : ℝ) + b + 1 - 2 * i) / D
  have hp (i : ℕ) : p.eval (i : ℝ) = ((T ℝ ℓ).eval (z i) + 1) / 2 :=
    eval_chebyshevPoly _ _ _ _
  have hfar (i : ℕ) (hi : b < i) (hi' : i ≤ N) :
      (T ℝ ℓ).eval (z i) ∈ Set.Icc (-1) 1 := by
    have hi₀ : (b : ℝ) + 1 ≤ i := by exact_mod_cast hi
    have hi₁ : (i : ℝ) ≤ N := by exact_mod_cast hi'
    apply eval_T_real_mem_Icc
    unfold z
    rw [Set.mem_Icc, le_div_iff₀ hD, div_le_iff₀ hD]
    unfold D
    constructor <;> linarith
  refine ⟨p, natDegree_chebyshevPoly _ _ _, sq_nonneg _, zero_le_one, ?_, ?_, ?_⟩
  · intro i hi
    rw [hp]
    by_cases h : b < i
    · linarith [(hfar i h hi).1]
    · have hi₀ : (i : ℝ) ≤ b := by exact_mod_cast le_of_not_gt h
      have hle : 1 ≤ z i := by
        unfold z
        rw [le_div_iff₀ hD]
        unfold D
        linarith
      linarith [one_le_eval_T_real ℓ hle]
  · intro i hi
    have hi₀ : (i : ℝ) ≤ r := by exact_mod_cast hi
    rw [hp]
    refine cosh_sq_le_eval ℓ (artanh_nonneg (sqrt_nonneg _)) ?_
    rw [cosh_gap hr hb]
    exact div_le_div_of_nonneg_right (by linarith) hD.le
  · intro i hi hi'
    rw [hp]
    linarith [(hfar i hi hi').2]

end Polynomial.HammingFilter
