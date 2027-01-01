/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.Weights.QaryMacWilliams
import Mathlib.Analysis.Real.Sqrt

/-!
# Ternary self-dual codes have length divisible by `4`

A self-dual linear code over `𝔽₃` has length `n ≡ 0 (mod 4)`
(`LinearCode.Ternary.four_dvd_card`). Examples are the tetracode `[4, 2, 3]` and the extended
ternary Golay code `[12, 6, 6]`.

The proof is Gleason's. Every weight of a self-orthogonal ternary code is divisible by `3`,
since `wt(c) ≡ c · c (mod 3)` (`LinearCode.Ternary.three_dvd_hammingNorm`). So the weight
enumerator `W(x, y) = ∑_{c ∈ C} x^{n - wt c} y^{wt c}` is invariant under

* `T : (x, y) ↦ (x, ω y)` with `ω = (-1 + i√3) / 2` (`LinearCode.Ternary.W_T`);
* `M : (x, y) ↦ ((x + 2y) / √3, (x - y) / √3)`, by the MacWilliams identity for the self-dual
  `C` with `|C| = 3^{n/2}` (`LinearCode.Ternary.W_M`).

Applying `M`, `T`, `M`, `T`, `M` to `(1, 0)` gives `(i, 0)`, and `W(x, 0) = x^n`. Hence
`i^n = W(i, 0) = W(1, 0) = 1`, so `4 ∣ n`.

## References

* A. M. Gleason, *Weight polynomials of self-dual codes and the MacWilliams identities*,
  Actes du Congrès International des Mathématiciens (Nice, 1970).
* F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*, Ch. 19, §2.
-/

open Finset Module Complex

namespace LinearCode.Ternary

open Qary

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The homogeneous weight enumerator of a ternary code. -/
noncomputable def W (C : LinearCode (ZMod 3) ι) (x y : ℂ) : ℂ :=
  ∑ c ∈ words C, x ^ (Fintype.card ι - hammingNorm c) * y ^ hammingNorm c

theorem W_smul (C : LinearCode (ZMod 3) ι) (t x y : ℂ) :
    W C (t * x) (t * y) = t ^ Fintype.card ι * W C x y := by
  simp only [W, mul_sum]
  refine sum_congr rfl fun c _ => ?_
  have h : hammingNorm c ≤ Fintype.card ι := hammingNorm_le_card_fintype
  rw [show t ^ Fintype.card ι = t ^ (Fintype.card ι - hammingNorm c) * t ^ hammingNorm c by
    rw [← pow_add, Nat.sub_add_cancel h]]
  ring

theorem W_zero (C : LinearCode (ZMod 3) ι) (x : ℂ) : W C x 0 = x ^ Fintype.card ι := by
  rw [W, sum_eq_single 0]
  · simp
  · intro c _ hne
    rw [zero_pow (by rwa [Ne, hammingNorm_eq_zero]), mul_zero]
  · intro h
    exact absurd (mem_words.2 C.zero_mem) h

omit [DecidableEq ι] in
/-- **Weights of self-orthogonal ternary codes are divisible by `3`.** -/
theorem three_dvd_hammingNorm {C : LinearCode (ZMod 3) ι} (hle : C ≤ C.dual)
    {c : ι → ZMod 3} (hc : c ∈ C) : 3 ∣ hammingNorm c := by
  have h0 : c ⬝ᵥ c = 0 := mem_dual.1 (hle hc) c hc
  have : c ⬝ᵥ c = (hammingNorm c : ZMod 3) := by
    rw [dotProduct, hammingNorm, card_filter, Nat.cast_sum]
    refine sum_congr rfl fun i _ => ?_
    generalize c i = a
    revert a
    decide
  rwa [this, ZMod.natCast_eq_zero_iff] at h0

omit [DecidableEq ι] in
theorem two_mul_finrank {C : LinearCode (ZMod 3) ι} (hsd : C.IsSelfDual) :
    2 * finrank (ZMod 3) C = Fintype.card ι := by
  have := finrank_dual_add_finrank C
  rw [hsd] at this
  omega

/-- The MacWilliams identity for a ternary self-dual code. -/
theorem W_mac {C : LinearCode (ZMod 3) ι} (hsd : C.IsSelfDual) (x y : ℂ) :
    (3 : ℂ) ^ finrank (ZMod 3) C * W C x y = W C (x + 2 * y) (x - y) := by
  have h := macWilliams C x y
  rw [hsd, card_words, show ((3 : ℕ) : ℂ) - 1 = 2 by norm_num] at h
  push_cast at h
  rw [W, W, h]

/-- `√3` as a complex number. -/
noncomputable def s3 : ℂ := (Real.sqrt 3 : ℂ)

theorem s3_sq : s3 ^ 2 = 3 := by
  rw [s3, ← ofReal_pow, Real.sq_sqrt (by norm_num)]
  norm_num

theorem s3_ne_zero : s3 ≠ 0 := by
  intro h
  have := s3_sq
  rw [h] at this
  norm_num at this

/-- The primitive cube root of unity `ω = (-1 + i√3) / 2`. -/
noncomputable def ω : ℂ := (-1 + I * s3) / 2

theorem ω_sq_add : ω ^ 2 + ω + 1 = 0 := by
  have hs := s3_sq
  simp only [ω]
  linear_combination (1 / 4 : ℂ) * s3 ^ 2 * I_sq - (1 / 4 : ℂ) * hs

theorem one_add_two_mul_ω : 1 + 2 * ω = I * s3 := by
  simp only [ω]
  ring

theorem ω_cube : ω ^ 3 = 1 := by
  linear_combination (ω - 1) * ω_sq_add

theorem W_T {C : LinearCode (ZMod 3) ι} (hsd : C.IsSelfDual) (x y : ℂ) :
    W C x (ω * y) = W C x y := by
  simp only [W]
  refine sum_congr rfl fun c hc => ?_
  obtain ⟨k, hk⟩ := three_dvd_hammingNorm hsd.ge (mem_words.1 hc)
  rw [hk, mul_pow, pow_mul ω 3 k, ω_cube, one_pow, one_mul]

theorem W_M {C : LinearCode (ZMod 3) ι} (hsd : C.IsSelfDual) (x y : ℂ) :
    W C ((x + 2 * y) / s3) ((x - y) / s3) = W C x y := by
  have hk := two_mul_finrank hsd
  rw [div_eq_inv_mul, div_eq_inv_mul, W_smul, ← W_mac hsd, ← hk, pow_mul, ← mul_assoc,
    inv_pow, s3_sq, ← mul_pow, inv_mul_cancel₀ (three_ne_zero), one_pow, one_mul]

omit [DecidableEq ι] in
/-- **Ternary self-dual codes have length divisible by `4`.** -/
theorem four_dvd_card {C : LinearCode (ZMod 3) ι} (hsd : C.IsSelfDual) :
    4 ∣ Fintype.card ι := by
  classical
  have hs := s3_sq
  have hs0 := s3_ne_zero
  have hω := ω_sq_add
  have h1 := one_add_two_mul_ω
  -- the orbit of `(1, 0)` under `M`, `T`, `M`, `T`, `M`
  have e1 := W_M hsd 1 0
  have e2 := W_T hsd (1 / s3) (1 / s3)
  have e3 := W_M hsd (1 / s3) (ω * (1 / s3))
  have e4 := W_T hsd ((1 / s3 + 2 * (ω * (1 / s3))) / s3) ((1 / s3 - ω * (1 / s3)) / s3)
  have e5 := W_M hsd ((1 / s3 + 2 * (ω * (1 / s3))) / s3)
    (ω * ((1 / s3 - ω * (1 / s3)) / s3))
  have hb : ((1 / s3 + 2 * (ω * (1 / s3))) / s3 - ω * ((1 / s3 - ω * (1 / s3)) / s3)) / s3 =
      0 := by
    field_simp
    linear_combination hω
  have ha : ((1 / s3 + 2 * (ω * (1 / s3))) / s3 +
      2 * (ω * ((1 / s3 - ω * (1 / s3)) / s3))) / s3 = I := by
    field_simp
    linear_combination (-2 : ℂ) * hω + 3 * h1 - I * s3 * hs
  rw [hb, ha, W_zero, e4, e3, e2] at e5
  rw [mul_zero, add_zero, sub_zero] at e1
  rw [e1, W_zero, one_pow] at e5
  exact isPrimitiveRoot_I.pow_eq_one_iff_dvd _ |>.1 e5

end LinearCode.Ternary
