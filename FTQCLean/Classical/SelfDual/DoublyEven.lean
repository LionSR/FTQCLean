/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.Weights.BinaryMacWilliams
import FTQCLean.Classical.Cyclic.GolayDesign
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Analysis.Real.Sqrt

/-!
# Doubly-even self-dual codes have length divisible by `8`

A binary self-dual code all of whose weights are divisible by `4` (a *Type II* code) has length
`n ≡ 0 (mod 8)` (`LinearCode.eight_dvd_card`). Examples are the extended Hamming code `[8, 4, 4]`
and the extended Golay code `[24, 12, 8]`.

The proof is Gleason's. The weight enumerator `W(x, y) = ∑_{c ∈ C} x^{n - wt c} y^{wt c}` is
invariant under

* `T : (x, y) ↦ (x, i y)`, since every weight is divisible by `4` (`LinearCode.weightEnum_I`);
* `M : (x, y) ↦ ((x + y) / √2, (x - y) / √2)`, by the MacWilliams identity for the self-dual
  code `C` with `|C| = 2^{n/2}` (`LinearCode.weightEnum_M`).

Applying `M T` three times to `(1, 0)` gives `(ζ, 0)` with `ζ = (1 + i) / √2` a primitive
eighth root of unity, and `W(x, 0) = x^n`. Hence `ζ^n = W(ζ, 0) = W(1, 0) = 1`, so `8 ∣ n`.

## References

* A. M. Gleason, *Weight polynomials of self-dual codes and the MacWilliams identities*,
  Actes du Congrès International des Mathématiciens (Nice, 1970).
* F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*, Ch. 19, §2.
-/

open Finset Module Complex

namespace LinearCode

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The homogeneous weight enumerator `W(x, y) = ∑_{c ∈ C} x^{n - wt c} y^{wt c}`. -/
noncomputable def weightEnum (C : LinearCode (ZMod 2) ι) (x y : ℂ) : ℂ :=
  ∑ c ∈ words C, x ^ (Fintype.card ι - hammingNorm c) * y ^ hammingNorm c

theorem weightEnum_smul (C : LinearCode (ZMod 2) ι) (t x y : ℂ) :
    weightEnum C (t * x) (t * y) = t ^ Fintype.card ι * weightEnum C x y := by
  simp only [weightEnum, mul_sum]
  refine sum_congr rfl fun c _ => ?_
  have h : hammingNorm c ≤ Fintype.card ι := hammingNorm_le_card_fintype
  rw [show t ^ Fintype.card ι = t ^ (Fintype.card ι - hammingNorm c) * t ^ hammingNorm c by
    rw [← pow_add, Nat.sub_add_cancel h]]
  ring

theorem weightEnum_zero (C : LinearCode (ZMod 2) ι) (x : ℂ) :
    weightEnum C x 0 = x ^ Fintype.card ι := by
  rw [weightEnum, sum_eq_single 0]
  · simp
  · intro c _ hne
    rw [zero_pow (by rwa [Ne, hammingNorm_eq_zero]), mul_zero]
  · intro h
    exact absurd (mem_words.2 C.zero_mem) h

theorem weightEnum_I {C : LinearCode (ZMod 2) ι} (h4 : ∀ x ∈ C, 4 ∣ hammingNorm x)
    (x y : ℂ) :
    weightEnum C x (I * y) = weightEnum C x y := by
  simp only [weightEnum]
  refine sum_congr rfl fun c hc => ?_
  obtain ⟨k, hk⟩ := h4 c (mem_words.1 hc)
  rw [hk, mul_pow, pow_mul I 4 k, I_pow_four, one_pow, one_mul]

omit [DecidableEq ι] in
theorem two_mul_finrank {C : LinearCode (ZMod 2) ι} (hsd : C.IsSelfDual) :
    2 * finrank (ZMod 2) C = Fintype.card ι := by
  have := finrank_dual_add_finrank C
  rw [hsd] at this
  omega

/-- The MacWilliams identity for a self-dual code. -/
theorem weightEnum_mac {C : LinearCode (ZMod 2) ι} (hsd : C.IsSelfDual) (x y : ℂ) :
    (2 : ℂ) ^ finrank (ZMod 2) C * weightEnum C x y = weightEnum C (x + y) (x - y) := by
  have h := binaryMacWilliams C x y
  rw [hsd, LinearCode.card_words] at h
  rw [weightEnum, weightEnum, ← h]
  push_cast
  rfl

/-- `√2` as a complex number. -/
noncomputable def s2 : ℂ := (Real.sqrt 2 : ℂ)

theorem s2_sq : s2 ^ 2 = 2 := by
  rw [s2, ← ofReal_pow, Real.sq_sqrt (by norm_num)]
  norm_num

theorem s2_ne_zero : s2 ≠ 0 := by
  intro h
  have := s2_sq
  rw [h] at this
  norm_num at this

theorem weightEnum_M {C : LinearCode (ZMod 2) ι} (hsd : C.IsSelfDual) (x y : ℂ) :
    weightEnum C ((x + y) / s2) ((x - y) / s2) = weightEnum C x y := by
  have hk := two_mul_finrank hsd
  rw [div_eq_inv_mul, div_eq_inv_mul, weightEnum_smul, ← weightEnum_mac hsd, ← hk, pow_mul,
    ← mul_assoc, inv_pow, s2_sq, ← mul_pow, inv_mul_cancel₀ (two_ne_zero), one_pow, one_mul]

omit [DecidableEq ι] in
/-- **Doubly-even self-dual binary codes have length divisible by `8`.** -/
theorem eight_dvd_card {C : LinearCode (ZMod 2) ι} (hsd : C.IsSelfDual)
    (h4 : ∀ x ∈ C, 4 ∣ hammingNorm x) : 8 ∣ Fintype.card ι := by
  classical
  have hs := s2_sq
  have hs0 := s2_ne_zero
  -- the orbit of `(1, 0)` under `M T`
  have e1 := weightEnum_M hsd 1 0
  have e2 := weightEnum_I h4 (1 / s2) (1 / s2)
  have e3 := weightEnum_M hsd (1 / s2) (I * (1 / s2))
  have e4 := weightEnum_I h4 ((1 / s2 + I * (1 / s2)) / s2) ((1 / s2 - I * (1 / s2)) / s2)
  have e5 := weightEnum_M hsd ((1 / s2 + I * (1 / s2)) / s2) (I * ((1 / s2 - I * (1 / s2)) / s2))
  have hb : ((1 / s2 + I * (1 / s2)) / s2 - I * ((1 / s2 - I * (1 / s2)) / s2)) / s2 = 0 := by
    field_simp
    linear_combination I_sq
  have ha : ((1 / s2 + I * (1 / s2)) / s2 + I * ((1 / s2 - I * (1 / s2)) / s2)) / s2 =
      (1 + I) / s2 := by
    field_simp
    linear_combination (-(1 + I)) * hs - I_sq
  rw [hb, ha, weightEnum_zero, e4, e3, e2] at e5
  rw [add_zero, sub_zero] at e1
  rw [e1, weightEnum_zero, one_pow] at e5
  -- `ζ = (1 + i) / √2` satisfies `ζ² = i`
  have hζ : ((1 + I) / s2) ^ 2 = I := by
    rw [div_pow, hs]
    field_simp
    linear_combination I_sq
  obtain ⟨k, hk⟩ : 2 ∣ Fintype.card ι := ⟨_, (two_mul_finrank hsd).symm⟩
  rw [hk, pow_mul, hζ] at e5
  obtain ⟨m, hm⟩ := isPrimitiveRoot_I.pow_eq_one_iff_dvd k |>.1 e5
  exact ⟨m, by omega⟩

end LinearCode
