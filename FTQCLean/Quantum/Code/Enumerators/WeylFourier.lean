/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.Enumerators.QuditEnumerator

/-!
# Fourier analysis on the Weyl labels

The alphabet of one qudit of dimension `d` is `ZMod d × ZMod d`. On `n` sites we use
the symplectic characters with the average over all `d^(2n)` labels as normalization.

For a real function we use the real part of the Fourier transform. For an even function,
including a function of the weight, this is the whole transform
(`QuditPauli.ofReal_weylFourier`). The normalization is the one used by Zhang and Chen
in *The first and second linear programming bounds for quantum codes and their spectral
improvement*, arXiv:2611.35732v2, Supplemental Material, Section I, before eq. (2).

The alphabet dimension may be composite. We use the orthogonality of the commutation
characters proved in `FTQCLean.Quantum.Code.Enumerators.QuditEnumerator`.
-/

open Finset

namespace QuditPauli

variable {d : ℕ} [NeZero d] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The real part of the normalized Fourier transform of a real function on the Weyl labels.
For even functions this agrees with Zhang–Chen, Supplemental Material, before eq. (2). -/
noncomputable def weylFourier (f : Symp ι (ZMod d) → ℝ) (x : Symp ι (ZMod d)) : ℝ :=
  (((d : ℝ) ^ Fintype.card ι) ^ 2)⁻¹ *
    ∑ y, (phaseChar d (Symp.form y x)).re * f y

omit [DecidableEq ι] in
/-- Swapping two labels conjugates the commutation phase. -/
theorem phaseChar_form_swap (x y : Symp ι (ZMod d)) :
    phaseChar d (Symp.form x y) = star (phaseChar d (Symp.form y x)) := by
  rw [GenPauli.star_addChar, Symp.form_swap x y]

omit [DecidableEq ι] in
theorem phaseChar_form_re_comm (x y : Symp ι (ZMod d)) :
    (phaseChar d (Symp.form x y)).re = (phaseChar d (Symp.form y x)).re := by
  rw [phaseChar_form_swap x y, Complex.star_def, Complex.conj_re]

theorem weylFourier_zero (f : Symp ι (ZMod d) → ℝ) :
    weylFourier f 0 = (((d : ℝ) ^ Fintype.card ι) ^ 2)⁻¹ * ∑ y, f y := by
  simp [weylFourier, AddChar.map_zero_eq_one]

/-- Summing the real transform recovers the value at zero, even for an arbitrary real test. -/
theorem sum_weylFourier (f : Symp ι (ZMod d) → ℝ) :
    ∑ x, weylFourier f x = f 0 := by
  have hD : 0 < (d : ℝ) ^ Fintype.card ι := pow_pos (by exact_mod_cast NeZero.pos d) _
  unfold weylFourier
  rw [← mul_sum, sum_comm]
  have he (y : Symp ι (ZMod d)) :
      ∑ x, (phaseChar d (Symp.form y x)).re =
        if y = 0 then ((d : ℝ) ^ Fintype.card ι) ^ 2 else 0 := by
    simp_rw [phaseChar_form_re_comm y, ← Complex.re_sum, sum_phaseChar_form_univ]
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    split <;> simp [← Complex.ofReal_natCast, ← Complex.ofReal_pow]
  simp_rw [← sum_mul, he, ite_mul, zero_mul]
  rw [sum_ite_eq', ite_eq_left (mem_univ _), inv_mul_cancel_left₀ (pow_ne_zero 2 hD.ne')]

theorem weylFourier_neg (f : Symp ι (ZMod d) → ℝ) (x : Symp ι (ZMod d)) :
    weylFourier f (-x) = weylFourier f x := by
  simp_rw [weylFourier, map_neg, ← GenPauli.star_addChar, Complex.star_def, Complex.conj_re]

/-- The transform of a real even function has no imaginary part. -/
theorem ofReal_weylFourier {f : Symp ι (ZMod d) → ℝ} (hf : ∀ x, f (-x) = f x)
    (x : Symp ι (ZMod d)) :
    (weylFourier f x : ℂ) = (((d : ℂ) ^ Fintype.card ι) ^ 2)⁻¹ *
      ∑ y, phaseChar d (Symp.form y x) * f y := by
  have he : star (∑ y, phaseChar d (Symp.form y x) * f y) =
      ∑ y, phaseChar d (Symp.form y x) * f y := by
    rw [star_sum]
    refine Fintype.sum_equiv (Equiv.neg _) _ _ fun y => ?_
    simp only [Equiv.neg_apply, hf, star_mul', Complex.conj_ofReal, Complex.star_def,
      map_neg, LinearMap.neg_apply]
    rw [← Complex.star_def, GenPauli.star_addChar]
  rw [Complex.star_def, Complex.conj_eq_iff_re, Complex.re_sum] at he
  simp_rw [Complex.re_mul_ofReal] at he
  rw [weylFourier, Complex.ofReal_mul, he]
  push_cast
  rfl

/-- Symmetry of the real Fourier transform in counting measure. -/
theorem sum_mul_weylFourier (f g : Symp ι (ZMod d) → ℝ) :
    ∑ x, f x * weylFourier g x = ∑ x, weylFourier f x * g x := by
  simp only [weylFourier, mul_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [phaseChar_form_re_comm x y]
  ring

/-- Fourier inversion in the normalization of Zhang–Chen, Supplemental Material, before eq. (2). -/
theorem weylFourier_weylFourier {f : Symp ι (ZMod d) → ℝ} (hf : ∀ x, f (-x) = f x)
    (x : Symp ι (ZMod d)) :
    weylFourier (weylFourier f) x = (((d : ℝ) ^ Fintype.card ι) ^ 2)⁻¹ * f x := by
  apply Complex.ofReal_injective
  rw [ofReal_weylFourier (weylFourier_neg f), Complex.ofReal_mul,
    Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_pow, Complex.ofReal_natCast]
  congr 1
  simp_rw [ofReal_weylFourier hf, mul_sum]
  rw [sum_comm]
  have h : ∀ y : Symp ι (ZMod d),
      ∑ z, phaseChar d (Symp.form z x) *
        ((((d : ℂ) ^ Fintype.card ι) ^ 2)⁻¹ * (phaseChar d (Symp.form y z) * f y)) =
      (if y = x then (f y : ℂ) else 0) := by
    intro y
    have he : ∀ z, phaseChar d (Symp.form z x) * phaseChar d (Symp.form y z) =
        phaseChar d (Symp.form z (x - y)) := by
      intro z
      rw [Symp.form_swap y z, ← AddChar.map_add_eq_mul, map_sub, sub_eq_add_neg]
    simp_rw [← mul_assoc, mul_right_comm (phaseChar d (Symp.form _ x))
      ((((d : ℂ) ^ Fintype.card ι) ^ 2)⁻¹), he]
    rw [← sum_mul, ← sum_mul, sum_phaseChar_form_univ]
    by_cases hxy : y = x
    · rw [hxy, sub_self, ite_eq_left rfl, ite_eq_left rfl, ← pow_mul, Nat.mul_comm, pow_mul,
        mul_inv_cancel₀ (pow_ne_zero _ (pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne d)))),
        one_mul]
    · rw [ite_eq_right (sub_ne_zero.mpr (Ne.symm hxy)), ite_eq_right hxy, zero_mul, zero_mul]
  simp_rw [h]
  simp

/-- For radial functions the transform is the Krawtchouk transform, with the same
normalization as for individual Weyl labels (Zhang–Chen, Supplemental Material, eq. (13)). -/
theorem weylFourier_weight (g : ℕ → ℝ) (x : Symp ι (ZMod d)) :
    weylFourier (fun y => g (Symp.weight y)) x =
      (((d : ℝ) ^ Fintype.card ι) ^ 2)⁻¹ * ∑ j ∈ range (Fintype.card ι + 1),
        (krawtchouk (d ^ 2 - 1) (Fintype.card ι) j (Symp.weight x) : ℝ) * g j := by
  rw [weylFourier, sum_eq_sum_range_sum_weight]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  have h := congrArg Complex.re (sum_phaseChar_form x j)
  rw [Complex.re_sum, Complex.intCast_re] at h
  rw [← h, sum_mul]
  refine sum_congr rfl fun y hy => ?_
  rw [(mem_filter.mp hy).2]

end QuditPauli
