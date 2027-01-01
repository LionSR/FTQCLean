/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.Enumerators.WeylFourier

/-!
# A Fourier bound on the dimension of a quantum code

Zhang and Chen, *The first and second linear programming bounds for quantum codes and
their spectral improvement*, arXiv:2611.35732v2, Supplemental Material, Section I,
eqs. (2)–(3).

We keep the two Shor–Laflamme coefficients of each Weyl label separately. In particular
the test function may distinguish errors of the same weight. For a test with nonnegative
Fourier transform, `QCode.finrank_le_of_weylFourier` compares the dimension with the
ratios of the test to its transform on errors of weight less than the distance.
`QCode.IsQuditPure.finrank_le_of_weylFourier` needs only the ratio at zero.
-/

open Matrix Finset Module QuditPauli
open scoped ComplexOrder

namespace QCode

variable {d : ℕ} [NeZero d] {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (Q : QCode (ι → ZMod d))

/-- The coefficient `A_v = |tr (P_v Π)|² / K²` of a single Weyl label
(Zhang–Chen, Supplemental Material, eq. (2)). -/
noncomputable def weylCoeff (v : Symp ι (ZMod d)) : ℝ :=
  ((finrank ℂ Q : ℝ) ^ 2)⁻¹ * Complex.normSq (sigma v * Q.projMatrix).trace

/-- The coefficient `B_v = tr (P_v Π P_v† Π) / K` of a single Weyl label
(Zhang–Chen, Supplemental Material, eq. (2)). -/
noncomputable def dualWeylCoeff (v : Symp ι (ZMod d)) : ℝ :=
  (finrank ℂ Q : ℝ)⁻¹ * (sigma v * Q.projMatrix * (sigma v)ᴴ * Q.projMatrix).trace.re

theorem sum_weylCoeff_weight (j : ℕ) :
    ∑ v : Symp ι (ZMod d) with Symp.weight v = j, Q.weylCoeff v =
      Q.quditWeightCoeff j := by
  simp only [weylCoeff, quditWeightCoeff, Finset.mul_sum]

theorem sum_dualWeylCoeff_weight (j : ℕ) :
    ∑ v : Symp ι (ZMod d) with Symp.weight v = j, Q.dualWeylCoeff v =
      Q.quditDualWeightCoeff j := by
  simp only [dualWeylCoeff, quditDualWeightCoeff, Finset.mul_sum]

theorem weylCoeff_zero (hQ : Q ≠ ⊥) : Q.weylCoeff 0 = 1 := by
  have he := Q.sum_weylCoeff_weight 0
  rwa [filter_quditWeight_eq_zero, sum_singleton, Q.quditWeightCoeff_zero hQ] at he

theorem dualWeylCoeff_zero (hQ : Q ≠ ⊥) : Q.dualWeylCoeff 0 = 1 := by
  have he := Q.sum_dualWeylCoeff_weight 0
  rwa [filter_quditWeight_eq_zero, sum_singleton, Q.quditDualWeightCoeff_zero hQ] at he

theorem weylCoeff_nonneg (v : Symp ι (ZMod d)) : 0 ≤ Q.weylCoeff v :=
  mul_nonneg (by positivity) (Complex.normSq_nonneg _)

theorem dualWeylCoeff_nonneg (v : Symp ι (ZMod d)) : 0 ≤ Q.dualWeylCoeff v :=
  mul_nonneg (by positivity) (Q.trace_quditDualTerm_nonneg v).1

theorem dualWeylCoeff_sub_weylCoeff (v : Symp ι (ZMod d)) :
    Q.dualWeylCoeff v - Q.weylCoeff v = ((finrank ℂ Q : ℝ) ^ 2)⁻¹ * Q.quditCsGap v := by
  rcases eq_or_ne Q ⊥ with rfl | hQ
  · simp [dualWeylCoeff, weylCoeff]
  have hK : (finrank ℂ Q : ℝ) ≠ 0 := by exact_mod_cast Q.finrank_ne_zero_of_ne_bot hQ
  unfold dualWeylCoeff weylCoeff quditCsGap
  field_simp

theorem weylCoeff_le_dualWeylCoeff (v : Symp ι (ZMod d)) :
    Q.weylCoeff v ≤ Q.dualWeylCoeff v := by
  rw [← sub_nonneg, dualWeylCoeff_sub_weylCoeff]
  exact mul_nonneg (by positivity) (Q.quditCsGap_nonneg v)

/-- The coefficients of a Weyl label agree precisely when the error is detectable
(Zhang–Chen, Supplemental Material, following eq. (2)). -/
theorem weylCoeff_eq_dualWeylCoeff_iff (hQ : Q ≠ ⊥) (v : Symp ι (ZMod d)) :
    Q.weylCoeff v = Q.dualWeylCoeff v ↔ sigma v ∈ Q.detectable := by
  have hK : (finrank ℂ Q : ℝ) ≠ 0 := by exact_mod_cast Q.finrank_ne_zero_of_ne_bot hQ
  rw [eq_comm, ← sub_eq_zero, dualWeylCoeff_sub_weylCoeff, mul_eq_zero,
    or_iff_right (inv_ne_zero (pow_ne_zero 2 hK)), quditCsGap_eq_zero_iff Q hQ]

/-- The pointwise MacWilliams identity `B = D K Â` where `D = d^n`, before grouping the
Weyl labels by weight (Zhang–Chen, Supplemental Material, following eq. (2)). -/
theorem dualWeylCoeff_eq_weylFourier (v : Symp ι (ZMod d)) :
    Q.dualWeylCoeff v =
      (d : ℝ) ^ Fintype.card ι * (finrank ℂ Q : ℝ) * weylFourier Q.weylCoeff v := by
  rcases eq_or_ne Q ⊥ with rfl | hQ
  · simp [dualWeylCoeff]
  have hK : (finrank ℂ Q : ℝ) ≠ 0 := by exact_mod_cast Q.finrank_ne_zero_of_ne_bot hQ
  have hD : ((d : ℝ) ^ Fintype.card ι) ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne d))
  have ht := trace_sigma_mul_mul_conjTranspose_mul v Q.projMatrix Q.projMatrix
  simp_rw [mul_assoc, ← Q.normSq_trace_quditSigma_mul_projMatrix] at ht
  have hr := congrArg Complex.re ht
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_pow, ← Complex.ofReal_inv,
    Complex.re_ofReal_mul, Complex.re_sum] at hr
  simp_rw [Complex.re_mul_ofReal] at hr
  rw [dualWeylCoeff, Matrix.mul_assoc, Matrix.mul_assoc, hr, weylFourier]
  simp only [weylCoeff, Finset.mul_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [phaseChar_form_re_comm v u]
  field_simp

/-- Pairing the code with an arbitrary real test, as in Zhang–Chen,
Supplemental Material, eq. (3). -/
theorem sum_mul_dualWeylCoeff (f : Symp ι (ZMod d) → ℝ) :
    ∑ x, f x * Q.dualWeylCoeff x =
    (d : ℝ) ^ Fintype.card ι * (finrank ℂ Q : ℝ) * ∑ x, weylFourier f x * Q.weylCoeff x := by
  simp_rw [dualWeylCoeff_eq_weylFourier, ← sum_mul_weylFourier, Finset.mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

/-- Only the terms of weight below the distance can contribute positively to the
pairing (Zhang–Chen, Supplemental Material, eq. (3)). -/
theorem sum_mul_dualWeylCoeff_le {t : ℕ} (f : Symp ι (ZMod d) → ℝ)
    (hfar : ∀ x, t ≤ Symp.weight x → f x ≤ 0) :
    ∑ x, f x * Q.dualWeylCoeff x ≤
      ∑ x : Symp ι (ZMod d) with Symp.weight x < t, f x * Q.dualWeylCoeff x := by
  apply sum_le_sum_of_subset_of_nonpos (filter_subset _ _)
  intro x hx hx'
  exact mul_nonpos_of_nonpos_of_nonneg
    (hfar x (not_lt.mp fun h => hx' (mem_filter.mpr ⟨hx, h⟩))) (dualWeylCoeff_nonneg Q x)

/-- In a Fourier test the contribution of the zero label alone is positive. -/
theorem weylFourier_zero_le_sum (hQ : Q ≠ ⊥) {f : Symp ι (ZMod d) → ℝ}
    (hpos : ∀ x, 0 ≤ weylFourier f x) :
    weylFourier f 0 ≤ ∑ x, weylFourier f x * Q.weylCoeff x := by
  simpa only [Q.weylCoeff_zero hQ, mul_one] using
    single_le_sum (f := fun x => weylFourier f x * Q.weylCoeff x)
      (fun x _ => mul_nonneg (hpos x) (Q.weylCoeff_nonneg x)) (mem_univ 0)

variable {Q}

/-- **The quantum linear programming bound on individual Weyl labels.**
Zhang–Chen, arXiv:2611.35732v2, eq. (3) and Supplemental Material, eq. (3).
The inequality below the distance is written without division, so a simultaneous zero
of the test and its transform is allowed. No purity or additivity assumption is used. -/
theorem finrank_le_of_weylFourier {t : ℕ} (hQ : Q ≠ ⊥)
    (hd : DistGE (X := fun _ : ι => ZMod d) Q t) {f : Symp ι (ZMod d) → ℝ} {M : ℝ}
    (hpos : ∀ x, 0 ≤ weylFourier f x) (hzero : 0 < weylFourier f 0)
    (hfar : ∀ x, t ≤ Symp.weight x → f x ≤ 0)
    (hnear : ∀ x, Symp.weight x < t → f x ≤ M * weylFourier f x) :
    (finrank ℂ Q : ℝ) ≤ M / (d : ℝ) ^ Fintype.card ι := by
  have hD : 0 < (d : ℝ) ^ Fintype.card ι := pow_pos (by exact_mod_cast NeZero.pos d) _
  let S := univ.filter fun x : Symp ι (ZMod d) => Symp.weight x < t
  let g := fun x => weylFourier f x * Q.weylCoeff x
  have hg (x) : 0 ≤ g x := mul_nonneg (hpos x) (Q.weylCoeff_nonneg x)
  have hK : 0 < (finrank ℂ Q : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (show finrank ℂ Q ≠ 0 from
      mt Submodule.finrank_eq_zero.mp hQ)
  have hu : ∑ x, f x * Q.dualWeylCoeff x ≤ M * ∑ x ∈ S, g x := by
    apply (Q.sum_mul_dualWeylCoeff_le f hfar).trans
    rw [mul_sum]
    refine sum_le_sum fun x hx => ?_
    have hw := (mem_filter.mp hx).2
    have he := (Q.weylCoeff_eq_dualWeylCoeff_iff hQ x).mpr
      ((distGE_iff_quditSigma Q).mp hd x hw)
    unfold g
    rw [← he, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hnear x hw) (Q.weylCoeff_nonneg x)
  rw [Q.sum_mul_dualWeylCoeff] at hu
  have hs : ∑ x ∈ S, g x ≤ ∑ x, g x :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ => hg x
  have hsum : 0 < ∑ x ∈ S, g x := by
    by_contra! h
    have hz := le_antisymm h (sum_nonneg fun x _ => hg x)
    rw [hz, mul_zero] at hu
    exact (mul_pos (mul_pos hD hK) (hzero.trans_le (Q.weylFourier_zero_le_sum hQ hpos))).not_ge hu
  rw [le_div_iff₀ hD, mul_comm]
  exact le_of_mul_le_mul_right
    ((mul_le_mul_of_nonneg_left hs (mul_pos hD hK).le).trans hu) hsum

/-- For a pure code only the origin is needed. This is the pure-code bound after eq. (3)
of Zhang–Chen, Supplemental Material, Section I. -/
theorem IsQuditPure.finrank_le_of_weylFourier {t : ℕ} (hp : Q.IsQuditPure t)
    (hQ : Q ≠ ⊥) {f : Symp ι (ZMod d) → ℝ} (hpos : ∀ x, 0 ≤ weylFourier f x)
    (hzero : 0 < weylFourier f 0) (hfar : ∀ x, t ≤ Symp.weight x → f x ≤ 0) :
    (finrank ℂ Q : ℝ) ≤ f 0 / ((d : ℝ) ^ Fintype.card ι * weylFourier f 0) := by
  have hD : 0 < (d : ℝ) ^ Fintype.card ι := pow_pos (by exact_mod_cast NeZero.pos d) _
  have hx : ∀ x : Symp ι (ZMod d), x ≠ 0 → f x * Q.dualWeylCoeff x ≤ 0 := by
    intro x h
    by_cases hw : t ≤ Symp.weight x
    · exact mul_nonpos_of_nonpos_of_nonneg (hfar x hw) (Q.dualWeylCoeff_nonneg x)
    have hwt := Nat.pos_of_ne_zero (mt Symp.weight_eq_zero.mp h)
    have hne := (hp _ hwt (lt_of_not_ge hw)).2
    rw [← sum_dualWeylCoeff_weight, sum_eq_zero_iff_of_nonneg
      (fun y _ => Q.dualWeylCoeff_nonneg y)] at hne
    rw [hne x (mem_filter.mpr ⟨mem_univ _, rfl⟩), mul_zero]
  rw [le_div_iff₀ (mul_pos hD hzero), ← mul_assoc, mul_comm (finrank ℂ Q : ℝ)]
  apply (mul_le_mul_of_nonneg_left (Q.weylFourier_zero_le_sum hQ hpos)
    (mul_nonneg hD.le (Nat.cast_nonneg _))).trans
  rw [← Q.sum_mul_dualWeylCoeff]
  have hu : ∑ x, f x * Q.dualWeylCoeff x ≤ ∑ x ∈ ({0} : Finset (Symp ι (ZMod d))),
      f x * Q.dualWeylCoeff x := by
    refine sum_le_sum_of_subset_of_nonpos (subset_univ _) fun x _ h => hx x ?_
    simpa using h
  simpa only [sum_singleton, Q.dualWeylCoeff_zero hQ, mul_one] using hu

end QCode
