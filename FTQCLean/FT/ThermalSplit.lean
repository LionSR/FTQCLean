/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.WeylClassical
import FTQCLean.FT.WeylHistory

/-!
# The thermal excess of a quasi-free state as a classical field

For a quasi-free state with covariance `T`, the kernel on pairs of histories is the kernel of the
vacuum (`T = 1`) times `exp(−Re⟨Δ, (T − 1) Δ⟩ / 4)`, where `Δ` is the difference of the couplings
of the two histories (`kernel_split`). If the thermal excess `Re⟨f_l, (T − 1) f_m⟩ / 2` is the
covariance `∑_c w_lc w_mc` of a classical Gaussian field, this factor is the mean of the classical
kicks of the field (`integral_fieldChar_eq`) (`docs/research/noncommuting_bath_proof.md`,
Lemma 2). No commutation of the couplings is assumed.

* `vacKernel`: the kernel of the vacuum on pairs of histories.
* `kernel_split`: the kernel of `T` is that of the vacuum times the thermal factor.
* `integral_fieldChar_eq`: the thermal factor is the mean of the kicks.
-/

open Finset Matrix MeasureTheory Complex HistoryState
open scoped InnerProductSpace

namespace WeylDephasing

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {Loc κ : Type*} [Fintype Loc] [Fintype κ]

/-- **The mean of the kicks of a Gaussian field**: for weights with
`∑_c w_lc w_mc = Re⟨f_l, B f_m⟩ / 2`, the mean of `exp(−i ∑_l a_l φ_l)` is
`exp(−Re⟨∑ a_l f_l, B ∑ a_l f_l⟩ / 4)`. -/
theorem integral_fieldChar_eq {ν : κ → Measure ℝ} [∀ c, IsProbabilityMeasure (ν c)]
    (f : Loc → H) (B : H →ₗ[ℂ] H) (w : Loc → κ → ℝ)
    (hw : ∀ l m, ∑ c, w l c * w m c = (⟪f l, B (f m)⟫_ℂ).re / 2) (hν : GaussianWhereUsed w ν)
    (a : Loc → ℝ) :
    ∫ x, fieldChar w x (Multiplicative.ofAdd a) ∂(Measure.pi ν) =
      cexp (-(((⟪comb f a, B (comb f a)⟫_ℂ).re / 4 : ℝ) : ℂ)) := by
  have hq : (⟪comb f a, B (comb f a)⟫_ℂ).re = ∑ l, ∑ m, a l * a m * (⟪f l, B (f m)⟫_ℂ).re := by
    simp only [comb, map_sum, map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
      Complex.conj_ofReal, Complex.re_sum, Complex.re_ofReal_mul]
    rw [sum_comm]
    refine sum_congr rfl fun m _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun l _ => by ring
  have hchar : ∀ x : κ → ℝ, fieldChar w x (Multiplicative.ofAdd a) =
      cexp (((∑ c, (-∑ l, a l * w l c) * x c : ℝ) : ℂ) * I) := fun x => by
    change cexp (-((∑ l, a l * field w x l : ℝ) : ℂ) * I) = _
    congr 1
    rw [← Complex.ofReal_neg]
    congr 2
    simp only [field, mul_sum, neg_mul, sum_neg_distrib, sum_mul, neg_inj]
    rw [sum_comm]
    exact sum_congr rfl fun l _ => sum_congr rfl fun c _ => by ring
  simp only [hchar]
  rw [GaussianCharFun.integral_cexp_sum_mul_I _ fun c hc => hν c (by
    by_contra h
    push Not at h
    exact hc (by simp [h])), hq]
  have h2 : ∑ c, (-∑ l, a l * w l c) ^ 2 = ∑ l, ∑ m, a l * a m * ((⟪f l, B (f m)⟫_ℂ).re / 2) := by
    simp only [neg_sq, sum_sq_kick, hw]
  congr 1
  rw [h2]
  push_cast
  simp only [sum_div, mul_div_assoc]
  ring_nf
  rw [sum_mul, ← sum_neg_distrib]
  refine sum_congr rfl fun l _ => ?_
  rw [sum_mul, ← sum_neg_distrib]
  exact sum_congr rfl fun m _ => by ring

section Kernel

variable {𝒜 : Type*} [Ring 𝒜] [Algebra ℂ 𝒜] [StarRing 𝒜] [StarModule ℂ 𝒜] {α : Type*}

/-- **The kernel of the vacuum on pairs of histories**: the kernel of `weylKernel_eq` for
`T = 1`. -/
noncomputable def vacKernel (g : α → H) (w w' : FreeMonoid α) : ℂ :=
  star (wordPhase g w'.toList) * wordPhase g w.toList *
    cexp (((⟪wordSum g w', wordSum g w⟫_ℂ).im / 2 : ℝ) * I) *
    cexp (-((‖wordSum g w - wordSum g w'‖ ^ 2 / 4 : ℝ) : ℂ))

/-- **The kernel of a quasi-free state is that of the vacuum times the thermal factor.** -/
theorem kernel_split {S : WeylSystem 𝒜 H} (Q : QuasiFree S) (g : α → H) (w w' : FreeMonoid α) :
    Q.ω (star (weylEv S g (MonoidAlgebra.of ℂ _ w')) * weylEv S g (MonoidAlgebra.of ℂ _ w)) =
      vacKernel g w w' * cexp (-(((⟪wordSum g w - wordSum g w',
        ((Q.T - LinearMap.id : H →ₗ[ℂ] H)) (wordSum g w - wordSum g w')⟫_ℂ).re / 4 : ℝ) : ℂ)) := by
  rw [weylKernel_eq, vacKernel]
  set Δ := wordSum g w - wordSum g w'
  have h : (⟪Δ, Q.T Δ⟫_ℂ).re = ‖Δ‖ ^ 2 + (⟪Δ, (Q.T - LinearMap.id : H →ₗ[ℂ] H) Δ⟫_ℂ).re := by
    rw [LinearMap.sub_apply, LinearMap.id_apply, inner_sub_right, Complex.sub_re,
      inner_self_eq_norm_sq_to_K]
    simp [← Complex.ofReal_pow]
  have hD : -((((⟪Δ, Q.T Δ⟫_ℂ).re / 4 : ℝ)) : ℂ) = -((‖Δ‖ ^ 2 / 4 : ℝ) : ℂ) +
      -((((⟪Δ, (Q.T - LinearMap.id : H →ₗ[ℂ] H) Δ⟫_ℂ).re / 4 : ℝ)) : ℂ) := by
    rw [h]; push_cast; ring
  rw [hD, Complex.exp_add]
  ring

/-- **The kernel of a quasi-free state is the mean, over a classical Gaussian field for the thermal
excess, of the kernel of the vacuum with the kicks of the field on the two histories.** -/
theorem kernel_mean {S : WeylSystem 𝒜 H} (Q : QuasiFree S) (g : α → H) (f : Loc → H)
    (sgn : FreeMonoid α →* Multiplicative (Loc → ℝ))
    (hsgn : ∀ w, wordSum g w = comb f (Multiplicative.toAdd (sgn w)))
    {ν : κ → Measure ℝ} [∀ c, IsProbabilityMeasure (ν c)] (wt : Loc → κ → ℝ)
    (hw : ∀ l m, ∑ c, wt l c * wt m c =
      (⟪f l, (Q.T - LinearMap.id : H →ₗ[ℂ] H) (f m)⟫_ℂ).re / 2)
    (hν : GaussianWhereUsed wt ν) (w w' : FreeMonoid α) :
    Q.ω (star (weylEv S g (MonoidAlgebra.of ℂ _ w')) * weylEv S g (MonoidAlgebra.of ℂ _ w)) =
      ∫ x, vacKernel g w w' * (star (fieldChar wt x (sgn w')) * fieldChar wt x (sgn w))
        ∂(Measure.pi ν) := by
  rw [kernel_split, integral_const_mul]
  congr 1
  have hΔ : wordSum g w - wordSum g w' =
      comb f (-Multiplicative.toAdd (sgn w') + Multiplicative.toAdd (sgn w)) := by
    rw [hsgn, hsgn, comb_add, comb_neg]; abel
  rw [hΔ, ← integral_fieldChar_eq f _ wt hw hν]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  have h := fieldChar_neg_mul wt x (Multiplicative.toAdd (sgn w')) (Multiplicative.toAdd (sgn w))
  simp only [ofAdd_toAdd] at h
  exact h.symm

end Kernel

end WeylDephasing
