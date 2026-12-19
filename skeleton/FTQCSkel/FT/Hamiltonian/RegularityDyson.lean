/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Assumptions.NonMarkovianModel
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# The evolution of an integrable time-dependent Hamiltonian

Definition 15.2 lets every term of the Hamiltonian vary in time and states no regularity of the
time dependence; the proof of Lemma 15.6 remarks that the product formula (15.43) must be
adjusted when the terms do not vary smoothly. The products of short-time exponentials at sample
times (`NonMarkovianModel.riemann`) converge for continuous generators only: they see the values
of the generator on a set of measure zero. This file defines the evolution for every generator
that is Bochner integrable in time, by the Dyson series

`U(T) = ∑_n (-i)^n ∫_{0 ≤ s₁ ≤ ⋯ ≤ s_n ≤ T} H(s_n) ⋯ H(s₁)`,

the unique continuous solution of `U(t) = 1 - i ∫₀ᵗ H(s) U(s) ds`. It depends on the generator
only up to null sets of times and is Lipschitz in the generator for the `L¹` norm, which is
what the limit arguments of the regularity units use.

## Main definitions

* `NonMarkovianModel.dysonTerm`: the terms of the Dyson series.
* `NonMarkovianModel.dysonExp`: the evolution `𝒯 exp (-i ∫₀ᵀ H)` of an integrable generator.

## Main statements

* `NonMarkovianModel.norm_dysonTerm_le`, `NonMarkovianModel.summable_dysonTerm`,
  `NonMarkovianModel.norm_dysonExp_le`: the series converges, `‖U(T)‖ ≤ exp ∫₀ᵀ ‖H‖`.
* `NonMarkovianModel.dysonExp_eq_one_add_integral`,
  `NonMarkovianModel.eq_dysonExp_mul_of_integral_eq`: the integral equation and uniqueness.
* `NonMarkovianModel.norm_dysonExp_sub_le`: `‖U_H(T) - U_G(T)‖ ≤ ∫₀ᵀ ‖H - G‖ exp ∫₀ᵀ (‖H‖ + ‖G‖)`.
* `NonMarkovianModel.dysonExp_congr_ae`: generators equal almost everywhere have the same
  evolution.
* `NonMarkovianModel.dysonExp_const`, `NonMarkovianModel.dysonExp_add_time`: constant generators
  and the composition of the evolutions over consecutive intervals.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3, Definition 15.2 (p. 308), eq. (15.43) and the remark after it (pp. 309-310).
-/

open MeasureTheory Set

namespace NonMarkovianModel

section Dyson

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [NormOneClass A] [CompleteSpace A]

/-- **The terms of the Dyson series** of the generator `H`: `D₀ = 1` and
`D_{n+1}(t) = -i ∫₀ᵗ H(s) D_n(s) ds`. -/
noncomputable def dysonTerm (H : ℝ → A) : ℕ → ℝ → A
  | 0, _ => 1
  | n + 1, t => ∫ s in (0 : ℝ)..t, (-Complex.I) • (H s * dysonTerm H n s)

/-- **The evolution of an integrable generator**, `𝒯 exp (-i ∫₀ᵀ H)`: the sum of the Dyson
series (eq. (15.43), for generators with no regularity in time). -/
noncomputable def dysonExp (H : ℝ → A) (T : ℝ) : A :=
  ∑' n, dysonTerm H n T

omit [NormOneClass A] [CompleteSpace A] in
@[simp] theorem dysonTerm_zero (H : ℝ → A) (t : ℝ) : dysonTerm H 0 t = 1 := rfl

omit [NormOneClass A] [CompleteSpace A] in
theorem dysonTerm_succ (H : ℝ → A) (n : ℕ) (t : ℝ) :
    dysonTerm H (n + 1) t = ∫ s in (0 : ℝ)..t, (-Complex.I) • (H s * dysonTerm H n s) := rfl

omit [NormOneClass A] [CompleteSpace A] in
/-- The terms of positive order vanish at time `0`. -/
theorem dysonTerm_succ_zero_time (H : ℝ → A) (n : ℕ) : dysonTerm H (n + 1) 0 = 0 := by
  rw [dysonTerm_succ, intervalIntegral.integral_same]

omit [NormOneClass A] [CompleteSpace A] in
/-- The evolution over the empty interval is `1`. -/
theorem dysonExp_zero_time (H : ℝ → A) : dysonExp H 0 = 1 := by
  unfold dysonExp
  rw [tsum_eq_single 0 fun n hn => ?_]
  · rfl
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    exact dysonTerm_succ_zero_time H m

-- SKEL unit=g15.rg_dyson size=M route=induction; ∫₀ᵗ φ Φⁿ = Φ^{n+1} / (n+1), Φ = ∫₀ ‖H‖
/-- **The terms of the Dyson series are bounded by those of the exponential series**:
`‖D_n(t)‖ ≤ (∫₀ᵗ ‖H‖)ⁿ / n!`. -/
theorem norm_dysonTerm_le {H : ℝ → A} {T : ℝ} (hH : IntervalIntegrable H volume 0 T) (n : ℕ)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖dysonTerm H n t‖ ≤ (∫ s in (0 : ℝ)..t, ‖H s‖) ^ n / n.factorial := by
  sorry

-- SKEL unit=g15.rg_dyson size=S route=comparison with the exponential series, norm_dysonTerm_le
/-- The Dyson series converges absolutely. -/
theorem summable_dysonTerm {H : ℝ → A} {T : ℝ} (hH : IntervalIntegrable H volume 0 T) {t : ℝ}
    (ht : t ∈ Icc 0 T) : Summable fun n => ‖dysonTerm H n t‖ := by
  sorry

-- SKEL unit=g15.rg_dyson size=S route=norm_dysonTerm_le and the series of exp
/-- `‖𝒯 exp (-i ∫₀ᵀ H)‖ ≤ exp ∫₀ᵀ ‖H‖`. -/
theorem norm_dysonExp_le {H : ℝ → A} {T : ℝ} (hT : 0 ≤ T) (hH : IntervalIntegrable H volume 0 T) :
    ‖dysonExp H T‖ ≤ Real.exp (∫ s in (0 : ℝ)..T, ‖H s‖) := by
  sorry

-- SKEL unit=g15.rg_dyson size=M route=continuity of the terms, Weierstrass test
/-- The evolution is continuous in time. -/
theorem continuousOn_dysonExp {H : ℝ → A} {T : ℝ} (hH : IntervalIntegrable H volume 0 T) :
    ContinuousOn (dysonExp H) (Icc 0 T) := by
  sorry

-- SKEL unit=g15.rg_dyson size=M route=sum the recursion; exchange ∑ and ∫
/-- **The integral equation of the evolution**: `U(t) = 1 - i ∫₀ᵗ H(s) U(s) ds`. -/
theorem dysonExp_eq_one_add_integral {H : ℝ → A} {T : ℝ} (hH : IntervalIntegrable H volume 0 T)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    dysonExp H t = 1 + ∫ s in (0 : ℝ)..t, (-Complex.I) • (H s * dysonExp H s) := by
  sorry

-- SKEL unit=g15.rg_dyson size=M route=iterate ‖δ t‖ ≤ ∫₀ᵗ ‖H‖ ‖δ‖ for the difference
/-- **Uniqueness for the integral equation**: a continuous solution of
`U(t) = c - i ∫₀ᵗ H(s) U(s) ds` on `[0, T]` is `t ↦ 𝒯 exp (-i ∫₀ᵗ H) c`. -/
theorem eq_dysonExp_mul_of_integral_eq {H : ℝ → A} {T : ℝ}
    (hH : IntervalIntegrable H volume 0 T) {U : ℝ → A} {c : A} (hU : ContinuousOn U (Icc 0 T))
    (hint : ∀ t ∈ Icc 0 T, U t = c + ∫ s in (0 : ℝ)..t, (-Complex.I) • (H s * U s))
    {t : ℝ} (ht : t ∈ Icc 0 T) : U t = dysonExp H t * c := by
  sorry

-- SKEL unit=g15.rg_dyson size=M route=termwise bound ε Ψ^{n-1} / (n-1)!, see the unit file
/-- **The evolution is Lipschitz in the generator for the `L¹` norm**:
`‖U_H(T) - U_G(T)‖ ≤ (∫₀ᵀ ‖H - G‖) exp (∫₀ᵀ ‖H‖ + ∫₀ᵀ ‖G‖)`. -/
theorem norm_dysonExp_sub_le {H G : ℝ → A} {T : ℝ} (hT : 0 ≤ T)
    (hH : IntervalIntegrable H volume 0 T) (hG : IntervalIntegrable G volume 0 T) :
    ‖dysonExp H T - dysonExp G T‖ ≤ (∫ s in (0 : ℝ)..T, ‖H s - G s‖) *
      Real.exp ((∫ s in (0 : ℝ)..T, ‖H s‖) + ∫ s in (0 : ℝ)..T, ‖G s‖) := by
  sorry

-- SKEL unit=g15.rg_dyson size=S route=equality of the terms by induction
/-- **Generators equal at almost every time have the same evolution.** No integrability is
needed. -/
theorem dysonExp_congr_ae {H G : ℝ → A} {T : ℝ} (hT : 0 ≤ T)
    (h : ∀ᵐ s ∂(volume : Measure ℝ), s ∈ Ioc 0 T → H s = G s) :
    dysonExp H T = dysonExp G T := by
  sorry

-- SKEL unit=g15.rg_dyson size=S route=dysonExp_congr_ae
/-- Generators equal on `[0, T)` have the same evolution over `[0, T]`. -/
theorem dysonExp_congr_Ico {H G : ℝ → A} {T : ℝ} (hT : 0 ≤ T) (h : EqOn H G (Ico 0 T)) :
    dysonExp H T = dysonExp G T := by
  sorry

-- SKEL unit=g15.rg_dyson size=S route=D_n t = (n!)⁻¹ • ((-t * I) • h)ⁿ, exp_eq_tsum
/-- For a time-independent generator the evolution is `e^{-i T h}`. -/
theorem dysonExp_const (h : A) {T : ℝ} (hT : 0 ≤ T) :
    dysonExp (fun _ => h) T = stepExp h T := by
  sorry

-- SKEL unit=g15.rg_dyson size=M route=uniqueness for u ↦ dysonExp H (s + u)
/-- **The evolution over consecutive intervals composes**, later factors to the left:
`U_H(s + t) = U_{H(s + ·)}(t) U_H(s)`. -/
theorem dysonExp_add_time {H : ℝ → A} {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hH : IntervalIntegrable H volume 0 (s + t)) :
    dysonExp H (s + t) = dysonExp (fun u => H (s + u)) t * dysonExp H s := by
  sorry

-- SKEL unit=g15.rg_dyson size=S route=induction on D, dysonExp_add_time
/-- **The evolution over `D` time steps is the time-ordered product of the evolutions of the
steps.** -/
theorem dysonExp_eq_tprod {H : ℝ → A} (D : ℕ) (hH : IntervalIntegrable H volume 0 D) :
    dysonExp H D = tprod (fun j : ℕ => dysonExp (fun s => H (j + s)) 1) D := by
  sorry

end Dyson

end NonMarkovianModel
