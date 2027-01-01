/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.NonMarkovian.Model
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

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

section Primitive

/-- Powers of a function absolutely continuous on `[a, b]` are absolutely continuous. -/
theorem absolutelyContinuousOnInterval_pow {f : ℝ → ℝ} {a b : ℝ}
    (hf : AbsolutelyContinuousOnInterval f a b) (k : ℕ) :
    AbsolutelyContinuousOnInterval (fun x => f x ^ k) a b := by
  induction k with
  | zero =>
    simpa using (contDiffOn_const (c := (1 : ℝ)) (s := uIcc a b)).absolutelyContinuousOnInterval
  | succ k ih => simpa only [pow_succ] using ih.fun_mul hf

/-- **The integral of `φ (c + Φ)ⁿ`** for the primitive `Φ = ∫₀ φ` of an integrable `φ`:
`∫₀ᵗ φ (c + Φ)ⁿ = ((c + Φ(t))ⁿ⁺¹ - cⁿ⁺¹) / (n + 1)`, by the fundamental theorem of calculus for
the absolutely continuous function `(c + Φ)ⁿ⁺¹`. -/
theorem integral_mul_const_add_integral_pow {φ : ℝ → ℝ} {t : ℝ}
    (hφ : IntervalIntegrable φ volume 0 t) (c : ℝ) (n : ℕ) :
    ∫ s in (0 : ℝ)..t, φ s * (c + ∫ r in (0 : ℝ)..s, φ r) ^ n =
      ((c + ∫ r in (0 : ℝ)..t, φ r) ^ (n + 1) - c ^ (n + 1)) / (n + 1) := by
  have hac : AbsolutelyContinuousOnInterval
      (fun x => (c + ∫ r in (0 : ℝ)..x, φ r) ^ (n + 1)) 0 t :=
    absolutelyContinuousOnInterval_pow
      ((contDiffOn_const (c := c) (s := uIcc 0 t)).absolutelyContinuousOnInterval.fun_add
        (hφ.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)) (n + 1)
  have key := hac.integral_deriv_eq_sub
  have hderiv : ∀ᵐ x, x ∈ uIoc (0 : ℝ) t →
      deriv (fun x => (c + ∫ r in (0 : ℝ)..x, φ r) ^ (n + 1)) x =
        (n + 1) * (φ x * (c + ∫ r in (0 : ℝ)..x, φ r) ^ n) := by
    filter_upwards [hφ.ae_hasDerivAt_integral] with x hx hxI
    have h := ((hx (uIoc_subset_uIcc hxI) 0 left_mem_uIcc).const_add c).fun_pow (n + 1)
    rw [h.deriv, Nat.add_sub_cancel]
    push_cast
    ring
  rw [intervalIntegral.integral_congr_ae hderiv, intervalIntegral.integral_const_mul] at key
  simp only [intervalIntegral.integral_same, add_zero] at key
  rw [eq_div_iff (by positivity), mul_comm, key]

/-- `∫₀ᵗ φ Φⁿ / n! = Φ(t)ⁿ⁺¹ / (n + 1)!` for the primitive `Φ = ∫₀ φ` of an integrable `φ`. -/
theorem integral_mul_integral_pow_div_factorial {φ : ℝ → ℝ} {t : ℝ}
    (hφ : IntervalIntegrable φ volume 0 t) (n : ℕ) :
    ∫ s in (0 : ℝ)..t, φ s * ((∫ r in (0 : ℝ)..s, φ r) ^ n / n.factorial) =
      (∫ r in (0 : ℝ)..t, φ r) ^ (n + 1) / (n + 1).factorial := by
  have h := integral_mul_const_add_integral_pow hφ 0 n
  simp only [zero_add, ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true,
    zero_pow, sub_zero] at h
  simp_rw [mul_div_assoc', intervalIntegral.integral_div, h, Nat.factorial_succ]
  push_cast
  field_simp

/-- The primitive of a nonnegative integrable function is nonnegative and nondecreasing. -/
theorem integral_mono_of_nonneg {φ : ℝ → ℝ} (hφ0 : ∀ s, 0 ≤ φ s) {s t : ℝ} (hs : 0 ≤ s)
    (hst : s ≤ t) (hφ : IntervalIntegrable φ volume 0 t) :
    0 ≤ ∫ r in (0 : ℝ)..s, φ r ∧ ∫ r in (0 : ℝ)..s, φ r ≤ ∫ r in (0 : ℝ)..t, φ r :=
  ⟨intervalIntegral.integral_nonneg hs fun r _ => hφ0 r,
    intervalIntegral.integral_mono_interval le_rfl hs hst (Filter.Eventually.of_forall hφ0) hφ⟩

/-- The exponential series as a sum, `∑ xⁿ / n! = eˣ`. -/
theorem hasSum_pow_div_factorial_exp (x : ℝ) :
    HasSum (fun n => x ^ n / n.factorial) (Real.exp x) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp x

/-- An element of norm at most `m Φⁿ / n!` for every `n` is zero. -/
theorem eq_zero_of_forall_norm_le_pow_div {E : Type*} [NormedAddCommGroup E] {x : E} {m Φ : ℝ}
    (h : ∀ n : ℕ, ‖x‖ ≤ m * (Φ ^ n / n.factorial)) : x = 0 := by
  have hlim : Filter.Tendsto (fun n : ℕ => m * (Φ ^ n / n.factorial)) Filter.atTop (nhds 0) := by
    simpa using (FloorSemiring.tendsto_pow_div_factorial_atTop Φ).const_mul m
  exact norm_le_zero_iff.mp (ge_of_tendsto' hlim h)

end Primitive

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

omit [NormOneClass A] [CompleteSpace A] in
/-- The terms of the Dyson series are continuous on `[0, T]`. -/
theorem continuousOn_dysonTerm {H : ℝ → A} {T : ℝ} (hH : IntervalIntegrable H volume 0 T)
    (n : ℕ) : ContinuousOn (dysonTerm H n) (uIcc 0 T) := by
  induction n with
  | zero => exact continuousOn_const
  | succ n ih =>
    exact intervalIntegral.continuousOn_primitive_interval'
      ((hH.mul_continuousOn ih).smul (-Complex.I)) left_mem_uIcc

omit [NormOneClass A] [CompleteSpace A] in
/-- The integrand `s ↦ H(s) D_n(s)` of the Dyson recursion is integrable on `[0, T]`. -/
theorem intervalIntegrable_mul_dysonTerm {H : ℝ → A} {T : ℝ}
    (hH : IntervalIntegrable H volume 0 T) (n : ℕ) :
    IntervalIntegrable (fun s => H s * dysonTerm H n s) volume 0 T :=
  hH.mul_continuousOn (continuousOn_dysonTerm hH n)

omit [NormOneClass A] [CompleteSpace A] in
/-- **One step of the Picard iteration**: if `‖f‖ ≤ m Φⁿ / n!` on `[0, T]`, with `Φ = ∫₀ ‖H‖`,
then `‖∫₀ᵗ -i H f‖ ≤ m Φ(t)ⁿ⁺¹ / (n + 1)!`. -/
theorem norm_integral_mul_le_pow_div {H f : ℝ → A} {T m : ℝ}
    (hH : IntervalIntegrable H volume 0 T) {n : ℕ}
    (hf : ∀ s ∈ Icc 0 T, ‖f s‖ ≤ m * ((∫ r in (0 : ℝ)..s, ‖H r‖) ^ n / n.factorial))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖∫ s in (0 : ℝ)..t, (-Complex.I) • (H s * f s)‖ ≤
      m * ((∫ r in (0 : ℝ)..t, ‖H r‖) ^ (n + 1) / (n + 1).factorial) := by
  have htT : uIcc 0 t ⊆ uIcc 0 T := uIcc_subset_uIcc left_mem_uIcc (Icc_subset_uIcc ht)
  have hφ : IntervalIntegrable (fun s => ‖H s‖) volume 0 t := (hH.mono_set htT).norm
  have hΦ : ContinuousOn (fun s => m * ((∫ r in (0 : ℝ)..s, ‖H r‖) ^ n / n.factorial))
      (uIcc 0 t) :=
    continuousOn_const.mul
      (((intervalIntegral.continuousOn_primitive_interval' hφ left_mem_uIcc).pow n).div_const _)
  refine (intervalIntegral.norm_integral_le_of_norm_le ht.1 ?_
    (hφ.mul_continuousOn hΦ)).trans_eq ?_
  · refine Filter.Eventually.of_forall fun s hs => ?_
    rw [norm_smul, norm_neg, Complex.norm_I, one_mul]
    exact (norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_left (hf s ⟨hs.1.le, hs.2.trans ht.2⟩) (norm_nonneg _))
  · simp_rw [mul_left_comm _ m]
    rw [intervalIntegral.integral_const_mul, integral_mul_integral_pow_div_factorial hφ]

omit [CompleteSpace A] in
/-- **The terms of the Dyson series are bounded by those of the exponential series**:
`‖D_n(t)‖ ≤ (∫₀ᵗ ‖H‖)ⁿ / n!`. -/
theorem norm_dysonTerm_le {H : ℝ → A} {T : ℝ} (hH : IntervalIntegrable H volume 0 T) (n : ℕ)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖dysonTerm H n t‖ ≤ (∫ s in (0 : ℝ)..t, ‖H s‖) ^ n / n.factorial := by
  induction n generalizing t with
  | zero => simp
  | succ n ih =>
    rw [dysonTerm_succ]
    simpa only [one_mul] using
      norm_integral_mul_le_pow_div (m := 1) hH (fun s hs => by simpa using ih hs) ht

omit [CompleteSpace A] in
/-- The Dyson series converges absolutely. -/
theorem summable_dysonTerm {H : ℝ → A} {T : ℝ} (hH : IntervalIntegrable H volume 0 T) {t : ℝ}
    (ht : t ∈ Icc 0 T) : Summable fun n => ‖dysonTerm H n t‖ :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => norm_dysonTerm_le hH n ht)
    (Real.summable_pow_div_factorial _)

omit [CompleteSpace A] in
/-- `‖𝒯 exp (-i ∫₀ᵀ H)‖ ≤ exp ∫₀ᵀ ‖H‖`. -/
theorem norm_dysonExp_le {H : ℝ → A} {T : ℝ} (hT : 0 ≤ T) (hH : IntervalIntegrable H volume 0 T) :
    ‖dysonExp H T‖ ≤ Real.exp (∫ s in (0 : ℝ)..T, ‖H s‖) :=
  tsum_of_norm_bounded (hasSum_pow_div_factorial_exp _)
    fun n => norm_dysonTerm_le hH n ⟨hT, le_rfl⟩

omit [CompleteSpace A] in
/-- On `[0, T]` the terms of the Dyson series are bounded by those of `exp ∫₀ᵀ ‖H‖`. -/
theorem norm_dysonTerm_le_of_mem {H : ℝ → A} {T : ℝ} (hH : IntervalIntegrable H volume 0 T)
    (n : ℕ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖dysonTerm H n t‖ ≤ (∫ s in (0 : ℝ)..T, ‖H s‖) ^ n / n.factorial := by
  obtain ⟨h0, hle⟩ := integral_mono_of_nonneg (fun s => norm_nonneg (H s)) ht.1 ht.2 hH.norm
  exact (norm_dysonTerm_le hH n ht).trans (by gcongr)

/-- The evolution is continuous in time. -/
theorem continuousOn_dysonExp {H : ℝ → A} {T : ℝ} (hH : IntervalIntegrable H volume 0 T) :
    ContinuousOn (dysonExp H) (Icc 0 T) :=
  continuousOn_tsum (fun n => (continuousOn_dysonTerm hH n).mono Icc_subset_uIcc)
    (Real.summable_pow_div_factorial _) fun n _ ht => norm_dysonTerm_le_of_mem hH n ht

/-- **The integral equation of the evolution**: `U(t) = 1 - i ∫₀ᵗ H(s) U(s) ds`. -/
theorem dysonExp_eq_one_add_integral {H : ℝ → A} {T : ℝ} (hH : IntervalIntegrable H volume 0 T)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    dysonExp H t = 1 + ∫ s in (0 : ℝ)..t, (-Complex.I) • (H s * dysonExp H s) := by
  have htT : uIcc 0 t ⊆ uIcc 0 T := uIcc_subset_uIcc left_mem_uIcc (Icc_subset_uIcc ht)
  have hsub : ∀ s ∈ uIoc 0 t, s ∈ Icc 0 T := fun s hs => by
    rw [uIoc_of_le ht.1] at hs
    exact ⟨hs.1.le, hs.2.trans ht.2⟩
  set M := ∫ s in (0 : ℝ)..T, ‖H s‖
  have hint : HasSum (fun n => ∫ s in (0 : ℝ)..t, (-Complex.I) • (H s * dysonTerm H n s))
      (∫ s in (0 : ℝ)..t, (-Complex.I) • (H s * dysonExp H s)) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun n s => ‖H s‖ * (M ^ n / n.factorial)) (fun n => ?_) (fun n => ?_) ?_ ?_ ?_
    · exact (((intervalIntegrable_mul_dysonTerm hH n).mono_set htT).smul
        (-Complex.I)).def'.aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun s hs => ?_
      rw [norm_smul, norm_neg, Complex.norm_I, one_mul]
      exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left
        (norm_dysonTerm_le_of_mem hH n (hsub s hs)) (norm_nonneg _))
    · exact Filter.Eventually.of_forall fun s _ =>
        (Real.summable_pow_div_factorial M).mul_left _
    · simp_rw [tsum_mul_left, (hasSum_pow_div_factorial_exp M).tsum_eq]
      exact ((hH.mono_set htT).norm).mul_const _
    · refine Filter.Eventually.of_forall fun s hs => ?_
      exact (((summable_dysonTerm hH (hsub s hs)).of_norm.hasSum).mul_left (H s)).const_smul
        (-Complex.I)
  rw [dysonExp, (summable_dysonTerm hH ht).of_norm.tsum_eq_zero_add, ← hint.tsum_eq]
  rfl

omit [NormOneClass A] in
/-- Right multiplication by a constant commutes with the interval integral of an integrable
function. -/
theorem integral_mul_const_of_intervalIntegrable {f : ℝ → A} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b) (c : A) :
    ∫ s in a..b, f s * c = (∫ s in a..b, f s) * c :=
  ((ContinuousLinearMap.mul ℂ A).flip c).intervalIntegral_comp_comm hf

/-- **Uniqueness for the integral equation**: a continuous solution of
`U(t) = c - i ∫₀ᵗ H(s) U(s) ds` on `[0, T]` is `t ↦ 𝒯 exp (-i ∫₀ᵗ H) c`. -/
theorem eq_dysonExp_mul_of_integral_eq {H : ℝ → A} {T : ℝ}
    (hH : IntervalIntegrable H volume 0 T) {U : ℝ → A} {c : A} (hU : ContinuousOn U (Icc 0 T))
    (hint : ∀ t ∈ Icc 0 T, U t = c + ∫ s in (0 : ℝ)..t, (-Complex.I) • (H s * U s))
    {t : ℝ} (ht : t ∈ Icc 0 T) : U t = dysonExp H t * c := by
  have hsubT : ∀ {t}, t ∈ Icc 0 T → uIcc 0 t ⊆ Icc 0 T := fun ht => by
    rw [uIcc_of_le ht.1]
    exact Icc_subset_Icc_right ht.2
  have hcont : ContinuousOn (fun s => U s - dysonExp H s * c) (Icc 0 T) :=
    hU.sub ((continuousOn_dysonExp hH).mul continuousOn_const)
  have hintg : ∀ {V : ℝ → A}, ContinuousOn V (Icc 0 T) → ∀ {t}, t ∈ Icc 0 T →
      IntervalIntegrable (fun s => (-Complex.I) • (H s * V s)) volume 0 t := fun hV t ht =>
    ((hH.mono_set (uIcc_subset_uIcc left_mem_uIcc (Icc_subset_uIcc ht))).mul_continuousOn
      (hV.mono (hsubT ht))).smul (-Complex.I)
  have hδ : ∀ t ∈ Icc 0 T, U t - dysonExp H t * c =
      ∫ s in (0 : ℝ)..t, (-Complex.I) • (H s * (U s - dysonExp H s * c)) := by
    intro t ht
    rw [hint t ht, dysonExp_eq_one_add_integral hH ht, add_mul, one_mul,
      ← integral_mul_const_of_intervalIntegrable (hintg (continuousOn_dysonExp hH) ht),
      add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub (hintg hU ht)]
    · refine intervalIntegral.integral_congr fun s _ => ?_
      simp only [smul_mul_assoc, mul_assoc, mul_sub, smul_sub]
    · exact (hintg (continuousOn_dysonExp hH) ht).mul_const c
  obtain ⟨m, hm⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  have key : ∀ n : ℕ, ∀ s ∈ Icc 0 T, ‖U s - dysonExp H s * c‖ ≤
      m * ((∫ r in (0 : ℝ)..s, ‖H r‖) ^ n / n.factorial) := by
    intro n
    induction n with
    | zero => simpa using hm
    | succ n ih =>
      intro s hs
      rw [hδ s hs]
      exact norm_integral_mul_le_pow_div hH ih hs
  exact sub_eq_zero.mp (eq_zero_of_forall_norm_le_pow_div fun n => key n t ht)

omit [NormOneClass A] [CompleteSpace A] in
/-- The difference of the Dyson terms of two generators satisfies
`D_{n+1}^H - D_{n+1}^G = -i ∫₀ᵗ ((H - G) D_n^H + G (D_n^H - D_n^G))`. -/
theorem dysonTerm_succ_sub {H G : ℝ → A} {T : ℝ} (hH : IntervalIntegrable H volume 0 T)
    (hG : IntervalIntegrable G volume 0 T) (n : ℕ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    dysonTerm H (n + 1) t - dysonTerm G (n + 1) t = ∫ s in (0 : ℝ)..t, (-Complex.I) •
      ((H s - G s) * dysonTerm H n s + G s * (dysonTerm H n s - dysonTerm G n s)) := by
  have htT : uIcc 0 t ⊆ uIcc 0 T := uIcc_subset_uIcc left_mem_uIcc (Icc_subset_uIcc ht)
  have h1 : IntervalIntegrable (fun s => (-Complex.I) • (H s * dysonTerm H n s)) volume 0 t :=
    ((intervalIntegrable_mul_dysonTerm hH n).mono_set htT).smul (-Complex.I)
  have h2 : IntervalIntegrable (fun s => (-Complex.I) • (G s * dysonTerm G n s)) volume 0 t :=
    ((intervalIntegrable_mul_dysonTerm hG n).mono_set htT).smul (-Complex.I)
  rw [dysonTerm_succ, dysonTerm_succ, ← intervalIntegral.integral_sub h1 h2]
  refine intervalIntegral.integral_congr fun s _ => ?_
  simp only [← smul_sub, sub_mul, mul_sub]
  abel_nf

omit [CompleteSpace A] in
/-- **Termwise Lipschitz bound**: for `t ∈ [0, T]`,
`‖D_{n+1}^H(t) - D_{n+1}^G(t)‖ ≤ ε(t) Ψ(t)ⁿ / n!` with `ε = ∫₀ ‖H - G‖` and
`Ψ = ∫₀ ‖H‖ + ∫₀ ‖G‖`. -/
theorem norm_dysonTerm_succ_sub_le {H G : ℝ → A} {T : ℝ} (hH : IntervalIntegrable H volume 0 T)
    (hG : IntervalIntegrable G volume 0 T) (n : ℕ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖dysonTerm H (n + 1) t - dysonTerm G (n + 1) t‖ ≤ (∫ s in (0 : ℝ)..t, ‖H s - G s‖) *
      (((∫ s in (0 : ℝ)..t, ‖H s‖) + ∫ s in (0 : ℝ)..t, ‖G s‖) ^ n / n.factorial) := by
  have hint : ∀ {t}, t ∈ Icc 0 T → uIcc 0 t ⊆ uIcc 0 T := fun ht =>
    uIcc_subset_uIcc left_mem_uIcc (Icc_subset_uIcc ht)
  have hnorm : ∀ s (a b : A), ‖(-Complex.I) • ((H s - G s) * a + G s * b)‖ ≤
      ‖H s - G s‖ * ‖a‖ + ‖G s‖ * ‖b‖ := fun s a b => by
    rw [norm_smul, norm_neg, Complex.norm_I, one_mul]
    exact (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
  have hε : IntervalIntegrable (fun s => ‖H s - G s‖) volume 0 T := (hH.sub hG).norm
  induction n generalizing t with
  | zero =>
    rw [dysonTerm_succ_sub hH hG 0 ht]
    refine (intervalIntegral.norm_integral_le_of_norm_le ht.1
      (Filter.Eventually.of_forall fun s _ => (hnorm s _ _).trans_eq ?_)
      (hε.mono_set (hint ht))).trans_eq ?_
    · simp
    · simp
  | succ n ih =>
    have hsub : ∀ {s}, s ∈ Ioc 0 t → s ∈ Icc 0 T := fun hs => ⟨hs.1.le, hs.2.trans ht.2⟩
    set ΦH : ℝ → ℝ := fun s => ∫ r in (0 : ℝ)..s, ‖H r‖
    set ΦG : ℝ → ℝ := fun s => ∫ r in (0 : ℝ)..s, ‖G r‖
    set ε : ℝ → ℝ := fun s => ∫ r in (0 : ℝ)..s, ‖H r - G r‖
    have hmonoH : ∀ {s}, s ∈ Ioc 0 t → 0 ≤ ΦH s ∧ ΦH s ≤ ΦH t := fun hs =>
      integral_mono_of_nonneg (fun r => norm_nonneg (H r)) hs.1.le hs.2
        (hH.norm.mono_set (hint ht))
    have hmonoG : ∀ {s}, s ∈ Ioc 0 t → 0 ≤ ΦG s ∧ ΦG s ≤ ΦG t := fun hs =>
      integral_mono_of_nonneg (fun r => norm_nonneg (G r)) hs.1.le hs.2
        (hG.norm.mono_set (hint ht))
    have hmonoε : ∀ {s}, s ∈ Ioc 0 t → 0 ≤ ε s ∧ ε s ≤ ε t := fun hs =>
      integral_mono_of_nonneg (fun r => norm_nonneg (H r - G r)) hs.1.le hs.2
        (hε.mono_set (hint ht))
    have hcont : ContinuousOn (fun s => ε t * ((ΦH t + ΦG s) ^ n / n.factorial)) (uIcc 0 t) :=
      continuousOn_const.mul (((continuousOn_const.add
        (intervalIntegral.continuousOn_primitive_interval' (hG.norm.mono_set (hint ht))
          left_mem_uIcc)).pow n).div_const _)
    have h1 := (hε.mono_set (hint ht)).mul_const (ΦH t ^ (n + 1) / (n + 1).factorial)
    have h2 := (hG.norm.mono_set (hint ht)).mul_continuousOn hcont
    rw [dysonTerm_succ_sub hH hG (n + 1) ht]
    refine (intervalIntegral.norm_integral_le_of_norm_le ht.1
      (Filter.Eventually.of_forall fun s hs => (hnorm s _ _).trans ?_) (h1.add h2)).trans_eq ?_
    · obtain ⟨hH0, hHle⟩ := hmonoH hs
      obtain ⟨hG0, -⟩ := hmonoG hs
      obtain ⟨hε0, hεle⟩ := hmonoε hs
      refine add_le_add (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
        (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      · exact (norm_dysonTerm_le hH (n + 1) (hsub hs)).trans (by gcongr)
      · exact (ih (hsub hs)).trans (by gcongr; exact hε0.trans hεle)
    · have h3 : ∀ s, ‖G s‖ * (ε t * ((ΦH t + ΦG s) ^ n / n.factorial)) =
          ε t / n.factorial * (‖G s‖ * (ΦH t + ΦG s) ^ n) := fun s => by ring
      rw [intervalIntegral.integral_add h1 h2, intervalIntegral.integral_mul_const]
      simp_rw [h3]
      rw [intervalIntegral.integral_const_mul,
        integral_mul_const_add_integral_pow (hG.norm.mono_set (hint ht)) (ΦH t) n,
        Nat.factorial_succ]
      push_cast
      field_simp
      ring

/-- The Dyson series of `H` minus that of `G`, from the first order on. -/
theorem dysonExp_sub_eq_tsum {H G : ℝ → A} {T : ℝ} (hH : IntervalIntegrable H volume 0 T)
    (hG : IntervalIntegrable G volume 0 T) {t : ℝ} (ht : t ∈ Icc 0 T) :
    dysonExp H t - dysonExp G t = ∑' n, (dysonTerm H (n + 1) t - dysonTerm G (n + 1) t) := by
  have hsH := (summable_dysonTerm hH ht).of_norm
  have hsG := (summable_dysonTerm hG ht).of_norm
  rw [dysonExp, dysonExp, ← (hsH.hasSum.sub hsG.hasSum).tsum_eq, (hsH.sub hsG).tsum_eq_zero_add]
  simp

/-- **The evolution is Lipschitz in the generator for the `L¹` norm**:
`‖U_H(T) - U_G(T)‖ ≤ (∫₀ᵀ ‖H - G‖) exp (∫₀ᵀ ‖H‖ + ∫₀ᵀ ‖G‖)`. -/
theorem norm_dysonExp_sub_le {H G : ℝ → A} {T : ℝ} (hT : 0 ≤ T)
    (hH : IntervalIntegrable H volume 0 T) (hG : IntervalIntegrable G volume 0 T) :
    ‖dysonExp H T - dysonExp G T‖ ≤ (∫ s in (0 : ℝ)..T, ‖H s - G s‖) *
      Real.exp ((∫ s in (0 : ℝ)..T, ‖H s‖) + ∫ s in (0 : ℝ)..T, ‖G s‖) := by
  rw [dysonExp_sub_eq_tsum hH hG ⟨hT, le_rfl⟩]
  exact tsum_of_norm_bounded ((hasSum_pow_div_factorial_exp _).mul_left _)
    fun n => norm_dysonTerm_succ_sub_le hH hG n ⟨hT, le_rfl⟩

omit [NormOneClass A] [CompleteSpace A] in
/-- **Generators equal at almost every time have the same evolution.** No integrability is
needed. -/
theorem dysonExp_congr_ae {H G : ℝ → A} {T : ℝ} (hT : 0 ≤ T)
    (h : ∀ᵐ s ∂(volume : Measure ℝ), s ∈ Ioc 0 T → H s = G s) :
    dysonExp H T = dysonExp G T := by
  have key : ∀ n, ∀ t ∈ Icc 0 T, dysonTerm H n t = dysonTerm G n t := by
    intro n
    induction n with
    | zero => exact fun _ _ => rfl
    | succ n ih =>
      intro t ht
      rw [dysonTerm_succ, dysonTerm_succ]
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [h] with s hs hsI
      rw [uIoc_of_le ht.1] at hsI
      rw [hs ⟨hsI.1, hsI.2.trans ht.2⟩, ih s ⟨hsI.1.le, hsI.2.trans ht.2⟩]
  exact tsum_congr fun n => key n T ⟨hT, le_rfl⟩

omit [NormOneClass A] [CompleteSpace A] in
/-- Generators equal on `[0, T)` have the same evolution over `[0, T]`. -/
theorem dysonExp_congr_Ico {H G : ℝ → A} {T : ℝ} (hT : 0 ≤ T) (h : EqOn H G (Ico 0 T)) :
    dysonExp H T = dysonExp G T := by
  refine dysonExp_congr_ae hT ?_
  have hne : ∀ᵐ s ∂(volume : Measure ℝ), s ≠ T := by simp [ae_iff, measure_singleton]
  filter_upwards [hne] with s hsT hs
  exact h ⟨hs.1.le, lt_of_le_of_ne hs.2 hsT⟩

-- The identity holds for every `T`: the hypothesis `0 ≤ T` is not used.
set_option linter.unusedVariables false in
omit [NormOneClass A] in
/-- For a time-independent generator the evolution is `e^{-i T h}`. -/
theorem dysonExp_const (h : A) {T : ℝ} (hT : 0 ≤ T) :
    dysonExp (fun _ => h) T = stepExp h T := by
  have key : ∀ n t, dysonTerm (fun _ => h) n t =
      ((n.factorial : ℂ)⁻¹ * (-(t : ℂ) * Complex.I) ^ n) • h ^ n := by
    intro n
    induction n with
    | zero => intro t; simp
    | succ n ih =>
      intro t
      have hs : ∀ s : ℝ, (-Complex.I) • (h * dysonTerm (fun _ => h) n s) =
          ((-Complex.I) ^ (n + 1) * (n.factorial : ℂ)⁻¹ * ((s ^ n : ℝ) : ℂ)) • h ^ (n + 1) := by
        intro s
        rw [ih, mul_smul_comm, smul_smul, ← pow_succ']
        congr 1
        push_cast
        ring
      rw [dysonTerm_succ]
      simp_rw [hs]
      rw [intervalIntegral.integral_smul_const, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_ofReal, integral_pow]
      congr 1
      rw [Nat.factorial_succ]
      push_cast
      field_simp
      ring
  unfold dysonExp stepExp
  rw [NormedSpace.exp_eq_tsum ℂ]
  refine tsum_congr fun n => ?_
  rw [key, smul_pow, smul_smul]

/-- **The evolution over consecutive intervals composes**, later factors to the left:
`U_H(s + t) = U_{H(s + ·)}(t) U_H(s)`. -/
theorem dysonExp_add_time {H : ℝ → A} {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hH : IntervalIntegrable H volume 0 (s + t)) :
    dysonExp H (s + t) = dysonExp (fun u => H (s + u)) t * dysonExp H s := by
  have hst : 0 ≤ s + t := add_nonneg hs ht
  have hsmem : s ∈ Icc 0 (s + t) := ⟨hs, le_add_of_nonneg_right ht⟩
  have hH' : IntervalIntegrable (fun u => H (s + u)) volume 0 t := by
    simpa using (hH.mono_set (uIcc_subset_uIcc (Icc_subset_uIcc hsmem)
      right_mem_uIcc)).comp_add_left s
  have hg : IntervalIntegrable (fun r => (-Complex.I) • (H r * dysonExp H r)) volume 0
      (s + t) := by
    refine (hH.mul_continuousOn ?_).smul (-Complex.I)
    rw [uIcc_of_le hst]
    exact continuousOn_dysonExp hH
  have hmaps : MapsTo (fun u => s + u) (Icc 0 t) (Icc 0 (s + t)) := fun u hu =>
    ⟨show 0 ≤ s + u by linarith [hu.1], show s + u ≤ s + t by linarith [hu.2]⟩
  refine eq_dysonExp_mul_of_integral_eq hH' (U := fun u => dysonExp H (s + u))
    ((continuousOn_dysonExp hH).comp (continuous_const.add continuous_id).continuousOn hmaps)
    (fun u hu => ?_) ⟨ht, le_rfl⟩
  have hsu := hmaps hu
  have hshift := intervalIntegral.integral_comp_add_left
    (fun r => (-Complex.I) • (H r * dysonExp H r)) s (a := 0) (b := u)
  simp only [add_zero] at hshift
  rw [hshift, dysonExp_eq_one_add_integral hH hsu, dysonExp_eq_one_add_integral hH hsmem,
    add_assoc, intervalIntegral.integral_add_adjacent_intervals]
  · exact hg.mono_set (uIcc_subset_uIcc left_mem_uIcc (Icc_subset_uIcc hsmem))
  · exact hg.mono_set (uIcc_subset_uIcc (Icc_subset_uIcc hsmem) (Icc_subset_uIcc hsu))

/-- **The evolution over `D` time steps is the time-ordered product of the evolutions of the
steps.** -/
theorem dysonExp_eq_tprod {H : ℝ → A} (D : ℕ) (hH : IntervalIntegrable H volume 0 D) :
    dysonExp H D = tprod (fun j : ℕ => dysonExp (fun s => H (j + s)) 1) D := by
  induction D with
  | zero => simpa using dysonExp_zero_time H
  | succ D ih =>
    have hD : IntervalIntegrable H volume 0 D := hH.mono_set (uIcc_subset_uIcc left_mem_uIcc
      (Icc_subset_uIcc ⟨Nat.cast_nonneg D, by push_cast; linarith⟩))
    rw [tprod_succ, ← ih hD, Nat.cast_succ,
      dysonExp_add_time (Nat.cast_nonneg D) zero_le_one (by simpa using hH)]

end Dyson

end NonMarkovianModel
