/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.RobustSuppression

/-!
# Lower bounds on error mitigation: `n` qubits, `L` layers, and general single-copy estimators

Complements to Gottesman's Section 18.6 (Chapter 18 of the 2026 draft, titled only).
`FTQCLean.FT.RobustSuppression` shows that probabilistic error cancellation (PEC) of `L` layers
of single-qubit depolarizing noise costs `γ ≥ λ^{-L}`, `λ = 1 - 4p/3`
(`ErrorMitigation.pec_depth_lower_bound`). Here:

**`n` qubits** (`MitigationBounds.pec_layers_lower_bound`). A layer of `n`-qubit depolarizing
noise is the independent product of `n` single-qubit depolarizing channels
(`MitigationBounds.depolLayer`). It scales the Pauli string `Z^{⊗n}` by `λ^n`
(`MitigationBounds.depolLayer_map_zString`), so `L` layers scale it by `λ^{nL}`. Any left
inverse `Ψ` of the `L` layers therefore maps `Z^{⊗n}` to `λ^{-nL} Z^{⊗n}`, its diamond norm is at
least `λ^{-nL}` (`MitigationBounds.inv_pow_le_diamondNorm`), and every quasi-probability
representation of `Ψ` by channels costs **`γ ≥ λ^{-nL}`**, with the corresponding variance bound
for the PEC estimator: the cost is exponential in the *volume* `nL` of the circuit.

**General (non-PEC) mitigation by single-copy estimators**
(`MitigationBounds.inv_le_of_unbiased`, `MitigationBounds.variance_add_ge_of_unbiased`). Let a
noise map `𝒩` (positive and trace-preserving) scale a traceless Hermitian involution `P` by
`μ > 0`. Consider any estimator that measures a POVM `{E_ω}` on one copy of the noisy state
`𝒩(ρ)` and outputs a real number `f(ω)`, and that is unbiased for `⟨P⟩`: its mean is
`tr(P ρ)` for every state `ρ`. This covers PEC, zero-noise extrapolation with a fixed schedule
folded into a single measurement, and every post-processing of a single measurement record.
Testing it on the two states `ρ± = (1 ± P)/d`, whose noisy images are `μ`-close in total
variation, gives

* the **range** of the estimator is at least `1/μ`: `max |f| ≥ μ⁻¹`;
* the **variances** on the two test states add up to at least `2/μ - 2`, so one of them is at
  least `μ⁻¹ - 1`, and estimating `⟨P⟩` to accuracy `ε` by averaging needs about
  `(μ⁻¹ - 1)/ε²` samples.

For `L` layers of `n`-qubit depolarizing noise and `P = Z^{⊗n}`, `μ = λ^{nL}`
(`MitigationBounds.depolLayers_estimator_bounds`): **every unbiased single-copy mitigation
strategy has range at least `λ^{-nL}` and worst-case variance at least `λ^{-nL} - 1`.** The range
bound is attained for one qubit by measuring `Z` and rescaling by `λ⁻¹`
(`MitigationBounds.rescaled_estimator_unbiased`).

## Restrictions

The estimators measure one noisy copy at a time (any number of samples may be averaged); joint
measurements on several copies (as in virtual distillation) are not covered by the variance
bound. The noise is depolarizing in the `n`-qubit specialisation; the general theorems need only
the eigen-relation `𝒩 P = μ P`.

## References

* K. Temme, S. Bravyi, J. M. Gambetta, *Error mitigation for short-depth quantum circuits*,
  Phys. Rev. Lett. 119, 180509 (2017).
* R. Takagi, S. Endo, S. Minagawa, M. Gu, *Fundamental limits of quantum error mitigation*,
  npj Quantum Inf. 8, 114 (2022); R. Takagi, H. Tajima, M. Gu, *Universal sampling lower bounds
  for quantum error mitigation*, Phys. Rev. Lett. 131, 210601 (2023).
* D. Gottesman, *Surviving as a Quantum Computer in a Classical World*, Section 18.6 (draft of
  2026, titled only).
-/

open Matrix ErrorMitigation IndependentNoise
open scoped ComplexOrder

namespace MitigationBounds

/-! ### Two real inequalities -/

section Real

variable {Ω : Type} [Fintype Ω]

/-- **The range bound**: if `∑ f (qp - qm) = 2`, `∑ |qp - qm| ≤ 2 μ` and `|f| ≤ b`, then
`1 ≤ μ b`. -/
theorem one_le_mul_of_sum {qp qm f : Ω → ℝ} {μ b : ℝ} (hTV : ∑ ω, |qp ω - qm ω| ≤ 2 * μ)
    (hdiff : ∑ ω, f ω * (qp ω - qm ω) = 2) (hb : ∀ ω, |f ω| ≤ b) : 1 ≤ μ * b := by
  have h1 : ∑ ω, f ω * (qp ω - qm ω) ≤ ∑ ω, b * |qp ω - qm ω| := by
    refine Finset.sum_le_sum fun ω _ => ?_
    calc f ω * (qp ω - qm ω) ≤ |f ω * (qp ω - qm ω)| := le_abs_self _
      _ = |f ω| * |qp ω - qm ω| := abs_mul _ _
      _ ≤ b * |qp ω - qm ω| := mul_le_mul_of_nonneg_right (hb ω) (abs_nonneg _)
  rw [← Finset.mul_sum] at h1
  have hS : 0 ≤ ∑ ω, |qp ω - qm ω| := Finset.sum_nonneg fun ω _ => abs_nonneg _
  rcases le_or_gt 0 b with hb0 | hb0
  · nlinarith
  · nlinarith

/-- The variance of `f` under the weights `q`. -/
noncomputable def var (q f : Ω → ℝ) : ℝ :=
  ∑ ω, q ω * (f ω - ∑ ω', q ω' * f ω') ^ 2

theorem var_nonneg {q : Ω → ℝ} (hq : ∀ ω, 0 ≤ q ω) (f : Ω → ℝ) : 0 ≤ var q f :=
  Finset.sum_nonneg fun ω _ => mul_nonneg (hq ω) (sq_nonneg _)

/-- `∑ q (f - c)² = var + (m - c)²` for a probability vector `q` with mean `m`. -/
theorem sum_mul_sub_sq {q f : Ω → ℝ} (hq1 : ∑ ω, q ω = 1) (c : ℝ) :
    ∑ ω, q ω * (f ω - c) ^ 2 = var q f + (∑ ω, q ω * f ω - c) ^ 2 := by
  set m := ∑ ω, q ω * f ω
  have e : ∀ ω, q ω * (f ω - c) ^ 2 =
      q ω * (f ω - m) ^ 2 + 2 * (m - c) * (q ω * f ω) - 2 * (m - c) * m * q ω +
        (m - c) ^ 2 * q ω := fun ω => by ring
  rw [Finset.sum_congr rfl fun ω _ => e ω]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hq1, var]
  ring

/-- **The variance bound**: for probability vectors `qp, qm` with total variation
`∑ |qp - qm| ≤ 2 μ` and `∑ f (qp - qm) = 2`, the variances add up to at least `2/μ - 2`. -/
theorem var_add_ge {qp qm f : Ω → ℝ} (hqp : ∀ ω, 0 ≤ qp ω) (hqm : ∀ ω, 0 ≤ qm ω)
    (h1p : ∑ ω, qp ω = 1) (h1m : ∑ ω, qm ω = 1) {μ : ℝ} (hμ : 0 < μ)
    (hTV : ∑ ω, |qp ω - qm ω| ≤ 2 * μ) (hdiff : ∑ ω, f ω * (qp ω - qm ω) = 2) :
    2 / μ - 2 ≤ var qp f + var qm f := by
  set mp := ∑ ω, qp ω * f ω
  set mm := ∑ ω, qm ω * f ω
  have hm : mp - mm = 2 := by
    rw [← hdiff]
    simp only [mp, mm, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun ω _ => by ring
  set c := (mp + mm) / 2
  have hAp := sum_mul_sub_sq (f := f) h1p c
  have hAm := sum_mul_sub_sq (f := f) h1m c
  set A := var qp f + var qm f + 2
  have hA : ∑ ω, (f ω - c) ^ 2 * (qp ω + qm ω) = A := by
    have e : ∀ ω, (f ω - c) ^ 2 * (qp ω + qm ω) =
        qp ω * (f ω - c) ^ 2 + qm ω * (f ω - c) ^ 2 := fun ω => by ring
    rw [Finset.sum_congr rfl fun ω _ => e ω, Finset.sum_add_distrib, hAp, hAm]
    have hp : mp - c = 1 := by simp only [c]; linarith
    have hm : mm - c = -1 := by simp only [c]; linarith
    simp only [A]
    rw [hp, hm]
    ring
  have hApos : 2 ≤ A := by
    have := var_nonneg hqp f
    have := var_nonneg hqm f
    simp only [A]
    linarith
  have hcross : ∑ ω, (f ω - c) * (qp ω - qm ω) = 2 := by
    have e : ∀ ω, (f ω - c) * (qp ω - qm ω) = f ω * (qp ω - qm ω) - c * qp ω + c * qm ω :=
      fun ω => by ring
    rw [Finset.sum_congr rfl fun ω _ => e ω, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      hdiff, ← Finset.mul_sum, ← Finset.mul_sum, h1p, h1m]
    ring
  have hpt : ∀ ω, (f ω - c) * (qp ω - qm ω) ≤
      (f ω - c) ^ 2 * (qp ω + qm ω) / A + A / 4 * |qp ω - qm ω| := by
    intro ω
    set x := f ω - c
    set w := |qp ω - qm ω|
    have hw : w ≤ qp ω + qm ω := by
      simp only [w]
      rw [abs_le]
      constructor <;> linarith [hqp ω, hqm ω]
    have hw0 : 0 ≤ w := abs_nonneg _
    have hApos' : 0 < A := by linarith
    have h1 : x * (qp ω - qm ω) ≤ |x| * w := by
      rw [← abs_mul]
      exact le_abs_self _
    have h2 : |x| ≤ x ^ 2 / A + A / 4 := by
      rw [div_add_div _ _ hApos'.ne' (by norm_num), le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg (2 * |x| - A), sq_abs x]
    have h3 : x ^ 2 / A * w ≤ x ^ 2 / A * (qp ω + qm ω) :=
      mul_le_mul_of_nonneg_left hw (by positivity)
    calc x * (qp ω - qm ω) ≤ |x| * w := h1
      _ ≤ (x ^ 2 / A + A / 4) * w := mul_le_mul_of_nonneg_right h2 hw0
      _ = x ^ 2 / A * w + A / 4 * w := by ring
      _ ≤ x ^ 2 / A * (qp ω + qm ω) + A / 4 * w := by linarith
      _ = x ^ 2 * (qp ω + qm ω) / A + A / 4 * w := by ring
  have hsum := Finset.sum_le_sum fun ω (_ : ω ∈ Finset.univ) => hpt ω
  rw [hcross, Finset.sum_add_distrib, ← Finset.sum_div, hA, ← Finset.mul_sum,
    div_self (by linarith)] at hsum
  have hAμ : 2 ≤ A * μ := by nlinarith
  rw [div_sub' (by positivity), div_le_iff₀ hμ]
  simp only [A] at hAμ
  linarith

end Real

/-! ### Single-copy estimators -/

section Estimator

variable {n Ω : Type} [Fintype n] [DecidableEq n] [Fintype Ω]

/-- For an involution `P` and `s² = 1`, `(1 + s P)/2` is idempotent. -/
theorem half_one_add_smul_mul_self {P : Matrix n n ℂ} (hPP : P * P = 1) {s : ℂ} (hs : s * s = 1) :
    ((1 / 2 : ℂ) • (1 + s • P)) * ((1 / 2 : ℂ) • (1 + s • P)) = (1 / 2 : ℂ) • (1 + s • P) := by
  have hsq : (s • P) * (s • P) = 1 := by rw [smul_mul_smul_comm, hs, hPP, one_smul]
  have key : (1 + s • P) * (1 + s • P) = (2 : ℂ) • (1 + s • P) := by
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, hsq, Matrix.one_mul, Matrix.one_mul,
      Matrix.mul_one]
    module
  rw [Matrix.smul_mul, Matrix.mul_smul, key, smul_smul, smul_smul]
  norm_num

/-- For a positive semidefinite `E` and a Hermitian involution `P`, `|tr(E P)| ≤ tr E` (real
parts): `P` is the difference of the complementary projections `(1 ± P)/2`. -/
theorem abs_re_trace_mul_le {E P : Matrix n n ℂ} (hE : E.PosSemidef) (hP : Pᴴ = P)
    (hPP : P * P = 1) : |(E * P).trace.re| ≤ E.trace.re := by
  have hproj : ∀ s : ℂ, s * s = 1 → star s = s →
      0 ≤ (E * ((1 / 2 : ℂ) • (1 + s • P))).trace.re := by
    intro s hs hss
    set Q : Matrix n n ℂ := (1 / 2 : ℂ) • (1 + s • P)
    have hQh : Qᴴ = Q := by
      simp only [Q, conjTranspose_smul, conjTranspose_add, conjTranspose_one, hP, hss]
      congr 1
      simp
    have hQQ : Qᴴ * Q = Q := by
      rw [hQh]
      exact half_one_add_smul_mul_self hPP hs
    have hpsd : (Q * E * Qᴴ).PosSemidef := hE.mul_mul_conjTranspose_same Q
    have htr : (E * Q).trace = (Q * E * Qᴴ).trace := by
      symm
      rw [Matrix.trace_mul_cycle, hQQ, Matrix.trace_mul_comm]
    rw [htr]
    exact (Complex.nonneg_iff.1 hpsd.trace_nonneg).1
  have hp := hproj 1 (by norm_num) (by simp)
  have hm := hproj (-1) (by norm_num) (by simp)
  have hsplit : (E * P).trace.re =
      (E * ((1 / 2 : ℂ) • (1 + (1 : ℂ) • P))).trace.re -
        (E * ((1 / 2 : ℂ) • (1 + (-1 : ℂ) • P))).trace.re := by
    simp only [Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one, one_smul, neg_one_smul,
      Matrix.mul_neg, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_neg, smul_eq_mul,
      Complex.mul_re, Complex.add_re, Complex.neg_re, Complex.add_im, Complex.neg_im]
    norm_num
    ring
  have hsum : E.trace.re =
      (E * ((1 / 2 : ℂ) • (1 + (1 : ℂ) • P))).trace.re +
        (E * ((1 / 2 : ℂ) • (1 + (-1 : ℂ) • P))).trace.re := by
    simp only [Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one, one_smul, neg_one_smul,
      Matrix.mul_neg, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_neg, smul_eq_mul,
      Complex.mul_re, Complex.add_re, Complex.neg_re, Complex.add_im, Complex.neg_im]
    norm_num
    ring
  rw [abs_le]
  constructor <;> linarith

/-- The two test states `ρ± = (1 ± P)/d`. -/
noncomputable def testState (P : Matrix n n ℂ) (s : ℝ) : Matrix n n ℂ :=
  ((Fintype.card n : ℂ)⁻¹) • (1 + (s : ℂ) • P)

theorem trace_testState [Nonempty n] {P : Matrix n n ℂ} (htrP : P.trace = 0) (s : ℝ) :
    (testState P s).trace = 1 := by
  have hd : (Fintype.card n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [testState, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_smul, htrP, Matrix.trace_one,
    smul_zero, add_zero, smul_eq_mul, inv_mul_cancel₀ hd]

theorem posSemidef_testState {P : Matrix n n ℂ} (hP : Pᴴ = P) (hPP : P * P = 1) {s : ℝ}
    (hs : s * s = 1) : (testState P s).PosSemidef := by
  set Q : Matrix n n ℂ := (1 / 2 : ℂ) • (1 + (s : ℂ) • P)
  have hQh : Qᴴ = Q := by
    simp [Q, conjTranspose_smul, hP]
  have hQQ : Qᴴ * Q = Q := by
    rw [hQh]
    exact half_one_add_smul_mul_self hPP (by exact_mod_cast hs)
  have h : testState P s = (((2 : ℝ) / Fintype.card n : ℝ) : ℂ) • (Qᴴ * Q) := by
    rw [hQQ]
    simp only [testState, Q, smul_smul]
    congr 1
    push_cast
    ring
  rw [h]
  exact (posSemidef_conjTranspose_mul_self Q).smul (Complex.zero_le_real.mpr (by positivity))

theorem testState_sub (P : Matrix n n ℂ) :
    testState P 1 - testState P (-1) = (((2 / (Fintype.card n : ℝ)) : ℝ) : ℂ) • P := by
  simp only [testState, ← smul_sub]
  rw [show (1 : Matrix n n ℂ) + ((1 : ℝ) : ℂ) • P - (1 + ((-1 : ℝ) : ℂ) • P) =
    (2 : ℂ) • P by push_cast; module, smul_smul]
  congr 1
  push_cast
  ring

/-- The probability of the outcome `ω` when the POVM `E` is measured on `𝒩(ρ)`. -/
noncomputable def outcomeProb (𝒩 : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) (E : Ω → Matrix n n ℂ)
    (ρ : Matrix n n ℂ) (ω : Ω) : ℝ :=
  (E ω * 𝒩 ρ).trace.re

/-- The data common to the two bounds: on the test states the outcome distributions are
`μ`-close in total variation, and an unbiased estimator separates their means by `2`. -/
theorem testStates_facts [Nonempty n] {𝒩 : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ}
    {P : Matrix n n ℂ} (hP : Pᴴ = P) (hPP : P * P = 1) (htrP : P.trace = 0) {μ : ℝ}
    (hμ : 0 < μ) (h𝒩P : 𝒩 P = (μ : ℂ) • P) {E : Ω → Matrix n n ℂ}
    (hE : ∀ ω, (E ω).PosSemidef) (hE1 : ∑ ω, E ω = 1) {f : Ω → ℝ}
    (hunb : ∀ ρ : Matrix n n ℂ, ρ.PosSemidef → ρ.trace = 1 →
      ∑ ω, f ω * outcomeProb 𝒩 E ρ ω = (P * ρ).trace.re) :
    ∑ ω, |outcomeProb 𝒩 E (testState P 1) ω - outcomeProb 𝒩 E (testState P (-1)) ω| ≤
        2 * μ ∧
      ∑ ω, f ω * (outcomeProb 𝒩 E (testState P 1) ω -
        outcomeProb 𝒩 E (testState P (-1)) ω) = 2 := by
  set d : ℝ := (Fintype.card n : ℝ)
  have hd : 0 < d := by simp only [d]; exact_mod_cast Fintype.card_pos
  have hdiff : ∀ ω, outcomeProb 𝒩 E (testState P 1) ω - outcomeProb 𝒩 E (testState P (-1)) ω =
      2 * μ / d * (E ω * P).trace.re := by
    intro ω
    have hρ : testState P 1 - testState P (-1) = (((2 / d : ℝ)) : ℂ) • P := testState_sub P
    simp only [outcomeProb, ← Complex.sub_re, ← Matrix.trace_sub, ← Matrix.mul_sub, ← map_sub,
      hρ, map_smul, h𝒩P, smul_smul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    rw [← Complex.ofReal_mul, Complex.re_ofReal_mul]
    ring
  have htrE : ∑ ω, (E ω).trace.re = d := by
    rw [← Complex.re_sum, ← Matrix.trace_sum, hE1, Matrix.trace_one]
    simp [d]
  refine ⟨?_, ?_⟩
  · calc ∑ ω, |outcomeProb 𝒩 E (testState P 1) ω - outcomeProb 𝒩 E (testState P (-1)) ω|
        = ∑ ω, 2 * μ / d * |(E ω * P).trace.re| := by
          refine Finset.sum_congr rfl fun ω _ => ?_
          rw [hdiff, abs_mul, abs_of_pos (by positivity)]
      _ ≤ ∑ ω, 2 * μ / d * (E ω).trace.re :=
          Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left
            (abs_re_trace_mul_le (hE ω) hP hPP) (by positivity)
      _ = 2 * μ := by rw [← Finset.mul_sum, htrE]; field_simp
  · have hp := hunb _ (posSemidef_testState hP hPP (by norm_num)) (trace_testState htrP 1)
    have hm := hunb _ (posSemidef_testState hP hPP (by norm_num)) (trace_testState htrP (-1))
    have hsub : ∑ ω, f ω * (outcomeProb 𝒩 E (testState P 1) ω -
        outcomeProb 𝒩 E (testState P (-1)) ω) =
        (P * testState P 1).trace.re - (P * testState P (-1)).trace.re := by
      rw [← hp, ← hm, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun ω _ => by ring
    rw [hsub, ← Complex.sub_re, ← Matrix.trace_sub, ← Matrix.mul_sub, testState_sub,
      Matrix.mul_smul, hPP, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul,
      ← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re]
    field_simp

/-- **The range of every unbiased single-copy estimator is at least `1/μ`.** Let the noise `𝒩`
scale a traceless Hermitian involution `P` by `μ > 0`, and let an estimator measure the POVM
`E` on one copy of `𝒩(ρ)` and output `f(ω)`, with mean `tr(P ρ)` for every state `ρ`. If
`|f| ≤ b` then `μ⁻¹ ≤ b`. -/
theorem inv_le_of_unbiased [Nonempty n] {𝒩 : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ}
    {P : Matrix n n ℂ} (hP : Pᴴ = P) (hPP : P * P = 1) (htrP : P.trace = 0) {μ : ℝ}
    (hμ : 0 < μ) (h𝒩P : 𝒩 P = (μ : ℂ) • P) {E : Ω → Matrix n n ℂ}
    (hE : ∀ ω, (E ω).PosSemidef) (hE1 : ∑ ω, E ω = 1) {f : Ω → ℝ}
    (hunb : ∀ ρ : Matrix n n ℂ, ρ.PosSemidef → ρ.trace = 1 →
      ∑ ω, f ω * outcomeProb 𝒩 E ρ ω = (P * ρ).trace.re)
    {b : ℝ} (hb : ∀ ω, |f ω| ≤ b) : μ⁻¹ ≤ b := by
  obtain ⟨hTV, hdiff⟩ := testStates_facts hP hPP htrP hμ h𝒩P hE hE1 hunb
  have h := one_le_mul_of_sum hTV hdiff hb
  rw [inv_le_iff_one_le_mul₀ hμ, mul_comm]
  exact h

/-- **The variance of every unbiased single-copy estimator**: under the hypotheses of
`inv_le_of_unbiased`, with `𝒩` positive and trace-preserving, the variances of the estimator on
the two test states `(1 ± P)/d` add up to at least `2/μ - 2`; one of them is at least
`μ⁻¹ - 1`. -/
theorem variance_add_ge_of_unbiased [Nonempty n] {𝒩 : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ}
    (h𝒩pos : ∀ ρ, ρ.PosSemidef → (𝒩 ρ).PosSemidef) (h𝒩tr : ∀ ρ, (𝒩 ρ).trace = ρ.trace)
    {P : Matrix n n ℂ} (hP : Pᴴ = P) (hPP : P * P = 1) (htrP : P.trace = 0) {μ : ℝ}
    (hμ : 0 < μ) (h𝒩P : 𝒩 P = (μ : ℂ) • P) {E : Ω → Matrix n n ℂ}
    (hE : ∀ ω, (E ω).PosSemidef) (hE1 : ∑ ω, E ω = 1) {f : Ω → ℝ}
    (hunb : ∀ ρ : Matrix n n ℂ, ρ.PosSemidef → ρ.trace = 1 →
      ∑ ω, f ω * outcomeProb 𝒩 E ρ ω = (P * ρ).trace.re) :
    2 / μ - 2 ≤ var (outcomeProb 𝒩 E (testState P 1)) f +
      var (outcomeProb 𝒩 E (testState P (-1))) f := by
  obtain ⟨hTV, hdiff⟩ := testStates_facts hP hPP htrP hμ h𝒩P hE hE1 hunb
  have hnn : ∀ s : ℝ, s * s = 1 → ∀ ω, 0 ≤ outcomeProb 𝒩 E (testState P s) ω := by
    intro s hs ω
    have hpsd := h𝒩pos _ (posSemidef_testState hP hPP hs)
    exact (Complex.nonneg_iff.1 ((hE ω).trace_mul_nonneg hpsd)).1
  have hone : ∀ s : ℝ, ∑ ω, outcomeProb 𝒩 E (testState P s) ω = 1 := by
    intro s
    simp only [outcomeProb]
    rw [← Complex.re_sum, ← Matrix.trace_sum, ← Finset.sum_mul, hE1, Matrix.one_mul, h𝒩tr,
      trace_testState htrP s, Complex.one_re]
  have h := var_add_ge (f := f) (hnn 1 (by norm_num)) (hnn (-1) (by norm_num)) (hone 1)
    (hone (-1)) hμ hTV hdiff
  exact h

end Estimator

/-! ### `n` qubits and `L` layers of depolarizing noise -/

section Layers

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **A layer of depolarizing noise** of strength `p` on every qubit of the register: the
independent product of the single-qubit depolarizing channels. -/
noncomputable def depolLayer (p : ℝ) : KrausFamily (ι → ZMod 2) (ι → ZMod 2) :=
  ManyBody.prodFamily fun _ : ι => depolarizingChannel p

theorem isTP_depolLayer {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) : (depolLayer (ι := ι) p).IsTP :=
  KrausFamily.IsTP.prodFamily fun _ => isTP_depolarizingChannel hp hp1

/-- The Pauli string `Z^{⊗n}`. -/
noncomputable def zString : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ :=
  piKronecker fun _ : ι => pauliZ

omit [DecidableEq ι] in
theorem zString_conjTranspose : (zString (ι := ι))ᴴ = zString := by
  rw [zString, conjTranspose_piKronecker]
  simp [pauliZ_conjTranspose]

theorem zString_mul_self : zString (ι := ι) * zString = 1 := by
  rw [zString, piKronecker_mul]
  simp [pauliZ_mul_self, piKronecker_one]

theorem trace_zString [Nonempty ι] : (zString (ι := ι)).trace = 0 := by
  rw [zString, trace_piKronecker]
  exact Finset.prod_eq_zero (Finset.mem_univ (Classical.arbitrary ι)) trace_pauliZ

omit [DecidableEq ι] in
theorem zString_ne_zero : zString (ι := ι) ≠ 0 := by
  classical
  intro h
  have h1 := zString_mul_self (ι := ι)
  rw [h, zero_mul] at h1
  exact zero_ne_one h1

/-- **One layer scales `Z^{⊗n}` by `λ^n`**, `λ = 1 - 4p/3`. -/
theorem depolLayer_map_zString {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    (depolLayer p).map (zString (ι := ι)) = ((depolLam p : ℂ) ^ Fintype.card ι) • zString := by
  have h1 : (depolarizingChannel p).map pauliZ = (depolLam p : ℂ) • pauliZ := by
    rw [map_depolarizingChannel_eq hp hp1, trace_pauliZ]
    simp
  rw [zString, depolLayer, ManyBody.map_prodFamily_piKronecker]
  simp only [h1]
  rw [HermitianErrorBasis.piKron_smul', Finset.prod_const, Finset.card_univ]

/-- **`L` layers scale `Z^{⊗n}` by `λ^{nL}`.** -/
theorem depolLayers_map_zString {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (L : ℕ) :
    ((depolLayer p).map ^ L) (zString (ι := ι)) =
      ((depolLam p : ℂ) ^ (Fintype.card ι * L)) • zString := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [pow_succ, Module.End.mul_apply, depolLayer_map_zString hp hp1, map_smul, ih, smul_smul,
      ← pow_add]
    congr 2
    ring

/-- The `L` layers are positive and trace-preserving. -/
theorem depolLayers_posSemidef (p : ℝ) (L : ℕ)
    {ρ : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ} (hρ : ρ.PosSemidef) :
    (((depolLayer p).map ^ L) ρ).PosSemidef := by
  induction L with
  | zero => simpa using hρ
  | succ L ih =>
    rw [pow_succ', Module.End.mul_apply, KrausFamily.map_apply]
    exact posSemidef_sum _ fun i _ => ih.mul_mul_conjTranspose_same _

theorem trace_depolLayers {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (L : ℕ)
    (ρ : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) :
    (((depolLayer p).map ^ L) ρ).trace = ρ.trace := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [pow_succ', Module.End.mul_apply, KrausFamily.trace_map (isTP_depolLayer hp hp1), ih]

/-- **The diamond norm of the inverse of `L` layers of `n`-qubit depolarizing noise is at least
`λ^{-nL}`**: every left inverse `Ψ` maps `Z^{⊗n}` to `λ^{-nL} Z^{⊗n}`. -/
theorem inv_pow_le_diamondNorm {p : ℝ} (hp : 0 ≤ p) (hp34 : p < 3 / 4) (L : ℕ)
    {Ψ : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ →ₗ[ℂ] Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ}
    (hΨ : ∀ ρ, Ψ (((depolLayer p).map ^ L) ρ) = ρ) :
    (1 - 4 * p / 3)⁻¹ ^ (Fintype.card ι * L) ≤ diamondNorm Ψ := by
  have hlam : 0 < depolLam p := by rw [depolLam]; linarith
  set μ := depolLam p ^ (Fintype.card ι * L) with hμdef
  have hμ : 0 < μ := pow_pos hlam _
  have hZ : Ψ zString = ((μ⁻¹ : ℝ) : ℂ) • zString := by
    have h := hΨ zString
    rw [depolLayers_map_zString hp (by linarith), map_smul] at h
    conv_rhs => rw [← h]
    rw [smul_smul, ← Complex.ofReal_pow, ← hμdef, ← Complex.ofReal_mul, inv_mul_cancel₀ hμ.ne',
      Complex.ofReal_one, one_smul]
  have hnorm := rectangularTraceNorm_map_le Ψ zString
  rw [hZ, rectangularTraceNorm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    at hnorm
  have hpos : 0 < rectangularTraceNorm (zString (ι := ι)) :=
    lt_of_le_of_ne (rectangularTraceNorm_nonneg _)
      (fun h => zString_ne_zero ((rectangularTraceNorm_eq_zero_iff _).1 h.symm))
  have h1 : μ⁻¹ ≤ diamondNorm Ψ := le_of_mul_le_mul_right hnorm hpos
  rw [hμdef, ← inv_pow, depolLam] at h1
  exact h1

/-- **PEC of `L` layers of `n`-qubit depolarizing noise costs `γ ≥ λ^{-nL}`**
(Temme–Bravyi–Gambetta; Takagi–Endo–Minagawa–Gu), exponential in the volume `nL` of the circuit:
every quasi-probability representation by channels of a left inverse `Ψ` of the `L` layers has
`γ ≥ (1 - 4p/3)^{-nL}`, and with outcomes `±1` the mean of `N` samples has variance at least
`((1 - 4p/3)^{-2nL} - t²)/N`. -/
theorem pec_layers_lower_bound [Nonempty ι] {p : ℝ} (hp : 0 ≤ p) (hp34 : p < 3 / 4) (L : ℕ)
    {Ψ : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ →ₗ[ℂ] Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ}
    (hΨ : ∀ ρ, Ψ (((depolLayer p).map ^ L) ρ) = ρ) {κ Ω : Type} [Fintype κ] [Fintype Ω]
    {N : κ → KrausFamily (ι → ZMod 2) (ι → ZMod 2)} {c : κ → ℝ} (h : IsQuasiProbRep Ψ N c)
    (hN : ∀ i, (N i).IsTP) (hγ : 0 < gamma c) {q : κ → Ω → ℝ} (hq1 : ∀ i, ∑ ω, q i ω = 1)
    {f : Ω → ℝ} (hf : ∀ ω, f ω ^ 2 = 1) {Ns : ℕ} (hNs : 0 < Ns) :
    (1 - 4 * p / 3)⁻¹ ^ (Fintype.card ι * L) ≤ gamma c ∧
      ((1 - 4 * p / 3)⁻¹ ^ (2 * (Fintype.card ι * L)) - (∑ i, c i * mean (q i) f) ^ 2) / Ns ≤
        variance (prodWeight (pecWeight c q) Ns) (sampleMean (pecEstimator c f) Ns) := by
  have h1 := inv_pow_le_diamondNorm hp hp34 L hΨ
  have h0 : 0 ≤ (1 - 4 * p / 3)⁻¹ ^ (Fintype.card ι * L) := by
    have : 0 < 1 - 4 * p / 3 := by linarith
    positivity
  refine ⟨h1.trans (diamondNorm_le_gamma h hN), ?_⟩
  refine le_trans ?_ (variance_sampleMean_pec_ge h hN hγ hq1 hf hNs)
  have hNs' : (0 : ℝ) < Ns := by exact_mod_cast hNs
  refine div_le_div_of_nonneg_right ?_ hNs'.le
  have h2 : (1 - 4 * p / 3)⁻¹ ^ (2 * (Fintype.card ι * L)) ≤ diamondNorm Ψ ^ 2 := by
    rw [pow_mul']
    exact pow_le_pow_left₀ h0 h1 2
  linarith

/-- **Every unbiased single-copy mitigation of `L` layers of `n`-qubit depolarizing noise has
range at least `λ^{-nL}` and worst-case variance at least `λ^{-nL} - 1`**, `λ = 1 - 4p/3`. The
estimator measures a POVM `E` on one copy of the noisy state and outputs `f(ω)`, with mean
`tr(Z^{⊗n} ρ)` for every state `ρ`; the variances are those on the test states
`(1 ± Z^{⊗n})/2^n`. -/
theorem depolLayers_estimator_bounds [Nonempty ι] {p : ℝ} (hp : 0 ≤ p) (hp34 : p < 3 / 4)
    (L : ℕ) {Ω : Type} [Fintype Ω] {E : Ω → Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ}
    (hE : ∀ ω, (E ω).PosSemidef) (hE1 : ∑ ω, E ω = 1) {f : Ω → ℝ}
    (hunb : ∀ ρ : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ, ρ.PosSemidef → ρ.trace = 1 →
      ∑ ω, f ω * outcomeProb ((depolLayer p).map ^ L) E ρ ω = (zString * ρ).trace.re) :
    (∀ b, (∀ ω, |f ω| ≤ b) → (1 - 4 * p / 3)⁻¹ ^ (Fintype.card ι * L) ≤ b) ∧
      2 * (1 - 4 * p / 3)⁻¹ ^ (Fintype.card ι * L) - 2 ≤
        var (outcomeProb ((depolLayer p).map ^ L) E (testState zString 1)) f +
          var (outcomeProb ((depolLayer p).map ^ L) E (testState zString (-1))) f := by
  have hlam : 0 < depolLam p := by rw [depolLam]; linarith
  have hμ : 0 < depolLam p ^ (Fintype.card ι * L) := pow_pos hlam _
  have hN : ((depolLayer p).map ^ L) (zString (ι := ι)) =
      ((depolLam p ^ (Fintype.card ι * L) : ℝ) : ℂ) • zString := by
    rw [depolLayers_map_zString hp (by linarith), Complex.ofReal_pow]
  have he : (1 - 4 * p / 3)⁻¹ ^ (Fintype.card ι * L) = (depolLam p ^ (Fintype.card ι * L))⁻¹ := by
    rw [inv_pow, depolLam]
  refine ⟨fun b hb => ?_, ?_⟩
  · rw [he]
    exact inv_le_of_unbiased zString_conjTranspose zString_mul_self trace_zString hμ hN hE hE1
      hunb hb
  · have h := variance_add_ge_of_unbiased (fun ρ hρ => depolLayers_posSemidef p L hρ)
      (trace_depolLayers hp (by linarith) L) zString_conjTranspose zString_mul_self trace_zString
      hμ hN hE hE1 hunb
    rw [he]
    rwa [div_eq_mul_inv] at h

end Layers

/-! ### The range bound is attained -/

section Tight

theorem sum_bit {M : Type*} [AddCommMonoid M] (f : ZMod 2 → M) : ∑ c, f c = f 0 + f 1 :=
  Fin.sum_univ_two f

/-- The projector `|c⟩⟨c|` of one qubit. -/
noncomputable def zProj (c : ZMod 2) : Matrix (ZMod 2) (ZMod 2) ℂ := Matrix.single c c 1

/-- **Measuring `Z` and rescaling by `λ⁻¹` is an unbiased estimator of `⟨Z⟩` under depolarizing
noise**, with range exactly `λ⁻¹`: the range bound `inv_le_of_unbiased` is attained for one
qubit and one layer. -/
theorem rescaled_estimator_unbiased {p : ℝ} (hp : 0 ≤ p) (hp34 : p < 3 / 4)
    (ρ : Matrix (ZMod 2) (ZMod 2) ℂ) :
    ∑ c, (if c = 0 then (depolLam p)⁻¹ else -(depolLam p)⁻¹) *
        outcomeProb (depolarizingChannel p).map zProj ρ c = (pauliZ * ρ).trace.re := by
  have hlam : depolLam p ≠ 0 := by rw [depolLam]; linarith
  have h01 : (1 : ZMod 2) ≠ 0 := by decide
  simp only [outcomeProb, zProj, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, sum_bit,
    map_depolarizingChannel_eq hp (by linarith)]
  simp [h01, pauliZ, Complex.mul_re]
  field_simp
  ring

end Tight

end MitigationBounds
