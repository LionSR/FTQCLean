/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/
import FTQCLean.Quantum.Code.CoherentInfo
import QICLean.Entropy.Relative.ResolventIntegral
import QICLean.Analysis.FunctionalCalculus.TraceCFC

/-!
# Entropy as the integral of a trace of an inverse

The reference operator in the scalar formula of Jenčová and Ruskai
(arXiv:0903.2895, Section 2.1) is set equal to the identity.
An explicit treatment of the zero eigenvalues avoids regularizing a state.

The logarithms in this development are natural, as in QICLean.
-/

open Matrix MeasureTheory Set
open scoped MatrixOrder ComplexOrder

namespace Reliability.Entropy

noncomputable section

private theorem scalar_integral {x : ℝ} (hx : 0 ≤ x) :
    IntegrableOn (relativeEntropyScalar x 1) (Ioi 0) ∧
    ∫ t : ℝ in Ioi 0, relativeEntropyScalar x 1 t = -Real.negMulLog x := by
  rcases hx.eq_or_lt with h | h
  · subst x
    have hz : EqOn (relativeEntropyScalar 0 1) (fun _ ↦ 0) (Ioi 0) := by
      intro t ht
      have ht' : 0 < t := ht
      simp [relativeEntropyScalar, ht'.ne']
    rw [integrableOn_congr_fun hz measurableSet_Ioi, setIntegral_congr_fun measurableSet_Ioi hz]
    simp
  · refine ⟨relativeEntropyScalar_integrableOn h one_pos, ?_⟩
    rw [integral_relativeEntropyScalar h one_pos, Real.negMulLog_eq_neg]
    simp

private theorem scalar_formula {x t : ℝ} (hx : 0 ≤ x) (ht : 0 < t) :
    relativeEntropyScalar x 1 t = x / (1 + t) - 1 + t * (x + t)⁻¹ := by
  simp only [relativeEntropyScalar, mul_one, one_pow]
  have ha : x + t ≠ 0 := by positivity
  have hb : 1 + t ≠ 0 := by positivity
  field_simp
  ring

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The integrable combination of the trace of the resolvent and its two subtractions. -/
def integrand (A : Matrix ι ι ℂ) (t : ℝ) : ℝ :=
  A.trace.re / (1 + t) - Fintype.card ι + t * ((A + t • (1 : Matrix ι ι ℂ))⁻¹).trace.re

private theorem inverse_trace {A : Matrix ι ι ℂ} (ha : A.PosSemidef) {t : ℝ} (ht : 0 < t) :
    ((A + t • (1 : Matrix ι ι ℂ))⁻¹).trace.re =
      ∑ i, (ha.isHermitian.eigenvalues i + t)⁻¹ := by
  have h : ∀ x ∈ spectrum ℝ A, id x + t ≠ 0 := by
    intro x hx
    have hx' : 0 ≤ x := spectrum_nonneg_of_nonneg ha.nonneg hx
    exact (add_pos_of_nonneg_of_pos hx' ht).ne'
  have he := ha.isHermitian.re_trace_cfc (fun x ↦ (id x + t)⁻¹)
  have hA := ha.isHermitian
  rw [cfc_inv (fun x ↦ id x + t) A h, cfc_add A id (fun _ ↦ t), cfc_id ℝ A,
    cfc_const t A, Algebra.algebraMap_eq_smul_one, ← nonsing_inv_eq_ringInverse] at he
  exact he

private theorem integrand_eq {A : Matrix ι ι ℂ} (ha : A.PosSemidef) :
    EqOn (integrand A)
      (fun t ↦ ∑ i, relativeEntropyScalar (ha.isHermitian.eigenvalues i) 1 t) (Ioi 0) := by
  intro t ht
  simp only [integrand, inverse_trace ha ht, ha.isHermitian.trace_eq_sum_eigenvalues,
    Complex.re_sum, Finset.sum_div, Finset.mul_sum]
  have hc : (Fintype.card ι : ℝ) = ∑ _ : ι, (1 : ℝ) := by simp
  rw [hc, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ (scalar_formula (ha.eigenvalues_nonneg i) ht).symm

/-- Resolvent representation of the entropy of an arbitrary positive matrix. -/
theorem integral_eq_neg_entropy {A : Matrix ι ι ℂ} (ha : A.PosSemidef) :
    IntegrableOn (integrand A) (Ioi 0) ∧
    ∫ t : ℝ in Ioi 0, integrand A t = -stateEntropy A := by
  have hs := integrand_eq ha
  have hi : ∀ i ∈ (Finset.univ : Finset ι),
      Integrable (relativeEntropyScalar (ha.isHermitian.eigenvalues i) 1)
        (volume.restrict (Ioi 0)) := fun i _ ↦ (scalar_integral (ha.eigenvalues_nonneg i)).1
  rw [integrableOn_congr_fun hs measurableSet_Ioi, setIntegral_congr_fun measurableSet_Ioi hs]
  refine ⟨integrable_finsetSum _ hi, ?_⟩
  rw [integral_finsetSum _ hi, stateEntropy_eq ha.isHermitian, vonNeumannEntropy,
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ (scalar_integral (ha.eigenvalues_nonneg i)).2

end

end Reliability.Entropy
