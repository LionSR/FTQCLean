/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Analysis.EntropyQuadratic
import FTQCLean.Quantum.Register.LocalPurity
import FTQCLean.Quantum.Register.ReducedOrder

/-!
# Entropy deficit controlled by excess purity

Bounds on the spectrum relative to the maximally mixed state turn
purity into two-sided bounds on the entropy deficit in nats. The
constants depend only on the endpoints of that relative spectrum.
-/

open Finset Real InformationTheory ConditionalMovement.QuantumSSA
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace Matrix

variable {α : Type*} [Fintype α] [DecidableEq α] {ρ : Matrix α α ℂ} {a b : ℝ}

/-- Entropy of the maximally mixed state minus the state's entropy,
in natural units. -/
noncomputable def entropyDeficit (ρ : Matrix α α ℂ) : ℝ :=
  log (Fintype.card α) - traceEntropy ρ

theorem RelativeBounds.eigenvalue (h : ρ.RelativeBounds a b) (hρ : ρ.IsHermitian) (i : α) :
    Fintype.card α * hρ.eigenvalues i ∈ Set.Icc a b := by
  have hd : (0 : ℝ) < Fintype.card α :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨i⟩)
  unfold RelativeBounds at h
  rw [← Algebra.algebraMap_eq_smul_one, ← Algebra.algebraMap_eq_smul_one] at h
  have hspec := hρ.eigenvalues_mem_spectrum_real i
  exact ⟨(div_le_iff₀' hd).mp
    ((algebraMap_le_iff_le_spectrum hρ.isSelfAdjoint).mp h.1 _ hspec),
    (le_div_iff₀' hd).mp ((le_algebraMap_iff_spectrum_le hρ.isSelfAdjoint).mp h.2 _ hspec)⟩

private theorem eigen_sum (hρ : ρ.IsHermitian) (ht : ρ.trace = 1) :
    ∑ i, hρ.eigenvalues i = 1 := by
  simpa using congrArg Complex.re (hρ.trace_eq_sum_eigenvalues.symm.trans ht)

theorem purityExcess_spectral (hρ : ρ.IsHermitian) (ht : ρ.trace = 1) :
    Fintype.card α * purityExcess ρ =
      ∑ i, (Fintype.card α * hρ.eigenvalues i - 1) ^ 2 := by
  have h₂ : (ρ * ρ).trace.re = ∑ i, hρ.eigenvalues i ^ 2 := by
    have he := trace_cfc ρ hρ (fun x => x ^ 2)
    rw [cfc_pow_id ρ 2 hρ.isSelfAdjoint, sq] at he
    simpa only [Complex.re_sum, Complex.ofReal_re] using congrArg Complex.re he
  rw [purityExcess, h₂]
  simp only [sub_sq, mul_pow, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul,
    eigen_sum hρ ht, sum_const, card_univ, nsmul_eq_mul]
  ring

theorem entropyDeficit_spectral (hρ : ρ.IsHermitian) (ht : ρ.trace = 1) :
    Fintype.card α * entropyDeficit ρ =
      ∑ i, klFun (Fintype.card α * hρ.eigenvalues i) := by
  let d : ℝ := Fintype.card α
  have he (i : α) : klFun (d * hρ.eigenvalues i) =
      d * log d * hρ.eigenvalues i - d * negMulLog (hρ.eigenvalues i) + 1 -
        d * hρ.eigenvalues i := by
    have hd : 0 < d := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨i⟩)
    by_cases hv : hρ.eigenvalues i = 0
    · simp [hv, klFun_zero]
    rw [klFun_apply, log_mul hd.ne' hv, negMulLog_eq_neg]
    ring
  rw [entropyDeficit, traceEntropy_spectral ρ hρ]
  change d * (log d - ∑ i, negMulLog (hρ.eigenvalues i)) = ∑ i, klFun (d * hρ.eigenvalues i)
  simp only [he, sum_sub_distrib, sum_add_distrib, ← mul_sum, eigen_sum hρ ht,
    sum_const, card_univ, nsmul_eq_mul, d]
  ring

/-- Sharp scalar comparison coefficients evaluated at the two ends of
the relative spectral interval. Singular states are allowed. -/
theorem RelativeBounds.deficit [Nonempty α] (h : ρ.RelativeBounds a b)
    (ha : 0 ≤ a) (hρ : ρ.IsHermitian) (ht : ρ.trace = 1) :
    klSlope b * purityExcess ρ ≤ entropyDeficit ρ ∧
    entropyDeficit ρ ≤ klSlope a * purityExcess ρ := by
  have hle (i : α) := h.eigenvalue hρ i
  have hd : (0 : ℝ) < Fintype.card α := by positivity
  constructor
  · apply le_of_mul_le_mul_left _ hd
    rw [mul_left_comm, purityExcess_spectral hρ ht, entropyDeficit_spectral hρ ht, mul_sum]
    refine sum_le_sum fun i _ => ?_
    have hi := ha.trans (hle i).1
    exact (mul_le_mul_of_nonneg_right (klSlope_antitone hi (hi.trans (hle i).2) (hle i).2)
      (sq_nonneg _)).trans_eq (klSlope_mul_sq _)
  apply le_of_mul_le_mul_left _ hd
  rw [mul_left_comm _ (klSlope a), purityExcess_spectral hρ ht, entropyDeficit_spectral hρ ht,
    mul_sum]
  refine sum_le_sum fun i _ => ?_
  exact (klSlope_mul_sq _).symm.le.trans (mul_le_mul_of_nonneg_right
    (klSlope_antitone ha (ha.trans (hle i).1) (hle i).1) (sq_nonneg _))

end Matrix
