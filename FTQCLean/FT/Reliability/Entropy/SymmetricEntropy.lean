/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/
import FTQCLean.FT.Reliability.Entropy.EntropyResolvent

/-!
# Entropy of a symmetric pair of mixtures

Writing Δ for the average of two positive matrices A and B, the mean entropy
of Δ ± c(A-B)/2 is at least the mixture with weights c² and 1-c² of the
endpoint mean entropy and the entropy of Δ.
We use two tests in the variational formula for the trace of the inverse.
-/

open Matrix MeasureTheory Set
open scoped MatrixOrder ComplexOrder

namespace Reliability.Entropy

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The state with bias c in favor of A over B. -/
def mix (c : ℝ) (A B : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  ((1 + c) / 2) • A + ((1 - c) / 2) • B

omit [Fintype ι] [DecidableEq ι] in
theorem mix_pos {A B : Matrix ι ι ℂ} (ha : A.PosSemidef) (hb : B.PosSemidef)
    {c : ℝ} (hc : 0 ≤ c) (hd : c ≤ 1) : (mix c A B).PosSemidef :=
  (ha.smul (by linarith : 0 ≤ (1 + c) / 2)).add (hb.smul (by linarith : 0 ≤ (1 - c) / 2))

private def test (A X : Matrix ι ι ℂ) (c : ℝ) : ℝ :=
  c * (X.trace.re + Xᴴ.trace.re) - (Xᴴ * A * X).trace.re

private theorem test_le {A : Matrix ι ι ℂ} (ha : A.PosDef) (X : Matrix ι ι ℂ) (c : ℝ) :
    test A X c ≤ c ^ 2 * A⁻¹.trace.re := by
  have hn := ha.posSemidef.conjTranspose_mul_mul_same (X - c • A⁻¹)
  have he : 0 ≤ ((X - c • A⁻¹)ᴴ * A * (X - c • A⁻¹)).trace.re :=
    (Complex.le_def.mp hn.trace_nonneg).1
  have hu : IsUnit A.det := isUnit_iff_ne_zero.mpr ha.det_pos.ne'
  rw [conjTranspose_sub, conjTranspose_smul, star_trivial, ha.inv.isHermitian.eq,
    sub_mul, smul_mul_assoc, nonsing_inv_mul A hu, mul_sub, sub_mul, smul_mul_assoc, one_mul,
    mul_smul_comm, sub_mul, smul_mul_assoc, one_mul, Matrix.mul_assoc Xᴴ A A⁻¹,
    mul_nonsing_inv A hu, mul_one] at he
  simp only [trace_sub, trace_smul, Complex.sub_re, Complex.smul_re, smul_eq_mul] at he
  unfold test
  linarith

private theorem test_eq {A : Matrix ι ι ℂ} (ha : A.PosDef) :
    test A A⁻¹ 1 = A⁻¹.trace.re := by
  have hu : IsUnit A.det := isUnit_iff_ne_zero.mpr ha.det_pos.ne'
  simp [test, ha.inv.isHermitian.eq, nonsing_inv_mul A hu]

omit [DecidableEq ι] in
private theorem pair (A B P Q : Matrix ι ι ℂ) (c : ℝ) :
    test (mix c A B) P 1 + test (mix c B A) Q 1 =
      test A (mix c P (-Q)) c + test B (mix c Q (-P)) c +
        (2 * (1 - c ^ 2)) * test (mix 0 A B) (mix 0 P Q) 1 := by
  simp only [test, mix, conjTranspose_add, conjTranspose_smul, star_trivial, conjTranspose_neg,
    mul_add, add_mul, smul_mul_assoc, mul_smul_comm, neg_mul, mul_neg,
    trace_add, trace_smul, trace_neg, Complex.add_re, Complex.smul_re, Complex.neg_re, smul_eq_mul]
  ring

/-- Symmetric resolvent inequality. No commutation of A and B is used. -/
theorem inverse_pair {A B : Matrix ι ι ℂ} (ha : A.PosDef) (hb : B.PosDef)
    {c : ℝ} (hc : 0 ≤ c) (hd : c ≤ 1) :
    (mix c A B)⁻¹.trace.re + (mix c B A)⁻¹.trace.re ≤
      c ^ 2 * (A⁻¹.trace.re + B⁻¹.trace.re) + 2 * (1 - c ^ 2) * (mix 0 A B)⁻¹.trace.re := by
  have hp : (mix c A B).PosDef :=
    (ha.smul (by linarith : 0 < (1 + c) / 2)).add_posSemidef
      (hb.posSemidef.smul (by linarith : 0 ≤ (1 - c) / 2))
  have hq : (mix c B A).PosDef :=
    (hb.smul (by linarith : 0 < (1 + c) / 2)).add_posSemidef
      (ha.posSemidef.smul (by linarith : 0 ≤ (1 - c) / 2))
  have hr : (mix 0 A B).PosDef :=
    (ha.smul (by norm_num : (0 : ℝ) < (1 + 0) / 2)).add_posSemidef
      (hb.posSemidef.smul (by norm_num : (0 : ℝ) ≤ (1 - 0) / 2))
  rw [← test_eq hp, ← test_eq hq, pair, mul_add]
  refine add_le_add (add_le_add (test_le ha _ _) (test_le hb _ _)) ?_
  apply mul_le_mul_of_nonneg_left _ (by nlinarith : 0 ≤ 2 * (1 - c ^ 2))
  simpa only [one_pow, one_mul] using
    (test_le hr (mix 0 (mix c A B)⁻¹ (mix c B A)⁻¹) 1)

omit [Fintype ι] [DecidableEq ι] in
private theorem mix_add (A B X : Matrix ι ι ℂ) (c : ℝ) :
    mix c (A + X) (B + X) = mix c A B + X := by
  simp only [mix, smul_add]
  module

omit [DecidableEq ι] in
private theorem mix_trace (A B : Matrix ι ι ℂ) (c : ℝ) :
    (mix c A B).trace.re = ((1 + c) / 2) * A.trace.re + ((1 - c) / 2) * B.trace.re := by
  simp only [mix, trace_add, trace_smul, Complex.add_re, Complex.smul_re, smul_eq_mul]

private theorem integrand_pair {A B : Matrix ι ι ℂ} (ha : A.PosSemidef) (hb : B.PosSemidef)
    {c : ℝ} (hc : 0 ≤ c) (hd : c ≤ 1) {t : ℝ} (ht : 0 < t) :
    integrand (mix c A B) t + integrand (mix c B A) t ≤
      c ^ 2 * (integrand A t + integrand B t) + 2 * (1 - c ^ 2) * integrand (mix 0 A B) t := by
  have hp : (A + t • (1 : Matrix ι ι ℂ)).PosDef := by
    rw [add_comm]
    exact (PosDef.one.smul ht).add_posSemidef ha
  have hq : (B + t • (1 : Matrix ι ι ℂ)).PosDef := by
    rw [add_comm]
    exact (PosDef.one.smul ht).add_posSemidef hb
  have h := mul_le_mul_of_nonneg_left (inverse_pair hp hq hc hd) ht.le
  rw [mix_add, mix_add, mix_add] at h
  simp only [integrand, mix_trace, div_eq_mul_inv]
  linarith

/-- Mean entropy of the two opposite mixtures, with the squared bias as coefficient.
No invertibility or trace assumptions on the positive matrices are needed. -/
theorem symmetric {A B : Matrix ι ι ℂ} (ha : A.PosSemidef) (hb : B.PosSemidef)
    {c : ℝ} (hc : 0 ≤ c) (hd : c ≤ 1) :
    c ^ 2 * (stateEntropy A + stateEntropy B) + 2 * (1 - c ^ 2) * stateEntropy (mix 0 A B) ≤
      stateEntropy (mix c A B) + stateEntropy (mix c B A) := by
  obtain ⟨ia, ea⟩ := integral_eq_neg_entropy ha
  obtain ⟨ib, eb⟩ := integral_eq_neg_entropy hb
  obtain ⟨ip, ep⟩ := integral_eq_neg_entropy (mix_pos ha hb hc hd)
  obtain ⟨iq, eq⟩ := integral_eq_neg_entropy (mix_pos hb ha hc hd)
  obtain ⟨ir, er⟩ := integral_eq_neg_entropy (mix_pos ha hb le_rfl zero_le_one)
  have ih : Integrable (fun x ↦ c ^ 2 * (integrand A x + integrand B x))
      (volume.restrict (Ioi 0)) := (ia.add ib).const_mul (c ^ 2)
  have ik := ir.const_mul (2 * (1 - c ^ 2))
  have h := setIntegral_mono_on (ip.add iq) (ih.add ik) measurableSet_Ioi
    fun _ ht ↦ integrand_pair ha hb hc hd ht
  simp only [Pi.add_apply, integral_add ip iq, integral_add ih ik, integral_const_mul,
    integral_add ia ib, ea, eb, ep, eq, er] at h
  linarith

end

end Reliability.Entropy
