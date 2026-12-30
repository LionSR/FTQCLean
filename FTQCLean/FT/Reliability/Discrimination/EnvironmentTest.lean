/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/
import FTQCLean.FT.Reliability.Discrimination.EnvironmentTensor
import QICLean.Analysis.Optimization.TraceEffectTesting

/-!
# Binary tests after a noisy quantum channel

A lower bound on squared Hilbert–Schmidt norms of a complementary
channel gives an upper bound on the contraction coefficient for
binary discrimination. The proof uses unnormalized Jordan parts,
so it includes two identical inputs without division by zero.
-/

open Matrix
open scoped MatrixOrder ComplexOrder

namespace Reliability.Bath

noncomputable section

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

omit [DecidableEq A] in
private theorem factor {P : Matrix A A ℂ} (hp : P.PosSemidef) :
    ∃ U : Matrix A A ℂ, P = U * Uᴴ := by
  classical
  have hh := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg P)).isHermitian
  exact ⟨CFC.sqrt P, by rw [hh.eq, CFC.sqrt_mul_sqrt_self _ hp.nonneg]⟩

omit [DecidableEq A] in
theorem columns {P : Matrix A A ℂ} (hp : P.PosSemidef) :
    ∃ u : A → A → ℂ, P = ∑ i, dyad (u i) (u i) := by
  obtain ⟨U, rfl⟩ := factor hp
  refine ⟨fun i j ↦ U j i, ?_⟩
  ext i j
  simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.sum_apply, dyad, vecMulVec_apply,
    Pi.star_apply]

omit [DecidableEq A] [DecidableEq B] in
/-- The complementary bound controls physical overlaps for arbitrary
positive operators on the entire input space. -/
theorem Separates.overlap {K : KrausFamily A B} {a : ℝ} (hk : Separates K a)
    {P R : Matrix A A ℂ} (hp : P.PosSemidef) (hr : R.PosSemidef) :
    a * (P.trace * R.trace).re ≤ (K.map P * K.map R).trace.re := by
  obtain ⟨u, rfl⟩ := columns hp
  obtain ⟨v, rfl⟩ := columns hr
  simp only [trace_sum, map_sum, Complex.re_sum, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  rw [← hs_dyad, ← env_overlap]
  exact hk.2 _

omit [DecidableEq A] in
theorem re_mul_le [Nonempty A] {M N : Matrix A A ℂ}
    (hm : M.PosSemidef) (hn : N.PosSemidef) :
    (M * N).trace.re ≤ M.trace.re * N.trace.re := by
  classical
  have hh := hm.re_trace_mul_nonneg hn.trace_smul_one_sub_self_posSemidef
  have hz := (Complex.nonneg_iff.mp hn.trace_nonneg).2
  rw [Matrix.mul_sub, Matrix.mul_smul, mul_one, trace_sub, trace_smul, smul_eq_mul,
    Complex.sub_re, Complex.mul_re, ← hz, zero_mul] at hh
  linarith

omit [DecidableEq A] in
private theorem four [Nonempty A] {M N P : Matrix A A ℂ}
    (hm : M.PosSemidef) (hn : N.PosSemidef) (hp : P.PosSemidef) :
    (M * P * N * P).trace.re ≤ (M * P).trace.re * (N * P).trace.re := by
  obtain ⟨U, rfl⟩ := factor hp
  have h := re_mul_le (hm.conjTranspose_mul_mul_same U) (hn.conjTranspose_mul_mul_same U)
  rw [trace_mul_cycle Uᴴ M U, trace_mul_cycle Uᴴ N U] at h
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, trace_mul_comm _ U] at h
  rw [trace_mul_comm (U * Uᴴ) M, trace_mul_comm (U * Uᴴ) N] at h
  rw [trace_mul_comm _ (U * Uᴴ)]
  simp only [Matrix.mul_assoc] at h ⊢
  exact h

omit [DecidableEq A] in
private theorem diagonal_bound [Nonempty A] {M P R : Matrix A A ℂ}
    (hm : M.PosSemidef) (hp : P.PosSemidef) (hr : R.PosSemidef) :
    (M * P * M * R).trace.re ≤ (M * P).trace.re * (M * R).trace.re := by
  rw [trace_mul_cycle (M * P) M R, ← Matrix.mul_assoc, trace_mul_comm M P,
    trace_mul_comm M R, mul_comm (P * M).trace.re]
  exact four hr hp hm

/-- An elementary form of the overlap bound on binary measurements.
Here P and R can be unnormalized, of the same trace. -/
theorem test_overlap [Nonempty A] {M P R : Matrix A A ℂ}
    (hm : 0 ≤ M) (hm' : M ≤ 1) (hp : P.PosSemidef) (hr : R.PosSemidef)
    (ht : P.trace = R.trace) :
    (M * (P - R)).trace.re ^ 2 + (P * R).trace.re ≤ P.trace.re ^ 2 := by
  let N := 1 - M
  have hm₀ := nonneg_iff_posSemidef.mp hm
  have hn : N.PosSemidef := Matrix.le_iff.mp hm'
  have hu := hp.isHermitian.sub hr.isHermitian
  have hc := hm₀.re_trace_mul_nonneg (hn.mul_mul_conjTranspose_same (P - R))
  rw [hu.eq] at hc
  simp only [Matrix.sub_mul, Matrix.mul_sub, ← Matrix.mul_assoc, trace_sub, Complex.sub_re] at hc
  have h₁ := diagonal_bound hm₀ hp hr
  have h₂ := diagonal_bound hn hp hr
  have h₃ := four hm₀ hn hp
  have h₄ := four hm₀ hn hr
  have h₅ : (P * R).trace = (M * P * M * R).trace + (N * P * N * R).trace +
      (M * P * N * R).trace + (M * R * N * P).trace := by
    have hu' : M + N = 1 := add_sub_cancel _ _
    have h : (M + N) * P * (M + N) * R = P * R := by rw [hu', one_mul, mul_one]
    rw [← h]
    simp only [Matrix.add_mul, Matrix.mul_add, trace_add]
    rw [show (N * P * M * R).trace = (M * R * N * P).trace by
      rw [Matrix.mul_assoc (N * P), trace_mul_comm (N * P)]
      simp only [Matrix.mul_assoc]]
    abel
  have hnP : (N * P).trace.re = P.trace.re - (M * P).trace.re := by
    rw [show N = 1 - M from rfl, sub_mul, one_mul, trace_sub, Complex.sub_re]
  have hnR : (N * R).trace.re = P.trace.re - (M * R).trace.re := by
    rw [show N = 1 - M from rfl, sub_mul, one_mul, trace_sub, Complex.sub_re, ht]
  rw [hnP, hnR] at h₂
  rw [hnP] at h₃
  rw [hnR] at h₄
  rw [Matrix.mul_sub, trace_sub, Complex.sub_re, h₅]
  simp only [Complex.add_re]
  linarith only [h₁, h₂, h₃, h₄, hc]

end

end Reliability.Bath
