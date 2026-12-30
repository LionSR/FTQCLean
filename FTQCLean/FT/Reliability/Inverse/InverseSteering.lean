/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/
import FTQCLean.FT.Reliability.Inverse.InverseBlocks
import QICLean.Channel.KrausMap.LocalizedKrausCPTP

/-!
# Four conditional inputs for an arbitrary partner channel

Choosing a basis diagonalizing the qubit marginal makes the X and Y
measurements unbiased. Their four normalized outputs are outputs
of the partner channel on honest states, even for an entangled input.
-/

open Matrix
open scoped MatrixOrder ComplexOrder Kronecker

namespace Reliability.Inverse

noncomputable section

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

/-- Every input density matrix gives a nonsingular output with the indicated
upper bound on the unnormalized trace of its inverse. -/
def Moment (T : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) (h : ℝ) : Prop :=
  ∀ ρ, ρ.PosSemidef → ρ.trace = 1 → (T ρ).PosDef ∧ (T ρ)⁻¹.trace.re ≤ h

omit [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] in
theorem map_block (T : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) (ρ : Joint A) (i j : Q) :
    (idTensorMap T ρ).bipartiteBlock i j = T (ρ.bipartiteBlock i j) := by
  ext a b
  rfl

omit [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] in
theorem map_marginal (T : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) (ρ : Joint A) :
    (idTensorMap T ρ).partialTraceLeft = T ρ.partialTraceLeft := by
  rw [marginal, marginal ρ, map_block, map_block, map_add]

omit [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] in
theorem map_transverse (T : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) (ρ : Joint A) (z : ℂ) :
    transverse (idTensorMap T ρ) z = T (transverse ρ z) := by
  rw [transverse, transverse, map_block, map_block, map_add, map_smul, map_smul]

private def ray (z : ℂ) : Matrix (Q × A) A ℂ :=
  Matrix.of fun ia b ↦ (if ia.1 = 0 then 1 else z) * (1 : Matrix A A ℂ) ia.2 b

omit [DecidableEq A] in
theorem tr_equator (ρ : Joint A) (ht : ρ.trace = 1)
    (hu : ρ.partialTraceRight 0 1 = 0) (hv : ρ.partialTraceRight 1 0 = 0) (z : ℂ) :
    (ρ.partialTraceLeft + transverse ρ z).trace = 1 := by
  have h (i j : Q) : (ρ.bipartiteBlock i j).trace = ρ.partialTraceRight i j := rfl
  rw [trace_add, trace_partialTraceLeft, ht, transverse, trace_add, trace_smul,
    trace_smul, h, h, hu, hv, smul_zero, smul_zero, add_zero, add_zero]

omit [Fintype A] [DecidableEq A] in
theorem equator_pos [Finite A] {ρ : Joint A} (hρ : ρ.PosSemidef) {z : ℂ} (hz : star z * z = 1) :
    (ρ.partialTraceLeft + transverse ρ z).PosSemidef := by
  classical
  let := Fintype.ofFinite A
  have he : ρ.partialTraceLeft + transverse ρ z = (ray z)ᴴ * ρ * ray z := by
    ext a b
    change starRingEnd ℂ z * z = 1 at hz
    simp [ray, transverse, marginal, Matrix.mul_apply, Fintype.sum_prod_type, Q,
      Matrix.one_apply, Fin.sum_univ_two, apply_ite (starRingEnd ℂ)]
    linear_combination -ρ (1,a) (1,b) * hz
  rw [he]
  exact hρ.conjTranspose_mul_mul_same _

omit [DecidableEq A] in
theorem Moment.pair {T : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} {h : ℝ} (hm : Moment T h)
    {ρ : Joint A} (hρ : ρ.PosSemidef) (ht : ρ.trace = 1)
    (hu : ρ.partialTraceRight 0 1 = 0) (hv : ρ.partialTraceRight 1 0 = 0)
    {z : ℂ} (hz : star z * z = 1) :
    PairBound (idTensorMap T ρ) h z := by
  have hp := hm _ (equator_pos hρ hz) (tr_equator ρ ht hu hv z)
  have hn := hm _ (equator_pos hρ (by rw [star_neg, neg_mul_neg, hz] : star (-z) * (-z) = 1))
    (tr_equator ρ ht hu hv (-z))
  have he : transverse ρ (-z) = -transverse ρ z := by
    rw [transverse, transverse, star_neg, neg_smul, neg_smul, neg_add]
  rw [he, ← sub_eq_add_neg, map_sub] at hn
  rw [map_add] at hp
  unfold PairBound
  rw [map_marginal, map_transverse]
  exact ⟨hp.1, hp.2, hn⟩

theorem Moment.aligned {T : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} {h : ℝ} (hm : Moment T h)
    (hc : IsKrausCPTP T) {ρ : Joint A} (hρ : ρ.PosSemidef) (ht : ρ.trace = 1)
    (hu : ρ.partialTraceRight 0 1 = 0) (hv : ρ.partialTraceRight 1 0 = 0)
    {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) :
    (depol r (idTensorMap T ρ)).PosDef ∧
      (1 - r ^ 2) * (depol r (idTensorMap T ρ))⁻¹.trace.re ≤ 4 * h := by
  have ha := hm _ hρ.partialTraceLeft (by rwa [trace_partialTraceLeft])
  exact order_one ((idTensorMapLM_isKrausCPTP hc).map_posSemidef hρ)
    (by rw [map_marginal]; exact ha.1)
    (hm.pair hρ ht hu hv (by simp))
    (hm.pair hρ ht hu hv (by simp)) hr hr'

end

end Reliability.Inverse
