/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Channel.Capacity
import FTQCLean.Quantum.Code.InfoTheoretic

/-!
# Transpose recovery for channels with a flat output

Suppose the nonzero spectrum of `K(I)` is constant `b`. The scaled adjoints of the
Kraus operators form a trace-preserving decoder on its support. Complete the decoder on
the orthogonal complement by discarding and preparing a fixed state. Its entanglement
fidelity is at least the purity of the complementary output on the maximally mixed state
divided by `b`. This special case of transpose (Petz) recovery avoids matrix inverses on
singular supports and does not require a spectral decomposition.
-/

open Finset Matrix KrausFamily

namespace Capacity

variable {k m : Type} [Fintype k] [DecidableEq k] [Fintype m]

/-- Schumacher's formula for a composition, keeping the two Kraus indices separate. -/
theorem entFidelity_comp (D : KrausFamily m k) (K : KrausFamily k m) :
    entFidelity (D.map ∘ₗ K.map) =
      (∑ i, ∑ j, Complex.normSq (D.op i * K.op j).trace) / (Fintype.card k : ℝ) ^ 2 := by
  have he : D.map ∘ₗ K.map = (D.comp K).map :=
    LinearMap.ext fun ρ => (map_comp D K ρ).symm
  rw [he, entFidelity_map]
  exact congrArg (· / (Fintype.card k : ℝ) ^ 2) (Fintype.sum_prod_type
    (fun ij : D.Index × K.Index => Complex.normSq (D.op ij.1 * K.op ij.2).trace))

variable [DecidableEq m] [Nonempty k]

/-- A decoder whose effect is a projection can be completed without losing fidelity. -/
theorem exists_completion (D : KrausFamily m k) (h : D.effect * D.effect = D.effect) :
    ∃ R : KrausFamily m k, R.IsTP ∧ ∀ K : KrausFamily k m,
      entFidelity (D.map ∘ₗ K.map) ≤ entFidelity (R.map ∘ₗ K.map) := by
  let Q := 1 - D.effect
  have hh : D.effectᴴ = D.effect := by
    simp only [effect, conjTranspose_sum, conjTranspose_mul, conjTranspose_conjTranspose]
  have hQ : Qᴴ * Q = Q := by
    simp [Q, hh, Matrix.sub_mul, Matrix.mul_sub, h]
  let T := (prepareFin (Classical.arbitrary k)).comp (discardFin m)
  have ht : T.IsTP := (isTP_prepareFin _).comp (isTP_discardFin m)
  let R : KrausFamily m k := ⟨D.Index ⊕ T.Index,
    Sum.elim D.op (fun i => T.op i * Q)⟩
  refine ⟨R, ?_, fun K => ?_⟩
  · change (∑ i : D.Index ⊕ T.Index, (R.op i)ᴴ * R.op i) = 1
    rw [Fintype.sum_sum_type]
    change D.effect + (∑ i, (T.op i * Q)ᴴ * (T.op i * Q)) = 1
    have he : (∑ i, (T.op i * Q)ᴴ * (T.op i * Q)) = Qᴴ * T.effect * Q := by
      simp only [effect, Matrix.mul_sum, Matrix.sum_mul, conjTranspose_mul, Matrix.mul_assoc]
    rw [he, isTP_iff_effect_eq_one.1 ht, Matrix.mul_one, hQ]
    exact add_sub_cancel _ _
  · rw [entFidelity_comp, entFidelity_comp]
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
    change _ ≤ ∑ i : D.Index ⊕ T.Index, ∑ j, Complex.normSq (R.op i * K.op j).trace
    rw [Fintype.sum_sum_type]
    exact le_add_of_nonneg_right (sum_nonneg fun _ _ =>
      sum_nonneg fun _ _ => Complex.normSq_nonneg _)

omit [DecidableEq m] [Nonempty k] in
/-- The Hilbert–Schmidt Gram matrix of the Kraus operators is the complementary output
on the identity, up to transposition. -/
theorem complementary_purity (K : KrausFamily k m) :
    (K.complementary 1 * K.complementary 1).trace.re =
      ∑ i, ∑ j, Complex.normSq ((K.op i)ᴴ * K.op j).trace := by
  suffices h : (K.complementary 1 * K.complementary 1).trace =
      ((∑ i, ∑ j, Complex.normSq ((K.op i)ᴴ * K.op j).trace : ℝ) : ℂ) by
    rw [h, Complex.ofReal_re]
  rw [trace]
  simp only [diag_apply, Matrix.mul_apply, complementary_apply_eq_trace_mul, Matrix.mul_one,
    Complex.ofReal_sum, Complex.normSq_eq_conj_mul_self, ← Complex.star_def,
    ← trace_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose]

/-- The transpose decoder before completing its action outside the output support. -/
noncomputable def scaledAdjoint (K : KrausFamily k m) (b : ℝ) : KrausFamily m k :=
  ⟨K.Index, fun i => (Real.sqrt b⁻¹ : ℂ) • (K.op i)ᴴ⟩

omit [Fintype m] [DecidableEq m] [Nonempty k] in
theorem scaledAdjoint_effect (K : KrausFamily k m) {b : ℝ} (hb : 0 ≤ b) :
    (scaledAdjoint K b).effect = (b : ℂ)⁻¹ • K.map 1 := by
  change ∑ i : K.Index, ((Real.sqrt b⁻¹ : ℂ) • (K.op i)ᴴ)ᴴ *
    ((Real.sqrt b⁻¹ : ℂ) • (K.op i)ᴴ) = _
  rw [KrausFamily.map_apply, Finset.smul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
    conjTranspose_conjTranspose, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    ← Complex.ofReal_mul, Real.mul_self_sqrt (inv_nonneg.2 hb), Complex.ofReal_inv,
    Matrix.mul_one]

omit [DecidableEq m] [Nonempty k] in
theorem entFidelity_scaledAdjoint (K : KrausFamily k m) {b : ℝ} (hb : 0 ≤ b) :
    entFidelity ((scaledAdjoint K b).map ∘ₗ K.map) =
      (K.complementary 1 * K.complementary 1).trace.re / (b * (Fintype.card k : ℝ) ^ 2) := by
  rw [entFidelity_comp, complementary_purity, div_mul_eq_div_div, div_eq_inv_mul _ b,
    Finset.mul_sum]
  congr 1
  exact sum_congr rfl fun i _ => by
    rw [Finset.mul_sum]
    refine sum_congr rfl fun j _ => ?_
    change Complex.normSq (((Real.sqrt b⁻¹ : ℂ) • (K.op i)ᴴ) * K.op j).trace = _
    rw [Matrix.smul_mul, trace_smul, smul_eq_mul, map_mul, Complex.normSq_ofReal,
      Real.mul_self_sqrt (inv_nonneg.2 hb)]

/-- If both outputs on the identity are scalar multiples of projections, the transpose
decoder achieves at least the ratio of these scalars divided by the input dimension. -/
theorem exists_recovery_of_flat {K : KrausFamily k m} (hK : K.IsTP)
    {b e : ℝ} (hb : 0 < b) (hB : K.map 1 * K.map 1 = (b : ℂ) • K.map 1)
    (hE : K.complementary 1 * K.complementary 1 = (e : ℂ) • K.complementary 1) :
    ∃ D : KrausFamily m k, D.IsTP ∧
      e / (b * Fintype.card k) ≤ entFidelity (D.map ∘ₗ K.map) := by
  have hT : (scaledAdjoint K b).effect * (scaledAdjoint K b).effect =
      (scaledAdjoint K b).effect := by
    rw [scaledAdjoint_effect K hb.le, Matrix.smul_mul, Matrix.mul_smul, hB,
      inv_smul_smul₀ (show (b : ℂ) ≠ 0 by exact_mod_cast hb.ne')]
  obtain ⟨D, hd, hf⟩ := exists_completion _ hT
  refine ⟨D, hd, le_trans (le_of_eq ?_) (hf K)⟩
  rw [entFidelity_scaledAdjoint K hb.le, hE, trace_smul, trace_complementary hK, trace_one,
    smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.natCast_re, Complex.ofReal_im,
    zero_mul, sub_zero]
  have hn : (Fintype.card k : ℝ) ≠ 0 := by positivity
  rw [sq, ← mul_assoc, mul_div_mul_right _ _ hn]

end Capacity
