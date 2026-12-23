/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Syndrome.PolynomialCorrection
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.ProbeMath
import FTQCLean.Stabilizer.Hilbert.PauliBridge

/-!
# Coherent correction of factory output errors

The exact polynomial correction acts on the ket before any record is
discarded. Its one-site error result extends by linearity in the error
operator, retaining coherent combinations of distinct Weyl errors.
-/

open Matrix ManyBody FTQCLean.ReversibleArithmetic

namespace FTQCLean.AharonovBenOr.PreparedFactory

variable {I : Type} [Fintype I] [DecidableEq I]
variable (p : ℕ) [Fact p.Prime]

local notation "W" => I → ZMod p

/-- The ideal polynomial correction on a single first-block slice, with
both syndrome words retained. The singleton factor is a basis relabeling. -/
noncomputable def correctSlice (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (d : ℕ) (a : W → ℂ) : (W × W) × W → ℂ :=
  fun out => (coherentPolynomialCorrection (R := Unit) (polynomialFourierWeights p α ha h₀)
    (reedSolomon α (d + 1)) (reedSolomon α (2 * d + 1)) *ᵥ (fun v => a v.2))
      ((((), out.1.1), out.1.2), out.2)

omit [Fintype I] [DecidableEq I] in
/-- The zero-label input fiber with a singleton reference. -/
private theorem jointZero_eq (α : W) (h₀ : ∀ i, α i ≠ 0) (d : ℕ) :
    polynomialJointKet α h₀ d (fun v : Unit × ZMod p => if v.2 = 0 then 1 else 0) =
      fun v => syndromeTarget (zeroLabelCode α h₀ d).toAddSubgroup v.2 := by
  funext v
  rw [polynomialJointKet]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  exact congrFun (FactoryProbes.labelZero_eq p α h₀ d) v.2

private theorem pauli_mulVec_joint (P : QuditPauli p I) (a : W → ℂ) :
    (fun v : Unit × W => (QuditPauli.toMatrix P *ᵥ a) v.2) =
      QuditPauli.phaseChar p P.phase •
        ((forwardMatrix (dataTranslation (R := Unit) P.x)) *ᵥ
          (referencePhaseError P.z *ᵥ (fun v => a v.2))) := by
  classical
  funext ⟨u, x⟩
  cases u
  have h (y : W) : x = y + P.x ↔ y = x - P.x := by
    rw [eq_comm, eq_sub_iff_add_eq]
  simp only [Matrix.mulVec, dotProduct, QuditPauli.toMatrix_apply, h, ite_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Pi.smul_apply, smul_eq_mul,
    forwardMatrix, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
    Option.mem_def, Option.some.injEq, dataTranslation, referencePhaseError,
    Matrix.kronecker_apply, syndromePhaseError, Fintype.sum_prod_type, Fintype.sum_unique,
    Matrix.one_apply_eq, one_mul]
  simp only [ite_mul, zero_mul, Matrix.diagonal_apply]
  rw [Finset.sum_eq_single (x - P.x)]
  · simp [sub_eq_add_neg, ← AddChar.map_sum_eq_prod, mul_assoc]
  · intro y _ hy
    simp [Ne.symm hy, ← sub_eq_add_neg]
  · simp

/-- A scalar-linear error action followed by the actual ideal two-syndrome
correction. This map is linear on operators, hence retains all ket phases. -/
private noncomputable def correctedError (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (d : ℕ) : Matrix W W ℂ →ₗ[ℂ] ((W × W) × W → ℂ) where
  toFun E := correctSlice p α ha h₀ d (E *ᵥ syndromeTarget (zeroLabelCode α h₀ d).toAddSubgroup)
  map_add' E F := by
    simp only [Matrix.add_mulVec]
    funext o
    exact congrFun (Matrix.mulVec_add _ _ _) _
  map_smul' g E := by
    simp only [Matrix.smul_mulVec, RingHom.id_apply]
    funext o
    exact congrFun (Matrix.mulVec_smul _ _ _) _

private noncomputable def zeroTensor (S : W → ℂ) : (W × W → ℂ) →ₗ[ℂ] ((W × W) × W → ℂ) where
  toFun η o := S o.1.1 * η (o.1.2, o.2)
  map_add' _ _ := funext fun _ => mul_add _ _ _
  map_smul' _ _ := funext fun _ => mul_left_comm _ _ _

/-- Ideal coherent correction maps the full linear span of one-site
errors on the selected block to encoded zero times live syndrome junk.
This is a statement on amplitudes, including arbitrary interference
between error operators on distinct sites. -/
theorem correctSlice_siteErrors (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (hm : Fintype.card I = 3 * d + 1) (hd : 2 ≤ d)
    (E : Matrix W W ℂ) (hE : E ∈ siteErrors (fun _ : I => ZMod p) 1) :
    let S := syndromeTarget (zeroLabelCode α h₀ d).toAddSubgroup
    ∃ η : W × W → ℂ, correctSlice p α ha h₀ d (E *ᵥ S) =
      fun out => S out.1.1 * η (out.1.2, out.2) := by
  classical
  let S := syndromeTarget (zeroLabelCode α h₀ d).toAddSubgroup
  let L := correctedError p α ha h₀ d
  let Z := LinearMap.range (zeroTensor p S)
  suffices h : L E ∈ Z by
    obtain ⟨η, hη⟩ := h
    exact ⟨η, hη.symm⟩
  have hspan := GenPauli.span_toMatrix_weight_le (ι := I) (QuditPauli.phaseChar p)
    (QuditPauli.isPrimitive_phaseChar_id p) 1
  rw [← hspan] at hE
  change E ∈ Z.comap L
  refine (Submodule.span_le.mpr ?_) hE
  rintro _ ⟨P, hP, rfl⟩
  have hweight : P.support.card ≤ 1 := by
    simpa only [Set.mem_ofPred_eq, GenPauli.weight_eq_card_support] using hP
  have hx : hammingNorm P.x ≤ 1 := by
    apply le_trans (Finset.card_le_card ?_) hweight
    change Finset.univ.filter (P.x · ≠ 0) ⊆ P.support
    intro i hi
    exact GenPauli.mem_support.mpr (Or.inl (Finset.mem_filter.mp hi).2)
  have hz : hammingNorm P.z ≤ 1 := by
    apply le_trans (Finset.card_le_card ?_) hweight
    change Finset.univ.filter (P.z · ≠ 0) ⊆ P.support
    intro i hi
    exact GenPauli.mem_support.mpr (Or.inr (Finset.mem_filter.mp hi).2)
  let c := polynomialFourierWeights p α ha h₀
  let C := reedSolomon α (d + 1)
  let D := reedSolomon α (2 * d + 1)
  refine ⟨fun o => QuditPauli.phaseChar p P.phase *
    syndromeTarget D.toAddSubgroup (o.1 - weightedFourierPhaseShift p c P.z) *
      syndromeTarget C.toAddSubgroup (o.2 - P.x), ?_⟩
  funext ⟨⟨x, z⟩, y⟩
  have hc := coherentPolynomialCorrection_encoded (p := p) α ha h₀ hm P.x P.z
    (fun v : Unit × ZMod p => if v.2 = 0 then 1 else 0) (by omega) (by omega)
  rw [jointZero_eq p α h₀ d] at hc
  change S x * (_ * _ * _) = (coherentPolynomialCorrection (R := Unit) c C D *ᵥ
    (fun v => (QuditPauli.toMatrix P *ᵥ S) v.2)) ((((), x), z), y)
  rw [pauli_mulVec_joint p, Matrix.mulVec_smul, hc]
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

end FTQCLean.AharonovBenOr.PreparedFactory
