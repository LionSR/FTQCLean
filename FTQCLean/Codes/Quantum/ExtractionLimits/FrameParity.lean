/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.ExtractionLimits.FramedSyndrome
import FTQCLean.Codes.Quantum.ExtractionLimits.CutSyndromeRank

/-!
# A frame parity forced by causality

Take a normalizer supported on two separated regions. If the pieces change
the syndrome, the pullback of their product by the raw channel vanishes.
Testing this zero operator against a single input sector shows that the
commutation sign with the byproduct is balanced *within* each syndrome.
-/

open Matrix Finset Pauli LocalCode

namespace KrausFamily.IsFramed

variable {ι B : Type} [Fintype ι] [DecidableEq ι] [DecidableEq (B → F2)]
  {K : KrausFamily (ι → F2) (ι → F2)} {M : B → Pauli ι}
  {s : K.Index → B → F2} {F : K.Index → Pauli ι}

local notation "χ" => phaseChar.compAddMonoidHom F2.toPhase

private theorem conjugate (h : K.IsFramed M s F) {E : Pauli ι} (hE : syndrome M E = 0)
    (i : K.Index) :
    toMatrix E * K.op i * (toMatrix E)ᴴ =
      χ (Symp.form E.toSymp (F i).toSymp) • K.op i := by
  obtain ⟨z, hz⟩ := h.branch i
  rw [hz, Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc (toMatrix E), smul_comm]
  have he := conjugate_syndromeProjector M (s i) E
  rw [hE, add_zero, Matrix.mul_assoc] at he
  rcases F2.eq_zero_or_eq_one (Symp.form E.toSymp (F i).toSymp) with h0 | h1
  · rw [toMatrix_mul_eq_iff.mpr h0, Matrix.mul_assoc, Matrix.mul_assoc, he, h0,
      AddChar.map_zero_eq_one, one_smul]
  rw [toMatrix_mul_eq_neg_iff.mpr h1, Matrix.neg_mul, Matrix.neg_mul,
    Matrix.mul_assoc, Matrix.mul_assoc, he, h1, AddChar.compAddMonoidHom_apply,
    phaseChar_toPhase, show (1 : F2).val = 1 from rfl, pow_one, neg_one_smul]

private theorem coefficient (h : K.IsFramed M s F) (hH : ∀ j, (M j).IsHermitian)
    {E : Pauli ι} (hE : syndrome M E = 0) (hz : K.adjoint.map (toMatrix E) = 0)
    (y : B → F2) :
    (∑ i ∈ univ.filter (fun i => s i = y),
      χ (Symp.form E.toSymp (F i).toSymp) • ((K.op i)ᴴ * K.op i)) = 0 := by
  have he := congrArg (fun X => X * (syndromeSpace M y).projMatrix * (toMatrix E)ᴴ) hz
  simp only [KrausFamily.map_apply, Matrix.sum_mul, Matrix.zero_mul] at he
  rw [sum_filter]
  refine Eq.trans ?_ he
  refine sum_congr rfl fun i _ => ?_
  change _ = (K.op i)ᴴ * toMatrix E * ((K.op i)ᴴ)ᴴ * _ * _
  rw [conjTranspose_conjTranspose, Matrix.mul_assoc _ (K.op i), h.input hH]
  split_ifs with hs
  · rw [Matrix.mul_assoc _ (toMatrix E), Matrix.mul_assoc,
      h.conjugate hE, Matrix.mul_smul]
  rw [Matrix.mul_zero, Matrix.zero_mul]

/-- A nonzero cut shift forces a balanced conditional parity of the physical
frame for every possible syndrome, including when the checks are redundant. -/
theorem parity {C : StabCode ι} (hM : C.IsGeneratedBy M)
    (h : K.IsFramed M s F) {dist : ι → ι → ℕ} {r : ℕ}
    (hf : K.FactorsAt dist r) {U V : Finset ι} (hd : Disjoint U V)
    (he : IsSeparated dist r U V) {v : Symp ι F2} (hv : v ∈ normalizersOn C (U ∪ V))
    (hn : cutShift M U v ≠ 0) (y : B → F2) :
    (∑ i ∈ univ.filter (fun i => s i = y),
      χ (Symp.form v (F i).toSymp) • ((K.op i)ᴴ * K.op i)) = 0 := by
  let P := herm (Symp.restrict (U : Set ι) v)
  let Q := herm (Symp.restrict (V : Set ι) v)
  have hev : (P * Q).toSymp = v := by
    simp only [P, Q, GenPauli.toSymp_mul, toSymp_herm]
    exact (eq_restrict_add_restrict hd (Set.Subset.refl _) hv.2).symm
  have hE : syndrome M (P * Q) = 0 := by
    rw [hM.syndrome_eq_zero_iff, StabCode.mem_normalizer_iff_toSymp, hev]
    exact hv.1
  have hz : K.adjoint.map (toMatrix (P * Q)) = 0 := by
    rw [map_mul]
    rw [cutShift_eq] at hn
    exact hf.adjoint_mul_zero he (supported_restriction U v) (supported_restriction V v)
      (h.adjoint_zero hM.isHermitian hn)
  simpa only [hev] using h.coefficient hM.isHermitian hE hz y

end KrausFamily.IsFramed
