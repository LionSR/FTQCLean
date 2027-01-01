/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.LocalCodeGrid
import FTQCLean.FT.Counting.FaultClusters.ClusterChannels
import FTQCLean.Quantum.Channel.Control.InstrumentTest
import FTQCLean.Stabilizer.Hilbert.PauliBridge

/-!
# A robust splitting criterion for local syndrome measurements

Chu and Jiang, arXiv:2609.39705v3, Appendix E.7 derive a splitting condition from the
exact nonselective syndrome channel. Here the transfer coefficients need only factor
across suitable input and output partitions. A Choi-line test above one half suffices.
The condition includes arbitrary classical processing of the output labels.
-/

open Finset Matrix LocalCode

variable {ι B : Type} [Fintype ι] [DecidableEq ι]

namespace Pauli

/-- A Pauli conjugates each syndrome projector to the translated projector, including
zero projectors for redundant checks. -/
theorem conjugate_syndromeProjector (M : B → Pauli ι) (s : B → F2) (E : Pauli ι) :
    toMatrix E * (syndromeSpace M s).projMatrix * (toMatrix E)ᴴ =
      (syndromeSpace M (s + syndrome M E)).projMatrix := by
  refine Submodule.eq_projMatrix_of_isHermitian ?_ ?_ ?_
  · rw [Matrix.IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      Submodule.conjTranspose_projMatrix, Matrix.mul_assoc]
  · intro ψ
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    exact toMatrix_mulVec_mem_syndromeSpace E (Submodule.projMatrix_mulVec_mem _ _)
  · intro ψ hψ
    have h := toMatrix_mulVec_mem_syndromeSpace E⁻¹ hψ
    rw [syndrome_inv, add_assoc, F2.vec_add_self, add_zero] at h
    rw [conjTranspose_toMatrix, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Submodule.projMatrix_mulVec_of_mem _ h, Matrix.mulVec_mulVec, ← map_mul,
      mul_inv_cancel, map_one, Matrix.one_mulVec]

/-- A nonzero syndrome shift has no matrix block inside a single sector. -/
theorem sandwich_zero_of_shift {M : B → Pauli ι} (h : ∀ j, (M j).IsHermitian)
    (s : B → F2) {E : Pauli ι} (hne : syndrome M E ≠ 0) :
    (syndromeSpace M s).projMatrix * (toMatrix E * (syndromeSpace M s).projMatrix) = 0 := by
  have hn : s ≠ s + syndrome M E := fun he => hne (add_left_cancel ((add_zero s).trans he)).symm
  apply Matrix.mulVecLin_injective
  refine LinearMap.ext fun ψ => ?_
  rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.zero_mulVec, ← Matrix.mulVec_mulVec]
  rw [← Matrix.mulVec_mulVec]
  exact ClusterChannels.projMatrix_mulVec_eq_zero h hn
    (toMatrix_mulVec_mem_syndromeSpace E (Submodule.projMatrix_mulVec_mem _ _))

theorem pair_zero_of_shift {M : B → Pauli ι} (h : ∀ j, (M j).IsHermitian)
    (s : B → F2) {E : Pauli ι} (hne : syndrome M E ≠ 0) (R : Matrix (ι → F2) (ι → F2) ℂ) :
    hsPair (syndromeSpace M s).projMatrix
      (toMatrix E * (syndromeSpace M s).projMatrix * Rᴴ) = 0 := by
  rw [hsPair, Submodule.conjTranspose_projMatrix, ← Matrix.mul_assoc,
    sandwich_zero_of_shift h s hne, Matrix.zero_mul, Matrix.trace_zero]

theorem supported_restriction (U : Finset ι) (v : Symp ι F2) :
    (toMatrix (herm (Symp.restrict (U : Set ι) v))).IsSupportedOn U := by
  apply (isSupportedOn_toMatrix _).mono
  rw [GenPauli.support_def, toSymp_herm]
  exact Symp.mem_supported_iff.mp (Symp.restrict_mem_supported _ _)

/-- Factor a Hermitian Pauli across any input partition. The global sign is carried
by the second factor. -/
theorem split_matrix (W : Finset ι) {E : Pauli ι} (he : (toMatrix E).IsHermitian) :
    let R := toMatrix (herm (Symp.restrict (W : Set ι) E.toSymp))
    ∃ S : Matrix (ι → F2) (ι → F2) ℂ, R.IsSupportedOn W ∧ S.IsSupportedOn Wᶜ ∧
      R.IsHermitian ∧ R * R = 1 ∧ S.IsHermitian ∧ S * S = 1 ∧ toMatrix E = R * S := by
  let A := herm (Symp.restrict (W : Set ι) E.toSymp)
  let B := A * E
  have ha : (toMatrix A).IsSupportedOn W := supported_restriction _ _
  have hb : (toMatrix B).IsSupportedOn Wᶜ := by
    apply (isSupportedOn_toMatrix _).mono
    rw [GenPauli.support_def]
    apply Finset.coe_subset.mp
    apply Symp.mem_supported_iff.mp
    intro j hj
    have hj' : j ∈ W := by simpa using hj
    simp [A, B, hj', F2.add_self]
  have ha2 := toMatrix_mul_self_of_isHermitian (show A.IsHermitian from isHermitian_herm _)
  have hab : toMatrix E = toMatrix A * toMatrix B := by
    rw [show B = A * E from rfl, map_mul, ← Matrix.mul_assoc, ha2, Matrix.one_mul]
  have hc := ha.commute_of_disjoint hb disjoint_compl_right
  have hbH : (toMatrix B).IsHermitian := by
    rw [Matrix.IsHermitian, show B = A * E from rfl, map_mul, conjTranspose_mul,
      he.eq, (isHermitian_toMatrix_herm _).eq]
    rw [hab, Matrix.mul_assoc, ← hc, ← Matrix.mul_assoc, ha2,
      Matrix.one_mul]
  exact ⟨_, ha, hb, isHermitian_toMatrix_herm _, ha2, hbH,
    toMatrix_mul_self_of_isHermitian (isHermitian_toMatrix_iff.mp hbH), hab⟩

end Pauli

open Pauli

/-- For separated outputs, partition the inputs so all transfer coefficients between
the two pairs of regions factor. The partition need not follow the output labels. -/
def KrausFamily.FactorsAt (K : KrausFamily (ι → F2) (ι → F2)) (dist : ι → ι → ℕ) (r : ℕ) :
    Prop :=
  ∀ ⦃U V : Finset ι⦄, IsSeparated dist r U V →
    ∃ W : Finset ι, ∀ ⦃P Q R T : Matrix (ι → F2) (ι → F2) ℂ⦄,
      P.IsSupportedOn U → Q.IsSupportedOn V → R.IsSupportedOn W → T.IsSupportedOn Wᶜ →
        (Fintype.card (ι → F2) : ℂ) * K.transfer (P * Q) (R * T) =
          K.transfer P R * K.transfer Q T

/-- An instrument passing the recorded Choi test more than half the time must split
normalizers across any gap where the unconditional transfer coefficients factor.
The report can depend on the entire Kraus index. -/
theorem StabCode.IsGeneratedBy.splits_of_score {S : StabCode ι} {M : B → Pauli ι}
    (hM : S.IsGeneratedBy M) {K : KrausFamily (ι → F2) (ι → F2)} (hK : K.IsTP)
    {dist : ι → ι → ℕ} (hrefl : ∀ i, dist i i = 0) {r : ℕ} (hr : 0 < r)
    (hf : K.FactorsAt dist r) (report : K.Index → B → F2)
    (hscore : 1 / 2 < K.instrumentScore fun i => (syndromeSpace M (report i)).projMatrix) :
    Splits dist r S := by
  intro U V hsep v hv he
  have hd : Disjoint U V := Finset.disjoint_left.mpr fun i hi hj =>
    hr.not_ge ((hsep i hi i hj).trans (hrefl i).le)
  let P := herm (Symp.restrict (U : Set ι) v)
  let Q := herm (Symp.restrict (V : Set ι) v)
  have hp : (toMatrix P).IsSupportedOn U := supported_restriction U v
  have hq : (toMatrix Q).IsSupportedOn V := supported_restriction V v
  have hs : syndrome M P = syndrome M Q := by
    rw [hM.syndrome_eq_iff, StabCode.mem_normalizer_iff_toSymp,
      show P⁻¹ = P from isHermitian_herm _, GenPauli.toSymp_mul]
    simpa only [P, Q, toSymp_herm, ← he] using hv
  suffices syndrome M P = 0 by
    rw [hM.syndrome_eq_zero_iff, StabCode.mem_normalizer_iff_toSymp] at this
    simpa only [P, toSymp_herm] using this
  by_contra hn
  obtain ⟨W, hw⟩ := hf hsep
  have hpq := hp.commute_of_disjoint hq hd
  have hE : (toMatrix (P * Q)).IsHermitian := by
    rw [Matrix.IsHermitian, map_mul, conjTranspose_mul, (isHermitian_toMatrix_herm _).eq,
      (isHermitian_toMatrix_herm _).eq]
    exact hpq.symm
  let R := toMatrix (herm (Symp.restrict (W : Set ι) (P * Q).toSymp))
  obtain ⟨T, hR, hT, hr, hr2, ht, ht2, heq⟩ := split_matrix W hE
  refine hscore.not_ge (hK.instrumentScore_le_half
    (isHermitian_toMatrix_herm _) (toMatrix_mul_self_of_isHermitian (isHermitian_herm _))
    (isHermitian_toMatrix_herm _) (toMatrix_mul_self_of_isHermitian (isHermitian_herm _))
    hpq hr hr2 ht ht2 (hR.commute_of_disjoint hT disjoint_compl_right)
    (hw hp hq hR hT) _ ?_ ?_)
  · intro i
    change (toMatrix P * toMatrix Q) * _ * (R * T)ᴴ = _
    rw [← map_mul, ← heq, conjugate_syndromeProjector, syndrome_mul, hs,
      F2.vec_add_self, add_zero]
  · exact fun _ => pair_zero_of_shift hM.isHermitian _ hn R
