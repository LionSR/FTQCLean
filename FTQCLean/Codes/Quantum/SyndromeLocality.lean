/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.LocalCodeGrid
import FTQCLean.FT.ClusterChannels
import FTQCLean.Quantum.Channel.InstrumentTest
import FTQCLean.Stabilizer.Hilbert.PauliBridge

/-!
# A robust splitting criterion for local syndrome measurements

Chu and Jiang, arXiv:2609.39705v3, Appendix E.7 derive a splitting condition from the
exact nonselective syndrome channel. Here only the diagonal transfer coefficients have
to factor on separated observables, and a Choi-line test above one half suffices.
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

private theorem pair_zero_of_shift {M : B → Pauli ι} (h : ∀ j, (M j).IsHermitian)
    (s : B → F2) {E : Pauli ι} (hne : syndrome M E ≠ 0) :
    hsPair (syndromeSpace M s).projMatrix
      (toMatrix E * (syndromeSpace M s).projMatrix * (toMatrix E)ᴴ) = 0 := by
  have hn : s ≠ s + syndrome M E := fun he => hne (add_left_cancel ((add_zero s).trans he)).symm
  rw [conjugate_syndromeProjector, hsPair, Submodule.conjTranspose_projMatrix]
  suffices (syndromeSpace M s).projMatrix *
      (syndromeSpace M (s + syndrome M E)).projMatrix = 0 by rw [this, Matrix.trace_zero]
  apply Matrix.mulVecLin_injective
  refine LinearMap.ext fun ψ => ?_
  rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.zero_mulVec, ← Matrix.mulVec_mulVec]
  exact ClusterChannels.projMatrix_mulVec_eq_zero h hn (Submodule.projMatrix_mulVec_mem _ _)

private theorem supported_restriction (U : Finset ι) (v : Symp ι F2) :
    (toMatrix (herm (Symp.restrict (U : Set ι) v))).IsSupportedOn U := by
  apply (isSupportedOn_toMatrix _).mono
  rw [GenPauli.support_def, toSymp_herm]
  exact Symp.mem_supported_iff.mp (Symp.restrict_mem_supported _ _)

end Pauli

open Pauli

/-- Independence of diagonal transfer coefficients on separated regions. This is a
condition on the unconditional channel, allowing any mixture of outcomes within it. -/
def KrausFamily.FactorsAt (K : KrausFamily (ι → F2) (ι → F2)) (dist : ι → ι → ℕ) (r : ℕ) :
    Prop :=
  ∀ ⦃U V : Finset ι⦄, IsSeparated dist r U V →
    ∀ ⦃P Q : Matrix (ι → F2) (ι → F2) ℂ⦄, P.IsSupportedOn U → Q.IsSupportedOn V →
      (Fintype.card (ι → F2) : ℂ) * K.transfer (P * Q) = K.transfer P * K.transfer Q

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
  refine hscore.not_ge (hK.instrumentScore_le_half
    (isHermitian_toMatrix_herm _) (toMatrix_mul_self_of_isHermitian (isHermitian_herm _))
    (isHermitian_toMatrix_herm _) (toMatrix_mul_self_of_isHermitian (isHermitian_herm _))
    (hp.commute_of_disjoint hq hd) (hf hsep hp hq) _ ?_ ?_)
  · intro i
    change toMatrix P * _ * (toMatrix P)ᴴ = toMatrix Q * _ * (toMatrix Q)ᴴ
    rw [conjugate_syndromeProjector, conjugate_syndromeProjector, hs]
  · exact fun _ => pair_zero_of_shift hM.isHermitian _ hn
