/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.Hilbert.Workspace

/-!
# Coherent acceptance of a set of syndromes

A syndrome band is the full joint eigenspace sum for a prescribed
set of outcomes. Redundant checks and empty eigenspaces are allowed.
The band projection tests membership without recording the syndrome.
Its mass with arbitrary workspace is the sum of the outcome masses.
-/

open Matrix Finset

namespace Pauli

variable {ι κ η : Type*} [Fintype ι] [DecidableEq ι] {G : κ → Pauli ι}

/-- The subspace spanned by all eigensectors in a set of syndromes. -/
def syndromeBand (G : κ → Pauli ι) (A : Finset (κ → F2)) : QCode (ι → F2) :=
  ⨆ s ∈ A, syndromeSpace G s

/-- It suffices to compare two operators separately on each joint eigensector. -/
theorem ext_syndromeSpace [Finite κ] (hH : ∀ i, (G i).IsHermitian)
    (hc : ∀ i j, Commute (G i) (G j)) {B C : Matrix (ι → F2) (ι → F2) ℂ}
    (h : ∀ s, ∀ v ∈ syndromeSpace G s, B *ᵥ v = C *ᵥ v) : B = C := by
  apply Matrix.mulVecLin_injective
  refine LinearMap.ext fun v => ?_
  simp only [mulVecLin_apply]
  have hv : v ∈ ⨆ s, syndromeSpace G s := by
    rw [iSup_syndromeSpace hH hc]
    exact Submodule.mem_top
  induction hv using Submodule.iSup_induction' with
  | mem s v hv => exact h s v hv
  | zero => rw [mulVec_zero, mulVec_zero]
  | add _ _ _ _ h₁ h₂ => rw [mulVec_add, mulVec_add, h₁, h₂]

theorem projMatrix_syndromeSpace_mulVec (hH : ∀ i, (G i).IsHermitian)
    {s t : κ → F2} (hne : s ≠ t) {v : (ι → F2) → ℂ} (hv : v ∈ syndromeSpace G t) :
    (syndromeSpace G s).projMatrix *ᵥ v = 0 := by
  let Q := syndromeSpace G s
  refine eq_of_forall_star_dotProduct_eq (Q.projMatrix_mulVec_mem v) Q.zero_mem fun w hw => ?_
  rw [Q.star_dotProduct_projMatrix_mulVec hw, dotProduct_zero]
  exact star_dotProduct_eq_zero_of_mem_syndromeSpace hH hne hw hv

theorem projMatrix_syndromeBand (hH : ∀ i, (G i).IsHermitian) (A : Finset (κ → F2)) :
    (syndromeBand G A).projMatrix = ∑ s ∈ A, (syndromeSpace G s).projMatrix := by
  classical
  symm
  apply Submodule.eq_projMatrix_of_isHermitian
  · rw [Matrix.IsHermitian, conjTranspose_sum]
    simp only [Submodule.conjTranspose_projMatrix]
  · intro v
    rw [sum_mulVec]
    exact Submodule.sum_mem _ fun s hs =>
      Submodule.mem_iSup_of_mem s (Submodule.mem_iSup_of_mem hs
        ((syndromeSpace G s).projMatrix_mulVec_mem v))
  · intro v hv
    unfold syndromeBand at hv
    induction hv using Submodule.iSup_induction' with
    | zero => rw [mulVec_zero]
    | add _ _ _ _ h₁ h₂ => rw [mulVec_add, h₁, h₂]
    | mem s v hv =>
      induction hv using Submodule.iSup_induction' with
      | zero => rw [mulVec_zero]
      | add _ _ _ _ h₁ h₂ => rw [mulVec_add, h₁, h₂]
      | mem hs v hv =>
        rw [sum_mulVec, sum_eq_single_of_mem s hs fun _ _ h =>
          projMatrix_syndromeSpace_mulVec hH h hv, Submodule.projMatrix_mulVec_of_mem _ hv]

theorem projMatrix_syndromeBand_mulVec [DecidableEq (κ → F2)]
    (hH : ∀ i, (G i).IsHermitian) (A : Finset (κ → F2))
    {s : κ → F2} {v : (ι → F2) → ℂ} (hv : v ∈ syndromeSpace G s) :
    (syndromeBand G A).projMatrix *ᵥ v = if s ∈ A then v else 0 := by
  rw [projMatrix_syndromeBand hH, sum_mulVec]
  split_ifs with hs
  · rw [sum_eq_single_of_mem s hs fun _ _ h => projMatrix_syndromeSpace_mulVec hH h hv,
      Submodule.projMatrix_mulVec_of_mem _ hv]
  · exact sum_eq_zero fun t ht => projMatrix_syndromeSpace_mulVec hH (ne_of_mem_of_not_mem ht hs) hv

variable [Fintype η] [DecidableEq η]

private theorem band_expectation (Q : QCode (ι → F2)) (φ : EuclideanSpace ℂ (ι ⊕ η → F2)) :
    ‖toEuclideanLin (dataOp η Q.projMatrix) φ‖ ^ 2 =
      (star φ.ofLp ⬝ᵥ (dataOp η Q.projMatrix *ᵥ φ.ofLp)).re := by
  refine (re_star_dotProduct_self_eq_norm_sq (dataOp η Q.projMatrix *ᵥ φ.ofLp)).symm.trans ?_
  rw [star_mulVec_dotProduct_mulVec,
    dataOp_conjTranspose, Submodule.conjTranspose_projMatrix, ← dataOp_mul,
    Submodule.projMatrix_mul_self]
  rfl

/-- Coherent band acceptance has the mass of all its outcomes together. -/
theorem sum_syndromeMass_inl_eq (hH : ∀ i, (G i).IsHermitian) (A : Finset (κ → F2))
    (φ : EuclideanSpace ℂ (ι ⊕ η → F2)) :
    ∑ s ∈ A, syndromeMass (fun i => GenPauli.inl (G i)) φ s =
      ‖toEuclideanLin (dataOp η (syndromeBand G A).projMatrix) φ‖ ^ 2 := by
  have he : dataOp η (syndromeBand G A).projMatrix =
      ∑ s ∈ A, dataOp η (syndromeSpace G s).projMatrix := by
    rw [projMatrix_syndromeBand hH]
    ext x y
    simp only [dataOp_apply, Matrix.sum_apply]
    split_ifs <;> simp
  simp only [syndromeMass_inl, band_expectation]
  rw [he, sum_mulVec, dotProduct_sum, Complex.re_sum]

end Pauli
