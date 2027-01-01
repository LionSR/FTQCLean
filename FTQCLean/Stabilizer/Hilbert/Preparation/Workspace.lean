/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Pauli.Matrix.Tensor
import FTQCLean.Quantum.Code.Preparation.Workspace
import FTQCLean.Stabilizer.Hilbert.SyndromeMass

/-!
# Stabilizer sectors tested only on data sites

Adding unmeasured sites amounts to extending each check by the identity.
With this extension, every joint eigenspace is the original sector
with unconstrained workspace, including sectors with inconsistent signs.
-/

open Finset Matrix

variable {ι η κ : Type*} [Fintype ι] [Fintype η]

namespace Pauli

theorem inl_neg_one : (GenPauli.inl (-1 : Pauli ι) : Pauli (ι ⊕ η)) = -1 := by
  ext1
  · funext i
    cases i <;> rfl
  · funext i
    cases i <;> rfl
  · rfl

theorem support_inl [DecidableEq ι] [DecidableEq η] (P : Pauli ι) :
    (GenPauli.inl P : Pauli (ι ⊕ η)).support = P.support.image Sum.inl := by
  classical
  ext i
  cases i with
  | inl i =>
    simp only [GenPauli.mem_support, mem_image, Sum.inl.injEq, exists_eq_right]
    rfl
  | inr i =>
    simp only [GenPauli.mem_support, mem_image, reduceCtorEq, and_false, exists_false]
    change ((0 : F2) ≠ 0 ∨ (0 : F2) ≠ 0) ↔ False
    simp

variable [DecidableEq ι] [DecidableEq η]

theorem toMatrix_inl (P : Pauli ι) :
    toMatrix (GenPauli.inl P : Pauli (ι ⊕ η)) = dataOp η (toMatrix P) := by
  change GenPauli.toMatrix phaseChar (GenPauli.tensor (P, (1 : Pauli η))) = _
  rw [GenPauli.toMatrix_tensor]
  simp only [map_one]
  rfl

theorem syndromeSpace_inl (G : κ → Pauli ι) (z : κ → F2) :
    syndromeSpace (fun i => (GenPauli.inl (G i) : Pauli (ι ⊕ η))) z =
      (syndromeSpace G z).withWorkspace η := by
  ext v
  simp only [mem_syndromeSpace, toMatrix_inl]
  constructor
  · intro hv u j
    rw [← dataOp_mulVec, hv]
    rfl
  · intro hv j
    funext x
    have he : Sum.elim (fun i => x (.inl i)) (fun j => x (.inr j)) = x := by
      funext i
      cases i <;> rfl
    have hh := (dataOp_mulVec (toMatrix (G j)) v (fun i => x (.inr i))).trans (hv _ j)
    simpa only [Pi.smul_apply, he] using congrFun hh (fun i => x (.inl i))

theorem syndromeMass_inl (G : κ → Pauli ι) (φ : EuclideanSpace ℂ (ι ⊕ η → F2))
    (z : κ → F2) :
    syndromeMass (fun i => GenPauli.inl (G i)) φ z =
      ‖toEuclideanLin (dataOp η (syndromeSpace G z).projMatrix) φ‖ ^ 2 := by
  rw [syndromeMass_eq, syndromeSpace_inl, QCode.projMatrix_withWorkspace]

end Pauli

namespace StabCode

open Pauli

/-- Unconstrained workspace sites added to a stabilizer code. -/
def withWorkspace (S : StabCode ι) (η : Type*) [Fintype η] : StabCode (ι ⊕ η) :=
  S.map GenPauli.inl inl_neg_one

theorem IsGeneratedBy.withWorkspace {S : StabCode ι} {G : κ → Pauli ι}
    (hG : S.IsGeneratedBy G) : (S.withWorkspace η).IsGeneratedBy
      (fun j => GenPauli.inl (G j)) :=
  hG.map _ _

theorem codeSpace_withWorkspace [DecidableEq ι] [DecidableEq η] (S : StabCode ι) :
    (S.withWorkspace η).codeSpace = S.codeSpace.withWorkspace η := by
  have hG : S.IsGeneratedBy (fun P : S.toSubgroup => P.val) := by
    rw [IsGeneratedBy, Subtype.range_coe_subtype]
    exact Subgroup.closure_eq _
  rw [← hG.withWorkspace.syndromeSpace_zero, syndromeSpace_inl, hG.syndromeSpace_zero]

end StabCode
