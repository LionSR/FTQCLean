/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.Locality.LogicalDimension
import FTQCLean.Quantum.Code.Locality.CommutingChecks
import FTQCLean.Quantum.Code.Distance
import FTQCLean.Quantum.Register.Workspace

/-!
# The code test with arbitrary discarded workspace

Test the code only on the data, leaving the workspace unconstrained.
Every nonzero subspace invariant under all logical data operators has
dimension at least the data code dimension. Moreover, a low-weight
operator compressed to this enlarged code commutes with those actions
whenever its weight is below the data distance. It may freely change
the workspace state.
-/

open Finset Matrix Module

namespace QCode

variable {ι η X κ : Type*}

/-- All joint states whose data part is in the code. There is no
restriction on the workspace, including its entanglement with the data. -/
def withWorkspace (Q : QCode (ι → X)) (η : Type*) : QCode (ι ⊕ η → X) where
  carrier := {v | ∀ u : η → X, (fun x => v (Sum.elim x u)) ∈ Q}
  zero_mem' := fun _ => Q.zero_mem
  add_mem' := fun hv hw u => Q.add_mem (hv u) (hw u)
  smul_mem' := fun c _ hv u => Q.smul_mem c (hv u)

variable [Fintype ι] [DecidableEq ι] [Fintype η] [DecidableEq η] [Fintype X] [DecidableEq X]
    {Q : QCode (ι → X)}

theorem dataOp_mulVec_eq_iff (M : Matrix (ι → X) (ι → X) ℂ) (v w : (ι ⊕ η → X) → ℂ) :
    dataOp η M *ᵥ v = w ↔ ∀ u : η → X,
      M *ᵥ (fun x => v (Sum.elim x u)) = (fun x => w (Sum.elim x u)) := by
  constructor
  · intro hv u
    rw [← dataOp_mulVec, hv]
  · intro hu
    funext x
    have he : Sum.elim (fun i => x (.inl i)) (fun j => x (.inr j)) = x := by
      funext i
      cases i <;> rfl
    have hh := (dataOp_mulVec M v (fun j => x (.inr j))).trans (hu _)
    simpa only [he] using congrFun hh (fun i => x (.inl i))

/-- The full projector is the data projector extended by the identity. -/
theorem projMatrix_withWorkspace (Q : QCode (ι → X)) :
    (Q.withWorkspace η).projMatrix = dataOp η Q.projMatrix := by
  symm
  apply Submodule.eq_projMatrix_of_isHermitian
  · rw [IsHermitian, dataOp_conjTranspose, Submodule.conjTranspose_projMatrix]
  · intro v u
    rw [dataOp_mulVec]
    exact Q.projMatrix_mulVec_mem _
  · intro v hv
    exact (dataOp_mulVec_eq_iff _ _ _).2 fun u => Q.projMatrix_mulVec_of_mem (hv u)

/-- The original data checks cut out precisely the desired enlarged code. -/
theorem CheckedBy.withWorkspace {C : κ → Matrix (ι → X) (ι → X) ℂ}
    (h : Q.CheckedBy C) : (Q.withWorkspace η).CheckedBy (fun j => dataOp η (C j)) where
  hermitian j := by rw [IsHermitian, dataOp_conjTranspose, (h.hermitian j).eq]
  idem j := by rw [← dataOp_mul, h.idem]
  commute i j := by
    change dataOp η (C i) * dataOp η (C j) = _
    rw [← dataOp_mul, ← dataOp_mul, (h.commute i j).eq]
  mem v := by
    constructor
    · exact fun hv j => (dataOp_mulVec_eq_iff _ _ _).2 fun u => (h.mem _).1 (hv u) j
    · exact fun hv u => (h.mem _).2 fun j => (dataOp_mulVec_eq_iff _ _ _).1 (hv j) u

/-- All data operators preserving both the code and its orthogonal
complement, extended to act trivially on the workspace. -/
def dataActions (Q : QCode (ι → X)) (η : Type*) [Fintype η] :
    Set (Matrix (ι ⊕ η → X) (ι ⊕ η → X) ℂ) :=
  dataOp η '' {B | Commute B Q.projMatrix}

/-- Every nonzero invariant subspace has a nonzero workspace slice.
Its image is an invariant data subspace, so discarding arbitrary sites
does not reduce the protected dimension. -/
theorem LogicalDimensionGE.withWorkspace {L : Set (Matrix (ι → X) (ι → X) ℂ)} {K : ℕ}
    (hL : Q.LogicalDimensionGE L K) :
    (Q.withWorkspace η).LogicalDimensionGE (dataOp η '' L) K := by
  constructor
  · rintro _ ⟨B, hb, rfl⟩
    rw [projMatrix_withWorkspace]
    change dataOp η B * dataOp η Q.projMatrix = _
    rw [← dataOp_mul, ← dataOp_mul, (hL.commute B hb).eq]
  · intro V hV hne hinv
    obtain ⟨v, hv, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    obtain ⟨z, hz⟩ := Function.ne_iff.1 hn
    let u (j : η) := z (.inr j)
    let f : ((ι ⊕ η → X) → ℂ) →ₗ[ℂ] ((ι → X) → ℂ) :=
      { toFun := fun w x => w (Sum.elim x u)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hw' : f v ≠ 0 := by
      have he : Sum.elim (fun i => z (.inl i)) u = z := by funext i; cases i <;> rfl
      intro h
      have h' : v (Sum.elim (fun i => z (.inl i)) u) = 0 := congrFun h _
      exact hz (he ▸ h')
    refine le_trans (hL.dim (V.map f) ?_ ?_ ?_) (Submodule.finrank_map_le f V)
    · rintro _ ⟨w, hw, rfl⟩
      exact hV hw u
    · intro he
      have hmem : f v ∈ V.map f := ⟨v, hv, rfl⟩
      rw [he, Submodule.mem_bot] at hmem
      exact hw' hmem
    · rintro B hb _ ⟨w, hw, rfl⟩
      exact ⟨dataOp η B *ᵥ w, hinv _ ⟨B, hb, rfl⟩ _ hw, dataOp_mulVec B w u⟩

/-- The full logical dimension is protected when all logical data
operators act trivially on the workspace. -/
theorem logicalDimensionGE_withWorkspace (Q : QCode (ι → X)) :
    (Q.withWorkspace η).LogicalDimensionGE (Q.dataActions η) (finrank ℂ Q) :=
  Q.logicalDimensionGE_self.withWorkspace

/-- Every detectable error commutes after compression with all logical
actions preserving the code and its orthogonal complement. -/
theorem DistGE.commute_logical {s : ℕ}
    (hd : QCode.DistGE (X := fun _ => X) Q (s + 1))
    (E : Matrix (ι → X) (ι → X) ℂ) (he : E.opWeight ≤ s) :
    ∀ B ∈ {B | Commute B Q.projMatrix}, Commute B (Q.projMatrix * E * Q.projMatrix) := by
  intro B hb
  obtain ⟨z, hz⟩ := mem_detectable_iff_projMatrix.mp
    (distGE_iff_opWeight.mp hd E (Nat.lt_succ_of_le he))
  rw [hz]
  exact (show Commute B Q.projMatrix from hb).smul_right _

/-- A low-weight error can change the workspace coherently.
Each data block of its compression still commutes with the protected
actions. No scalar compression on the gauge subsystem is required. -/
theorem commute_dataOp_compress {s : ℕ} {L : Set (Matrix (ι → X) (ι → X) ℂ)}
    (hd : ∀ E : Matrix (ι → X) (ι → X) ℂ, E.opWeight ≤ s → ∀ B ∈ L,
      Commute B (Q.projMatrix * E * Q.projMatrix))
    (E : Matrix (ι ⊕ η → X) (ι ⊕ η → X) ℂ) (he : E.opWeight ≤ s) :
    ∀ B ∈ dataOp η '' L, Commute B
      ((Q.withWorkspace η).projMatrix * E * (Q.withWorkspace η).projMatrix) := by
  rintro _ ⟨B, hb, rfl⟩
  rw [projMatrix_withWorkspace]
  apply Matrix.ext_dataBlock
  intro u v
  simp only [dataBlock_dataOp_mul, dataBlock_mul_dataOp]
  exact (hd _ ((opWeight_dataBlock_le E u v).trans he) B hb).eq

/-- A low-weight error may affect workspace coherently. Every data block
of its compression is a scalar multiple of the data projector, so it
commutes with all protected actions. -/
theorem DistGE.commute_withWorkspace {s : ℕ}
    (hd : QCode.DistGE (X := fun _ => X) Q (s + 1))
    (E : Matrix (ι ⊕ η → X) (ι ⊕ η → X) ℂ) (he : E.opWeight ≤ s) :
    ∀ B ∈ Q.dataActions η, Commute B
      ((Q.withWorkspace η).projMatrix * E * (Q.withWorkspace η).projMatrix) :=
  commute_dataOp_compress hd.commute_logical E he

end QCode
