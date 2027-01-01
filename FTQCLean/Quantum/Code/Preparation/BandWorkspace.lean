/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.Preparation.CheckBand
import FTQCLean.Quantum.Code.Locality.LocalCommutant
import FTQCLean.Quantum.Code.Preparation.Workspace

/-!
# Protected check bands on a subsystem

Adjoining arbitrary untested sites preserves both the joint spectrum
of the data checks and the protected dimension. The local error may
affect the discarded workspace coherently.
-/

open Matrix Finset

namespace QCode

variable {ι η X κ Ω : Type*} [Fintype ι] [DecidableEq ι] [Fintype η] [DecidableEq η]
    [Fintype X] [DecidableEq X] [DecidableEq κ] {P : JointTests κ (ι → X)}
    {Q : QCode (ι → X)} {A : Finset Ω} {V : Ω → QCode (ι → X)} {F : Ω → Finset κ}
    {s K : ℕ}

/-- A test on the data alone. -/
def JointTests.withWorkspace (P : JointTests κ (ι → X)) (η : Type*) [Fintype η]
    [DecidableEq η] : JointTests κ (ι ⊕ η → X) where
  joint J := dataOp η (P.joint J)
  empty := by
    rw [P.empty]
    apply Matrix.ext_iff_mulVec.2
    intro v
    rw [one_mulVec, dataOp_mulVec_eq_iff]
    exact fun _ => one_mulVec _
  union S T := by rw [← dataOp_mul, P.union]
  hermitian S := by rw [IsHermitian, dataOp_conjTranspose, (P.hermitian S).eq]

/-- The same list of accepted sectors and failed checks can be used when
the workspace is entangled with the data. -/
theorem CheckBand.withWorkspace (h : Q.CheckBand P A V F) :
    (Q.withWorkspace η).CheckBand (P.withWorkspace η) A (fun y => (V y).withWorkspace η) F where
  proj := by
    simp only [projMatrix_withWorkspace, h.proj]
    ext x y
    simp only [dataOp_apply, Matrix.sum_apply]
    split_ifs <;> simp
  sector y hy v := by
    change (∀ u, (fun x => v (Sum.elim x u)) ∈ V y) ↔ ∀ k,
      dataOp η (P.joint {k}) *ᵥ v = _
    simp only [h.sector y hy]
    rw [forall_comm]
    refine forall_congr' fun k => ?_
    rw [dataOp_mulVec_eq_iff]
    split <;> rfl

theorem Protects.withWorkspace (h : Q.Protects s K) :
    (Q.withWorkspace η).Protects s K := by
  obtain ⟨L, hL, hC⟩ := protects_iff.mp h
  exact protects_iff.mpr ⟨_, hL.withWorkspace, commute_dataOp_compress hC⟩

end QCode
