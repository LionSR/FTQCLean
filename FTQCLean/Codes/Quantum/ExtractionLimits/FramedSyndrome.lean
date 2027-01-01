/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.ExtractionLimits.FactorZero
import FTQCLean.Quantum.Channel.KrausLine

/-!
# Exact syndrome extraction with a Pauli frame

The data channel may leave behind a Pauli operator determined by the observed
record. Applying its inverse and summing all corrected branches with the same
syndrome must give the ideal projective instrument. This is a condition on
maps, even when a single observed record hides many Kraus indices.

Compare Chu and Jiang, arXiv:2609.39705v3, Appendix A, Lemma 27.
-/

open Matrix Finset Pauli

namespace KrausFamily

variable {ι B : Type} [Fintype ι] [DecidableEq ι]

local notation "P" => Pauli ι
local notation "Kraus" => KrausFamily (ι → F2) (ι → F2)

/-- Remove the Pauli byproduct in the refined branch. -/
noncomputable abbrev unframe (K : Kraus) (F : K.Index → P) : Kraus :=
  ⟨K.Index, fun i => (toMatrix (F i))ᴴ * K.op i⟩

variable [DecidableEq (B → F2)]

/-- Exact syndrome extraction up to a Pauli frame. If the frame and syndrome
are required to be observable, both functions must factor through the raw record. -/
def IsFramed (K : Kraus) (M : B → P) (s : K.Index → B → F2) (F : K.Index → P) : Prop :=
  ∀ y : B → F2, ((K.unframe F).restrict fun i : K.Index => s i = y).map =
    (KrausFamily.single (syndromeSpace M y).projMatrix).map

variable {K : KrausFamily (ι → F2) (ι → F2)} {M : B → Pauli ι}
  {s : K.Index → B → F2} {F : K.Index → Pauli ι}

/-- Resolving an exact instrument into its physical branches leaves only a scalar
and the recorded Pauli byproduct undetermined. -/
theorem IsFramed.branch (h : K.IsFramed M s F) (i : K.Index) :
    ∃ z : ℂ, K.op i = z • (toMatrix (F i) * (syndromeSpace M (s i)).projMatrix) := by
  obtain ⟨z, hz⟩ := eq_smul_of_single (h (s i)) ⟨i, rfl⟩
  change (toMatrix (F i))ᴴ * K.op i = _ at hz
  refine ⟨z, ?_⟩
  have he := congrArg (toMatrix (F i) * ·) hz
  rwa [← Matrix.mul_assoc, conjTranspose_toMatrix, ← map_mul, mul_inv_cancel, map_one,
    Matrix.one_mul, Matrix.mul_smul] at he

/-- On one input sector, the corrected map of a refined branch is determined
by its effect. This identity will give an equality of quantum instruments. -/
theorem IsFramed.corrected (h : K.IsFramed M s F)
    (i : K.Index) (ρ : Matrix (ι → F2) (ι → F2) ℂ) :
    (K.unframe F).op i * ρ * ((K.unframe F).op i)ᴴ =
      (K.op i)ᴴ * K.op i * ρ * (syndromeSpace M (s i)).projMatrix := by
  obtain ⟨z, hz⟩ := eq_smul_of_single (h (s i)) ⟨i, rfl⟩
  change (K.unframe F).op i = z • (syndromeSpace M (s i)).projMatrix at hz
  have he : (K.op i)ᴴ * K.op i = ((K.unframe F).op i)ᴴ * (K.unframe F).op i := by
    change _ = ((toMatrix (F i))ᴴ * K.op i)ᴴ * ((toMatrix (F i))ᴴ * K.op i)
    rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc (toMatrix _), conjTranspose_toMatrix, ← map_mul, mul_inv_cancel, map_one,
      Matrix.one_mul]
  rw [he, hz]
  simp only [conjTranspose_smul, Submodule.conjTranspose_projMatrix, Matrix.smul_mul,
    Matrix.mul_smul, Submodule.projMatrix_mul_self]
  rw [smul_comm]

/-- The raw operator has support on the reported input sector. -/
theorem IsFramed.input (h : K.IsFramed M s F) (hH : ∀ j, (M j).IsHermitian)
    (y : B → F2) (i : K.Index) :
    K.op i * (syndromeSpace M y).projMatrix = if s i = y then K.op i else 0 := by
  obtain ⟨z, hz⟩ := h.branch i
  rw [hz, Matrix.smul_mul, Matrix.mul_assoc]
  split_ifs with he
  · rw [he, Submodule.projMatrix_mul_self]
  have ho : (syndromeSpace M (s i)).projMatrix * (syndromeSpace M y).projMatrix = 0 := by
    apply Matrix.mulVecLin_injective
    refine LinearMap.ext fun ψ => ?_
    rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.zero_mulVec, ← Matrix.mulVec_mulVec]
    exact ClusterChannels.projMatrix_mulVec_eq_zero hH he (Submodule.projMatrix_mulVec_mem _ _)
  rw [ho, Matrix.mul_zero, smul_zero]

/-- On the output side the frame translates the syndrome. -/
theorem IsFramed.output (h : K.IsFramed M s F) (i : K.Index) :
    (syndromeSpace M (s i + syndrome M (F i))).projMatrix * K.op i = K.op i := by
  obtain ⟨z, hz⟩ := h.branch i
  rw [← conjugate_syndromeProjector, hz, Matrix.mul_smul, Matrix.mul_assoc, ← Matrix.mul_assoc
    (toMatrix (F i))ᴴ, conjTranspose_toMatrix, ← map_mul, inv_mul_cancel, map_one, Matrix.one_mul,
    Matrix.mul_assoc, Submodule.projMatrix_mul_self]

/-- Every syndrome-changing Pauli pulls back to zero, even with the frame
left on the data and all records forgotten. -/
theorem IsFramed.adjoint_zero (h : K.IsFramed M s F) (hH : ∀ j, (M j).IsHermitian)
    {E : P} (hne : syndrome M E ≠ 0) : K.adjoint.map (toMatrix E) = 0 := by
  rw [KrausFamily.map_apply]
  refine sum_eq_zero fun i _ => ?_
  change (K.op i)ᴴ * toMatrix E * ((K.op i)ᴴ)ᴴ = 0
  rw [conjTranspose_conjTranspose, ← h.output i, conjTranspose_mul,
    Submodule.conjTranspose_projMatrix, Matrix.mul_assoc, Matrix.mul_assoc,
    ← Matrix.mul_assoc (toMatrix E), ← Matrix.mul_assoc (syndromeSpace M _).projMatrix,
    sandwich_zero_of_shift hH _ hne, Matrix.zero_mul, Matrix.mul_zero]

end KrausFamily
