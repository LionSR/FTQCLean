/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.ExtractionLimits.UnitaryShifts

/-!
# How much of one framed syndrome line can a channel contain?

Average the Kraus operators over normalizers acting on the reported input
sector and on the uncorrected output. This preserves their overlaps with
the target line. Each copy has energy at most the dimension of that sector.
The Gram entries of distinct copies are transfer coefficients.
-/

open Matrix Finset Pauli
open scoped Matrix.Norms.Frobenius

variable {ι B : Type} [Fintype ι] [DecidableEq ι] {M : B → Pauli ι} {C : StabCode ι}

/-- With redundant checks, inconsistent syndromes have zero-dimensional
space. This uses a basis of the same stabilizer, with no finiteness
assumption on the reported family. -/
theorem StabCode.IsGeneratedBy.syndromeSpace_eq_bot (hM : C.IsGeneratedBy M)
    {s : B → F2} (hs : s ∉ Set.range (syndrome M)) : syndromeSpace M s = ⊥ := by
  obtain ⟨G, hG⟩ := C.exists_isBasis
  rw [eq_bot_iff]
  intro ψ hψ
  rw [Submodule.mem_bot, ← Submodule.projMatrix_mulVec_of_mem _ hψ,
    ← Matrix.one_mulVec ψ, ← ClusterChannels.sum_projMatrix_syndromeSpace
      hG.isGeneratedBy.isHermitian hG.isGeneratedBy.commute, Matrix.sum_mulVec, Matrix.mulVec_sum]
  refine sum_eq_zero fun t _ => ?_
  obtain ⟨E, rfl⟩ := hG.exists_syndrome_eq t
  rw [hG.isGeneratedBy.syndromeSpace_syndrome, ← hM.syndromeSpace_syndrome]
  exact ClusterChannels.projMatrix_mulVec_eq_zero hM.isHermitian
    (fun he => hs ⟨E, he.symm⟩) (Submodule.projMatrix_mulVec_mem _ _)

theorem StabCode.IsGeneratedBy.finrank_syndromeSpace_le (hM : C.IsGeneratedBy M)
    (s : B → F2) : Module.finrank ℂ (syndromeSpace M s) ≤ 2 ^ C.numLogical := by
  by_cases hs : s ∈ Set.range (syndrome M)
  · obtain ⟨E, rfl⟩ := hs
    rw [hM.syndromeSpace_syndrome, StabCode.finrank_codeSpace, StabCode.numLogical_conj]
  rw [hM.syndromeSpace_eq_bot hs, finrank_bot]
  exact Nat.zero_le _

namespace KrausFamily

local notation "D" => Matrix (ι → F2) (ι → F2) ℂ

variable {K : KrausFamily (ι → F2) (ι → F2)}

private theorem frame_pair (s : B → F2) (F : Pauli ι) {E : Pauli ι}
    (he : syndrome M E = 0) (X : D) :
    hsPair (frameLine M s F)
      (twoSided (toMatrix (F * E * F⁻¹)) (toMatrix E * (syndromeSpace M s).projMatrix) X) =
    hsPair (frameLine M s F) X := by
  have h₁ : (toMatrix (F * E * F⁻¹))ᴴ * toMatrix F = toMatrix F * toMatrix E⁻¹ := by
    rw [conjTranspose_toMatrix, ← map_mul, ← map_mul]
    congr 1
    group
  have h₂ := conjugate_syndromeProjector M s E⁻¹
  rw [syndrome_inv, he, add_zero, conjTranspose_toMatrix, inv_inv] at h₂
  have hfix : twoSided (toMatrix (F * E * F⁻¹))ᴴ
      (toMatrix E * (syndromeSpace M s).projMatrix)ᴴ (frameLine M s F) = frameLine M s F := by
    rw [twoSided_apply, conjTranspose_conjTranspose, frameLine,
      ← Matrix.mul_assoc (toMatrix (F * E * F⁻¹))ᴴ, h₁,
      Matrix.mul_assoc (toMatrix F) (toMatrix E⁻¹), Matrix.mul_assoc (toMatrix F),
      ← Matrix.mul_assoc (toMatrix E⁻¹ * _), h₂, Submodule.projMatrix_mul_self]
  have h := hsPair_twoSided (toMatrix (F * E * F⁻¹))ᴴ
    (toMatrix E * (syndromeSpace M s).projMatrix)ᴴ (frameLine M s F) X
  rwa [conjTranspose_conjTranspose, conjTranspose_conjTranspose, hfix, eq_comm] at h

private theorem sector_energy (h : K.IsTP) (s : B → F2) (M : B → Pauli ι) (P E : Pauli ι) :
    (∑ i, ‖twoSided (toMatrix P) (toMatrix E * (syndromeSpace M s).projMatrix) (K.op i)‖ ^ 2)
      = (Module.finrank ℂ (syndromeSpace M s) : ℝ) := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_natCast]
  simp_rw [← hsPair_self]
  rw [sum_hsPair_twoSided, transfer, conjTranspose_toMatrix, ← map_mul, inv_mul_cancel,
    map_one, h.adjoint_one, Matrix.one_mul, conjTranspose_mul, conjTranspose_conjTranspose,
    conjTranspose_mul, Submodule.conjTranspose_projMatrix,
    Matrix.mul_assoc, ← Matrix.mul_assoc (toMatrix E)ᴴ, conjTranspose_toMatrix, ← map_mul,
    inv_mul_cancel, map_one, Matrix.one_mul, Submodule.projMatrix_mul_self,
    Submodule.trace_projMatrix]

/-- A single target line can capture only the fraction of nonvanishing
Gram entries of the shifted copies times its sector dimension. -/
theorem IsTP.frame_orbit {H : Type} [Fintype H] [Nonempty H]
    (h : K.IsTP) (hM : C.IsGeneratedBy M) (s : B → F2) (F : Pauli ι)
    (E : H → Pauli ι) (he : ∀ x, syndrome M (E x) = 0)
    (G : H → Finset H) {a : ℕ} (ha : ∀ x, (G x).card = a)
    (hz : ∀ x y, y ∉ G x →
      K.adjoint.map ((toMatrix (F * E x * F⁻¹))ᴴ * toMatrix (F * E y * F⁻¹)) = 0) :
    (Fintype.card H : ℝ) * (∑ i, lineWeight (frameLine M s F) (K.op i)) ≤
      a * (2 : ℝ) ^ C.numLogical := by
  let Y (x : H) := twoSided (toMatrix (F * E x * F⁻¹))
    (toMatrix (E x) * (syndromeSpace M s).projMatrix)
  refine lineWeight_sparse_gram _ _ (fun x i => Y x (K.op i)) ?_
    (fun x i => frame_pair s F (he x) (K.op i)) G ha ?_
  · intro x
    unfold Y
    rw [sector_energy h]
    exact_mod_cast hM.finrank_syndromeSpace_le s
  intro x y hy
  unfold Y
  rw [sum_hsPair_twoSided, transfer, hz x y hy, Matrix.zero_mul, trace_zero]

end KrausFamily
