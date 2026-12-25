/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.LatticeSurgeryMultiStrip
import FTQCLean.FT.LatticeSurgerySmoothSeam

/-!
# The smooth merge and split of planar patches, composed, with the `Z` frame

Horsman, Fowler, Devitt and Van Meter, *Surface code quantum computing by lattice surgery*
(arXiv:1111.4022, §3) merge two planar patches along their smooth boundaries: the seam ancillas
start in `|+⟩`, the new seam faces (`Z` checks) are measured, and the split reads the seam
ancillas in the `X` basis. This is the Hadamard dual of the rough merge and split composed in
`LatticeSurgery.roughMergeSplit`.

The new `Z` check `r` of the smooth merge `surfaceMergeCode m` is `Z` on the qubit `(r, m)` of
the left patch, on the qubit `(r, 0)` of the right patch, and on the seam ancillas `r - 1`, `r`
(`surfaceMergeHZ_row_inr`). Its seam part is the strip check `stripAnc m r` of
`FTQCLean.FT.LatticeSurgeryMulti`, so the composed merge and split is an instance of the generic
`LatticeSurgery.stripMerge_split_Z`, with no new seam computation; the data parts sum to
`Z̄_R ⊗ Z̄_L` (`sum_smoothSeamData`), and the prefix-weighted sum gives the frame
(`sum_smul_smoothSeamData`).

## Main declarations

* `LatticeSurgery.smoothSeamData`, `LatticeSurgery.surfaceMergeHZ_row_inr`: the new checks.
* `LatticeSurgery.smoothSeamFrame s`: **the frame**, the `Z` strings with value
  `∑_{j < r} s_j` at row `r` of the right column of the left patch and of the left column of the
  right patch.
* `LatticeSurgery.smoothMergeSplit`: **merge and split composed.** For every patch state `ψ`,
  seam outcomes `t` (merge) and `s` (split), the final state is
  `2^{-m} (-1)^{∑_r P_s(r) t_r} (Z(f(s)) Π^{Z̄_R Z̄_L}_{∑ t} ψ) ⊗ H|s⟩`.
* `LatticeSurgery.smoothMergeSplit_mem_grownCode`: for patch code states the factor
  `Π^{Z̄_R Z̄_L}_{∑ t} (ψ₁ ⊗ ψ₂)` lies in the code of the two patches with `Z̄_R Z̄_L` added with
  outcome `∑_r t_r`.
-/

open Finset Matrix

namespace LatticeSurgery

open CSSCode AncillaMeas

variable (m : ℕ)

/-- The data part of the new `Z` check `r` of the smooth merge: `Z` on the qubit `(r, m)` of the
left patch and on the qubit `(r, 0)` of the right patch (Horsman et al., arXiv:1111.4022, §3;
the check matrix `surfaceMergeHZ`). -/
def smoothSeamData (r : Fin (m + 1)) : SurfaceQubit m ⊕ SurfaceQubit m → F2 :=
  Sum.elim (colVec m (Fin.last m) (Pi.single r 1)) (colVec m 0 (Pi.single r 1))

/-- The new `Z` check `r` of the smooth merge is its data part on the two patches and the strip
check `stripAnc m r` on the seam ancillas (Horsman et al., arXiv:1111.4022, §3). -/
theorem surfaceMergeHZ_row_inr (r : Fin (m + 1)) :
    (surfaceMergeHZ m).row (Sum.inr r) = Sum.elim (smoothSeamData m r) (stripAnc m r) := by
  funext q
  rcases q with ((⟨r', c⟩ | ⟨i, j⟩) | (⟨r', c⟩ | ⟨i, j⟩)) | i
  · by_cases hc : c = Fin.last m <;>
      simp [surfaceMergeHZ, smoothSeamData, colVec, hc, Pi.single_apply, eq_comm]
  · simp [surfaceMergeHZ, smoothSeamData, colVec]
  · by_cases hc : c = 0 <;>
      simp [surfaceMergeHZ, smoothSeamData, colVec, hc, Pi.single_apply, eq_comm]
  · simp [surfaceMergeHZ, smoothSeamData, colVec]
  · simp only [Matrix.row, surfaceMergeHZ, Matrix.of_apply, Sum.elim_inr, openRepCheck,
      stripAnc, Fin.ext_iff]
    split_ifs <;> first | rfl | (exfalso; omega)

/-- **A combination of the data parts of the new checks** is the `Z` string with the
coefficients along the right column of the left patch and the left column of the right patch. -/
theorem sum_smul_smoothSeamData (κ : Fin (m + 1) → F2) :
    ∑ r, κ r • smoothSeamData m r =
      Sum.elim (colVec m (Fin.last m) κ) (colVec m 0 κ) := by
  funext q
  rcases q with (⟨r', c⟩ | ⟨i, j⟩) | (⟨r', c⟩ | ⟨i, j⟩) <;>
    simp [smoothSeamData, colVec, Finset.sum_apply, Pi.single_apply, apply_ite] <;>
    split_ifs <;> simp_all

/-- The data parts of the new checks sum to the joint logical `Z̄_R ⊗ Z̄_L` (Horsman et al.,
arXiv:1111.4022, §3: the product of the new checks is the measured operator). -/
theorem sum_smoothSeamData :
    ∑ r, smoothSeamData m r = Sum.elim (surfaceZLogRight m) (surfaceZLogLeft m) := by
  have h := sum_smul_smoothSeamData m (fun _ => 1)
  simp only [one_smul] at h
  rw [h, colVec_last_const, colVec_zero_const, one_smul, one_smul]

/-- `Z(a) ⊗ Z(b) = Z(a ⊕ b)`. -/
theorem blockPauli_ofZ_ofZ {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] (a : ι₁ → F2)
    (b : ι₂ → F2) :
    blockPauli (Pauli.ofZ a) (Pauli.ofZ b) = (Pauli.ofZ (Sum.elim a b) : Pauli (ι₁ ⊕ ι₂)) := by
  ext1
  · funext j; cases j <;> rfl
  · funext j; cases j <;> rfl
  · rfl

/-- **The Pauli frame of the smooth split** for the seam outcome `s`: the `Z` strings with value
`seamPrefix s r = ∑_{j < r} s_j` at row `r` of the right column of the left patch and of the
left column of the right patch (Horsman et al., arXiv:1111.4022, §3). -/
noncomputable def smoothSeamFrame (s : Fin m → F2) : Pauli (SurfaceQubit m ⊕ SurfaceQubit m) :=
  Pauli.ofZ (Sum.elim (colVec m (Fin.last m) (seamPrefix m s)) (colVec m 0 (seamPrefix m s)))

/-- **Smooth merge and split of two planar patches, composed: the logical `Z̄ Z̄` measurement
with its frame.** For every state `ψ` of the two patches, with the `m` seam ancillas in `|+⟩`,
the `m + 1` new `Z` checks of `surfaceMergeCode m` measured with outcomes `t` (the merge) and the
seam ancillas read in the `X` basis with outcome `s` (the split, `seamProjX`), the final state is
`2^{-m} (-1)^{∑_r P_s(r) t_r} (Z(f(s)) Π^{Z̄_R Z̄_L}_{∑ t} ψ) ⊗ H|s⟩`, where `f(s)` is the frame
`smoothSeamFrame s` and `P_s = seamPrefix s`. So the composed merge and split is the logical
`Z̄ Z̄` measurement with outcome the parity of the seam outcomes, followed by the Pauli frame
`Z(f(s))` (Horsman et al., arXiv:1111.4022, §3; the Hadamard dual of `roughMergeSplit`). -/
theorem smoothMergeSplit (t : Fin (m + 1) → F2) (s : Fin m → F2)
    (ψ : (SurfaceQubit m ⊕ SurfaceQubit m → F2) → ℂ) :
    seamProjX m s *ᵥ
        (AncillaMeas.synProj (fun r => Pauli.ofZ ((surfaceMergeHZ m).row (Sum.inr r))) t *ᵥ
          joint ψ (Clifford.transversalH (Fin m) *ᵥ ancKet 0)) =
      ((1 / 2 : ℂ) ^ m * (-1 : ℂ) ^ (∑ r, seamPrefix m s r * t r).val) •
        joint (Pauli.toMatrix (smoothSeamFrame m s) *ᵥ
          (Pauli.measProj (zzOp (surfaceLogicalBlock m) (surfaceLogicalBlockLeft m))
            (∑ r, t r) *ᵥ ψ))
          (Clifford.transversalH (Fin m) *ᵥ ancKet s) := by
  have h := stripMerge_split_Z m (smoothSeamData m) t s ψ
  simp only [← surfaceMergeHZ_row_inr, sum_smul_smoothSeamData, sum_smoothSeamData] at h
  have hc : (1 / 2 : ℂ) ^ (m + 1) * 2 = (1 / 2 : ℂ) ^ m := by
    rw [pow_succ, mul_assoc]; norm_num
  rw [hc] at h
  have hz : zzOp (surfaceLogicalBlock m) (surfaceLogicalBlockLeft m) =
      Pauli.ofZ (Sum.elim (surfaceZLogRight m) (surfaceZLogLeft m)) :=
    blockPauli_ofZ_ofZ _ _
  rw [hz]
  exact h

/-- The patch factor of `smoothMergeSplit` for patch code states is a code state of the two
patches with `Z̄_R Z̄_L = (-1)^{∑ t}` added (Horsman et al., arXiv:1111.4022, §3, eq. mnb). -/
theorem smoothMergeSplit_mem_grownCode (t : Fin (m + 1) → F2)
    {ψ₁ ψ₂ : (SurfaceQubit m → F2) → ℂ} (h₁ : ψ₁ ∈ (surfaceCode m).toStabCode.codeSpace)
    (h₂ : ψ₂ ∈ (surfaceCode m).toStabCode.codeSpace) :
    Pauli.measProj (zzOp (surfaceLogicalBlock m) (surfaceLogicalBlockLeft m)) (∑ r, t r) *ᵥ
        tensorSum ψ₁ ψ₂ ∈
      (mergeStab (surfaceLogicalBlock m).code (surfaceLogicalBlockLeft m).code
        (zzOp (surfaceLogicalBlock m) (surfaceLogicalBlockLeft m))
        (zzOp_isHermitian _ _) (zzOp_mem_normalizer _ _) (zzOp_toSymp_notMem_hat _ _)
        (∑ r, t r)).codeSpace :=
  measProj_maps_to_mergeStab _ _ _ _ _ _ _ (tensorSum_mem_codeSpace_sumBlock h₁ h₂)

end LatticeSurgery
