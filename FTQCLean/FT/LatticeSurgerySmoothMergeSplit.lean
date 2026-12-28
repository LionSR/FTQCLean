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
* `LatticeSurgery.seamProjX_mulVec_smoothMerge_codeSpace`: **the smooth split on the physical
  qubits, with its frame.** For every state `ψ` in the code space of `surfaceMergeCode m` and
  every `X`-basis seam outcome `s`, `seamProjX m s *ᵥ ψ = joint (Z(f(s)) Φ) (H|s⟩)` with `Φ` in
  the smooth grown code of the two patches (`Z̄_R Z̄_L = +1`). This is the Hadamard dual of
  `seamProj_mulVec_roughMerge_codeSpace`.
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

/-! ### The smooth split on any merged code state, with its explicit `Z` frame -/

/-- `splitGlue` for the smooth merge register is `joint · (ancKet s)`. -/
theorem splitGlue_smooth_eq_joint (Ψ : (SurfaceQubit m ⊕ SurfaceQubit m → F2) → ℂ)
    (s : Fin m → F2) :
    splitGlue (Sum.inl ∘ Sum.inl) (Sum.inl ∘ Sum.inr) Sum.inr Ψ s = joint Ψ (ancKet s) := by
  funext y
  simp only [splitGlue, joint, ancKet, mul_ite, mul_one, mul_zero]
  split_ifs
  · congr 1
    funext q
    rcases q with q | q <;> rfl
  · rfl

/-- The `X` syndromes of a column prefix-sum frame string: `s i` on column `c₀`, `0` elsewhere. -/
theorem hgpHX_mulVec_colVec_seamPrefix (c₀ : Fin (m + 1)) (s : Fin m → F2) (i : Fin m)
    (c : Fin (m + 1)) :
    (hgpHX (openRepCheck m) (openRepCheck m) *ᵥ colVec m c₀ (seamPrefix m s)) (i, c) =
      if c = c₀ then s i else 0 := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type, colVec,
    Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero,
    hgpHX_apply_inl]
  have hrow : ∀ r : Fin (m + 1),
      ∑ c' : Fin (m + 1), (if c = c' then openRepCheck m i r else 0) *
        (if c' = c₀ then seamPrefix m s r else 0) =
      if c = c₀ then seamPrefix m s r * openRepCheck m i r else 0 := by
    intro r
    rw [Finset.sum_eq_single c]
    · by_cases h : c = c₀
      · subst h
        rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_left rfl, mul_comm]
      · rw [ite_eq_left rfl, ite_eq_right h, mul_zero, ite_eq_right h]
    · intro c' _ hc'
      rw [ite_eq_right (Ne.symm hc'), zero_mul]
    · intro h; exact absurd (Finset.mem_univ c) h
  simp_rw [hrow]
  by_cases h : c = c₀
  · simp only [h, ite_true]
    rw [sum_mul_openRepCheck_row, seamPrefix_castSucc_add_succ]
  · rw [ite_eq_right h]
    exact Finset.sum_eq_zero fun r _ => ite_eq_right h

/-- The `X` checks of the smooth merge read on the left patch: the patch `X` check plus the
seam ancilla on the right column. -/
theorem surfaceMergeHX_mulVec_inl (w : SurfaceMergeQubit m → F2) (i : Fin m) (c : Fin (m + 1)) :
    (surfaceMergeHX m *ᵥ w) (Sum.inl (i, c)) =
      (hgpHX (openRepCheck m) (openRepCheck m) *ᵥ (w ∘ (Sum.inl ∘ Sum.inl))) (i, c) +
        if c = Fin.last m then w (Sum.inr i) else 0 := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, surfaceMergeHX, Matrix.of_apply,
    zero_mul, Finset.sum_const_zero, add_zero, Function.comp_apply]
  congr 1
  by_cases hc : c = Fin.last m
  · subst hc
    simp only [and_true, ite_true]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [Ne.symm hj]
    · simp
  · simp [hc]

/-- The `X` checks of the smooth merge read on the right patch: the patch `X` check plus the
seam ancilla on the left column. -/
theorem surfaceMergeHX_mulVec_inr (w : SurfaceMergeQubit m → F2) (i : Fin m) (c : Fin (m + 1)) :
    (surfaceMergeHX m *ᵥ w) (Sum.inr (i, c)) =
      (hgpHX (openRepCheck m) (openRepCheck m) *ᵥ (w ∘ (Sum.inl ∘ Sum.inr))) (i, c) +
        if c = 0 then w (Sum.inr i) else 0 := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, surfaceMergeHX, Matrix.of_apply,
    zero_mul, Finset.sum_const_zero, zero_add, Function.comp_apply]
  congr 1
  by_cases hc : c = 0
  · subst hc
    simp only [and_true, ite_true]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [Ne.symm hj]
    · simp
  · simp [hc]

/-- **The `Z` frame clears the left patch** (Horsman et al., arXiv:1111.4022, §3): if `w`
commutes with the `X` checks of `surfaceMergeCode m`, then `w₁ + f_L(w|_anc)` commutes with the
`X` checks of `surfaceCode m`. -/
theorem smooth_left_add_frame_mem {w : SurfaceMergeQubit m → F2}
    (hw : w ∈ (surfaceMergeCode m).C_X.dual) :
    w ∘ (Sum.inl ∘ Sum.inl) + colVec m (Fin.last m) (seamPrefix m (w ∘ Sum.inr)) ∈
      (surfaceCode m).C_X.dual := by
  rw [surfaceMergeCode, CSSCode.ofCheck_C_X, LinearCode.dual_ofGenerator,
    LinearCode.mem_ofCheck] at hw
  rw [surfaceCode, CSSCode.hgp, CSSCode.ofCheck_C_X, LinearCode.dual_ofGenerator,
    LinearCode.mem_ofCheck]
  funext ⟨i, c⟩
  rw [Matrix.mulVec_add, Pi.add_apply, Pi.zero_apply, hgpHX_mulVec_colVec_seamPrefix]
  have h0 := congrFun hw (Sum.inl (i, c))
  rw [surfaceMergeHX_mulVec_inl, Pi.zero_apply] at h0
  have h1 : (hgpHX (openRepCheck m) (openRepCheck m) *ᵥ (w ∘ (Sum.inl ∘ Sum.inl))) (i, c) =
      if c = Fin.last m then w (Sum.inr i) else 0 := CharTwo.add_eq_zero.mp h0
  rw [h1]
  exact CharTwo.add_self_eq_zero _

/-- **The `Z` frame clears the right patch** (Horsman et al., arXiv:1111.4022, §3): if `w`
commutes with the `X` checks of `surfaceMergeCode m`, then `w₂ + f_R(w|_anc)` commutes with the
`X` checks of `surfaceCode m`. -/
theorem smooth_right_add_frame_mem {w : SurfaceMergeQubit m → F2}
    (hw : w ∈ (surfaceMergeCode m).C_X.dual) :
    w ∘ (Sum.inl ∘ Sum.inr) + colVec m 0 (seamPrefix m (w ∘ Sum.inr)) ∈
      (surfaceCode m).C_X.dual := by
  rw [surfaceMergeCode, CSSCode.ofCheck_C_X, LinearCode.dual_ofGenerator,
    LinearCode.mem_ofCheck] at hw
  rw [surfaceCode, CSSCode.hgp, CSSCode.ofCheck_C_X, LinearCode.dual_ofGenerator,
    LinearCode.mem_ofCheck]
  funext ⟨i, c⟩
  rw [Matrix.mulVec_add, Pi.add_apply, Pi.zero_apply, hgpHX_mulVec_colVec_seamPrefix]
  have h0 := congrFun hw (Sum.inr (i, c))
  rw [surfaceMergeHX_mulVec_inr, Pi.zero_apply] at h0
  have h1 : (hgpHX (openRepCheck m) (openRepCheck m) *ᵥ (w ∘ (Sum.inl ∘ Sum.inr))) (i, c) =
      if c = 0 then w (Sum.inr i) else 0 := CharTwo.add_eq_zero.mp h0
  rw [h1]
  exact CharTwo.add_self_eq_zero _

/-- The smooth grown code of the two planar patches with `Z̄_R Z̄_L = +1` adjoined. -/
noncomputable def smoothGrownCode : StabCode (SurfaceQubit m ⊕ SurfaceQubit m) :=
  mergeStab (surfaceLogicalBlock m).code (surfaceLogicalBlockLeft m).code
    (zzOp (surfaceLogicalBlock m) (surfaceLogicalBlockLeft m))
    (zzOp_isHermitian _ _) (zzOp_mem_normalizer _ _) (zzOp_toSymp_notMem_hat _ _) 0

/-- `joint` is additive in the first argument. -/
private theorem joint_add_left {ι α : Type*} (Ψ Ψ' : (ι → F2) → ℂ) (φ : (α → F2) → ℂ) :
    joint (Ψ + Ψ') φ = joint Ψ φ + joint Ψ' φ := by
  funext y; simp [joint, add_mul]

/-- `joint` is homogeneous in the first argument. -/
private theorem joint_smul_left {ι α : Type*} (c : ℂ) (Ψ : (ι → F2) → ℂ) (φ : (α → F2) → ℂ) :
    joint (c • Ψ) φ = c • joint Ψ φ := by
  funext y; simp [joint, mul_assoc]

/-- `joint` of zero on the left is zero. -/
private theorem joint_zero_left {ι α : Type*} (φ : (α → F2) → ℂ) :
    joint (0 : (ι → F2) → ℂ) φ = 0 := by
  funext y; simp [joint]

/-- The frame-corrected patch state of the smooth split for a representative `w`. -/
noncomputable def smoothSplitPatchState (w : SurfaceMergeQubit m → F2) :
    (SurfaceQubit m ⊕ SurfaceQubit m → F2) → ℂ :=
  (2 : ℂ) • (Pauli.measProj (zzOp (surfaceLogicalBlock m) (surfaceLogicalBlockLeft m)) 0 *ᵥ
    tensorSum
      (Clifford.transversalH (SurfaceQubit m) *ᵥ (surfaceCode m).dual.cosetState
        (w ∘ (Sum.inl ∘ Sum.inl) + colVec m (Fin.last m) (seamPrefix m (w ∘ Sum.inr))))
      (Clifford.transversalH (SurfaceQubit m) *ᵥ (surfaceCode m).dual.cosetState
        (w ∘ (Sum.inl ∘ Sum.inr) + colVec m 0 (seamPrefix m (w ∘ Sum.inr)))))

/-- The frame-corrected patch state of the smooth split lies in `smoothGrownCode m`. -/
theorem smoothSplitPatchState_mem {w : SurfaceMergeQubit m → F2}
    (hw : w ∈ (surfaceMergeCode m).C_X.dual) :
    smoothSplitPatchState m w ∈ (smoothGrownCode m).codeSpace :=
  Submodule.smul_mem _ _ (measProj_maps_to_mergeStab _ _ _ _ _ _ 0
    (tensorSum_mem_codeSpace_sumBlock
      (transversalH_mulVec_cosetState_mem_codeSpace _ (smooth_left_add_frame_mem m hw))
      (transversalH_mulVec_cosetState_mem_codeSpace _ (smooth_right_add_frame_mem m hw))))

/-- **The smooth split of a Hadamard-basis merged codeword, with its `Z` frame.** -/
theorem seamProjX_mulVec_smoothMerge_frame (u w : SurfaceMergeQubit m → F2)
    (hw : w - u ∈ (surfaceMergeCode m).C_Z) :
    seamProjX m (w ∘ Sum.inr) *ᵥ
        (Clifford.transversalH (SurfaceMergeQubit m) *ᵥ (surfaceMergeCode m).dual.cosetState u) =
      joint (Pauli.toMatrix (smoothSeamFrame m (w ∘ Sum.inr)) *ᵥ smoothSplitPatchState m w)
        (Clifford.transversalH (Fin m) *ᵥ ancKet (w ∘ Sum.inr)) := by
  let fL := colVec m (Fin.last m) (seamPrefix m (w ∘ Sum.inr))
  let fR := colVec m 0 (seamPrefix m (w ∘ Sum.inr))
  let wL := w ∘ (Sum.inl ∘ Sum.inl) + fL
  let wR := w ∘ (Sum.inl ∘ Sum.inr) + fR
  rw [seamProjX_mulVec_smoothMerge m u w hw, splitGlue_smooth_eq_joint,
    transversalH_mulVec_joint, smoothSplitPatchState]
  refine congrArg (fun X => joint X (Clifford.transversalH (Fin m) *ᵥ ancKet (w ∘ Sum.inr))) ?_
  have hfactor :
      (∑ κ : F2, tensorSum
        ((surfaceCode m).dual.cosetState (w ∘ (Sum.inl ∘ Sum.inl) + κ • surfaceZLogRight m))
        ((surfaceCode m).dual.cosetState (w ∘ (Sum.inl ∘ Sum.inr) + κ • surfaceZLogLeft m))) =
      Pauli.toMatrix (Pauli.ofX (Sum.elim fL fR)) *ᵥ
        (∑ κ : F2, tensorSum
          ((surfaceCode m).dual.cosetState (wL + κ • surfaceZLogRight m))
          ((surfaceCode m).dual.cosetState (wR + κ • surfaceZLogLeft m))) := by
    rw [Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun κ _ => ?_
    have hbp : Pauli.ofX (Sum.elim fL fR) = blockPauli (Pauli.ofX fL) (Pauli.ofX fR) := by
      ext1
      · funext q; cases q <;> rfl
      · funext q; cases q <;> rfl
      · rfl
    rw [hbp, toMatrix_blockPauli_mulVec_tensorSum,
      CSSCode.toMatrix_ofX_mulVec_cosetState, CSSCode.toMatrix_ofX_mulVec_cosetState]
    have e : ∀ {ι : Type} (a f v : ι → F2), a + f + v + f = a + v := fun a f v => by
      rw [add_right_comm, add_assoc a f f, F2.vec_add_self, add_zero]
    simp only [wL, wR, e]
  rw [hfactor, Matrix.mulVec_mulVec, transversalH_mul_ofX, ← Matrix.mulVec_mulVec]
  refine congrArg (Pauli.toMatrix (smoothSeamFrame m (w ∘ Sum.inr)) *ᵥ ·) ?_
  rw [sum_tensorSum_cosetState_eq_measProj, Matrix.mulVec_smul]
  refine congrArg ((2 : ℂ) • ·) ?_
  have hxx : blockPauli (Pauli.ofX (surfaceZLogRight m)) (Pauli.ofX (surfaceZLogLeft m)) =
      Pauli.ofX (Sum.elim (surfaceZLogRight m) (surfaceZLogLeft m)) := by
    ext1
    · funext q; cases q <;> rfl
    · funext q; cases q <;> rfl
    · rfl
  have hzz : zzOp (surfaceLogicalBlock m) (surfaceLogicalBlockLeft m) =
      Pauli.ofZ (Sum.elim (surfaceZLogRight m) (surfaceZLogLeft m)) :=
    blockPauli_ofZ_ofZ _ _
  rw [hxx, hzz, Matrix.mulVec_mulVec, ← measProj_ofZ_mul_transversalH, ← Matrix.mulVec_mulVec]
  refine congrArg (Pauli.measProj (Pauli.ofZ (Sum.elim (surfaceZLogRight m)
    (surfaceZLogLeft m))) 0 *ᵥ ·) ?_
  exact transversalH_mulVec_joint _ _

/-- **The smooth split on the physical qubits, with its `Z` frame** (Horsman et al.,
arXiv:1111.4022, §3; the Hadamard dual of `seamProj_mulVec_roughMerge_codeSpace`). For every
state `ψ` of the code space of `surfaceMergeCode m` and every `X`-basis seam outcome `s`, reading
the seam ancillas in the `X` basis with outcome `s` leaves `H|s⟩` on the seam and
`Z(f(s)) Φ` on the two patches, with `f(s) = smoothSeamFrame m s` and `Φ` a code state of
`smoothGrownCode m` (the two planar patches with `Z̄_R Z̄_L = +1`). -/
theorem seamProjX_mulVec_smoothMerge_codeSpace (s : Fin m → F2)
    {ψ : (SurfaceMergeQubit m → F2) → ℂ} (hψ : ψ ∈ (surfaceMergeCode m).toStabCode.codeSpace) :
    ∃ Φ ∈ (smoothGrownCode m).codeSpace,
      seamProjX m s *ᵥ ψ =
        joint (Pauli.toMatrix (smoothSeamFrame m s) *ᵥ Φ)
          (Clifford.transversalH (Fin m) *ᵥ ancKet s) := by
  rw [← span_transversalH_cosetState_eq_codeSpace] at hψ
  induction hψ using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨u, hu, rfl⟩ := hx
    by_cases h : ∃ w, w - u ∈ (surfaceMergeCode m).C_Z ∧ w ∘ Sum.inr = s
    · obtain ⟨w, hw, rfl⟩ := h
      have hw_dual : w ∈ (surfaceMergeCode m).C_X.dual := by
        have h1 := (surfaceMergeCode m).C_X.dual.add_mem hu ((surfaceMergeCode m).dual.orth hw)
        rwa [add_sub_cancel] at h1
      exact ⟨smoothSplitPatchState m w, smoothSplitPatchState_mem m hw_dual,
        seamProjX_mulVec_smoothMerge_frame m u w hw⟩
    · push Not at h
      refine ⟨0, Submodule.zero_mem _, ?_⟩
      have hU := Clifford.transversalH_mem_unitaryGroup (ι := SurfaceMergeQubit m)
      rw [seamProjX, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc,
        ← Matrix.star_eq_conjTranspose, (Matrix.mem_unitaryGroup_iff').1 hU, Matrix.mul_one,
        ← Matrix.mulVec_mulVec,
        CSSCode.seamProj_mulVec_cosetState_eq_zero (C := (surfaceMergeCode m).dual) _ _ _ h,
        Matrix.mulVec_zero, Matrix.mulVec_zero, joint_zero_left]
  | zero => exact ⟨0, Submodule.zero_mem _, by
      rw [Matrix.mulVec_zero, Matrix.mulVec_zero, joint_zero_left]⟩
  | add x y _ _ hx hy =>
    obtain ⟨Φx, hΦx, ex⟩ := hx
    obtain ⟨Φy, hΦy, ey⟩ := hy
    exact ⟨Φx + Φy, Submodule.add_mem _ hΦx hΦy, by
      rw [Matrix.mulVec_add, ex, ey, Matrix.mulVec_add, joint_add_left]⟩
  | smul c x _ hx =>
    obtain ⟨Φ, hΦ, e⟩ := hx
    exact ⟨c • Φ, Submodule.smul_mem _ c hΦ, by
      rw [Matrix.mulVec_smul, e, Matrix.mulVec_smul, joint_smul_left]⟩

end LatticeSurgery
