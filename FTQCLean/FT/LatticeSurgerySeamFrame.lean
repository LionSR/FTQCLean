/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.LatticeSurgerySeam

/-!
# The Pauli frame of the rough split and the grown code on the physical qubits

draft
-/

open Finset Matrix

namespace LatticeSurgery

open CSSCode

/-! ### The local form of the `Z` checks of an open hypergraph product -/

/-- The `Z` check `(r, j)` of `CSSCode.hgp (openRepCheck a) (openRepCheck b)` reads the two
horizontal qubits `(r, j)`, `(r, j + 1)` and the vertical qubits above and below
(Horsman et al., arXiv:1111.4022, Fig. 6: a face of the planar code). -/
theorem hgpHZ_openRep_mulVec_apply (a b : ℕ)
    (v : (Fin (a + 1) × Fin (b + 1)) ⊕ (Fin a × Fin b) → F2) (r : Fin (a + 1)) (j : Fin b) :
    (hgpHZ (openRepCheck a) (openRepCheck b) *ᵥ v) (r, j) =
      v (.inl (r, j.castSucc)) + v (.inl (r, j.succ)) +
      ((if 0 < r.val then ext0 (fun i => v (.inr (i, j))) (r.val - 1) else 0) +
        (if r.val < a then ext0 (fun i => v (.inr (i, j))) r.val else 0)) := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
    hgpHZ_apply_inl, hgpHZ_apply_inr]
  congr 1
  · rw [Finset.sum_eq_single r]
    · simp only [ite_true]
      rw [← sum_mul_openRepCheck_row b (fun c => v (.inl (r, c))) j]
      exact Finset.sum_congr rfl fun c _ => mul_comm _ _
    · intro x _ hx; simp [Ne.symm hx]
    · simp
  · rw [← sum_mul_openRepCheck a (ext0 fun i => v (.inr (i, j))) r]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single j]
    · simp [mul_comm]
    · intro k _ hk; simp [Ne.symm hk]
    · simp

variable (m : ℕ)

/-! ### The frame -/

/-- The prefix sum `∑_{j < c} s_j` of the seam outcomes, the value of the frame string at column
`c` (Horsman et al., arXiv:1111.4022, §3: the seam outcomes are the syndromes of the faces
next to the seam, and a string along the boundary row clears them). -/
def seamPrefix (s : Fin m → F2) (c : Fin (m + 1)) : F2 :=
  ∑ k : Fin m, if k.val < c.val then s k else 0

/-- Two neighbouring prefix sums differ by one outcome. -/
theorem seamPrefix_castSucc_add_succ (s : Fin m → F2) (j : Fin m) :
    seamPrefix m s j.castSucc + seamPrefix m s j.succ = s j := by
  rw [seamPrefix, seamPrefix, ← Finset.sum_add_distrib, Finset.sum_eq_single j]
  · simp
  · intro k _ hk
    have hk' : k.val ≠ j.val := fun e => hk (Fin.ext e)
    simp only [Fin.val_castSucc, Fin.val_succ]
    by_cases h : k.val < j.val
    · simp [h, show k.val < j.val + 1 by omega, CharTwo.add_self_eq_zero]
    · simp [h, show ¬ k.val < j.val + 1 by omega]
  · simp

/-- **The frame on the top patch.** The `X` string on the bottom row (`r = m`) of the top patch
with value `seamPrefix s c` at column `c`. Its only nonzero face syndromes are `s_j` at the faces
`(m, j)` of the bottom row (`syndrome_seamFrameTop`). -/
def seamFrameTop (s : Fin m → F2) : SurfaceQubit m → F2 :=
  Sum.elim (fun p => if p.1 = Fin.last m then seamPrefix m s p.2 else 0) 0

/-- **The frame on the bottom patch.** The `X` string on the top row (`r = 0`) of the bottom
patch with value `seamPrefix s c` at column `c`. -/
def seamFrameBot (s : Fin m → F2) : SurfaceQubit m → F2 :=
  Sum.elim (fun p => if p.1 = 0 then seamPrefix m s p.2 else 0) 0

/-- The face syndromes of the top frame: `s_j` on the faces of the bottom row, `0` elsewhere. -/
theorem syndrome_seamFrameTop (s : Fin m → F2) (r : Fin (m + 1)) (j : Fin m) :
    (hgpHZ (openRepCheck m) (openRepCheck m) *ᵥ seamFrameTop m s) (r, j) =
      if r = Fin.last m then s j else 0 := by
  rw [hgpHZ_openRep_mulVec_apply]
  by_cases h : r = Fin.last m
  · simp [seamFrameTop, ext0, h, seamPrefix_castSucc_add_succ]
  · simp [seamFrameTop, ext0, h]

/-- The face syndromes of the bottom frame: `s_j` on the faces of the top row, `0` elsewhere. -/
theorem syndrome_seamFrameBot (s : Fin m → F2) (r : Fin (m + 1)) (j : Fin m) :
    (hgpHZ (openRepCheck m) (openRepCheck m) *ᵥ seamFrameBot m s) (r, j) =
      if r = 0 then s j else 0 := by
  rw [hgpHZ_openRep_mulVec_apply]
  by_cases h : r = 0
  · simp [seamFrameBot, ext0, h, seamPrefix_castSucc_add_succ]
  · simp [seamFrameBot, ext0, h]

/-- The face syndromes of the top patch of a configuration of the merged patch are the merged
face syndromes, except at the faces of the bottom row, which also read the seam qubit below
(Horsman et al., arXiv:1111.4022, Fig. 6). -/
theorem syndrome_embTop (w : RoughQubit m → F2) (r : Fin (m + 1)) (j : Fin m) :
    (hgpHZ (openRepCheck m) (openRepCheck m) *ᵥ (w ∘ embTop m)) (r, j) =
      (hgpHZ (openRepCheck (2 * m + 1)) (openRepCheck m) *ᵥ w) (⟨r.val, by omega⟩, j) +
        if r = Fin.last m then w (seam m j) else 0 := by
  rw [hgpHZ_openRep_mulVec_apply, hgpHZ_openRep_mulVec_apply]
  have hr := r.isLt
  by_cases h : r = Fin.last m
  · subst h
    simp only [Fin.val_last, ite_true]
    by_cases h0 : 0 < m
    · simp [ext0, embTop, seam, h0, show m - 1 < m by omega, show m < 2 * m + 1 by omega,
        show m - 1 < 2 * m + 1 by omega]
      ring_nf
      simp [show (2 : F2) = 0 from rfl]
    · exact absurd j.isLt (by omega)
  · have hlt : r.val < m := by
      rcases Nat.lt_or_ge r.val m with h' | h'
      · exact h'
      · exact absurd (Fin.ext (by simp; omega)) h
    simp only [h, ite_false, add_zero]
    simp [ext0, embTop, hlt, show r.val < 2 * m + 1 by omega,
      show r.val - 1 < m by omega, show r.val - 1 < 2 * m + 1 by omega]

/-- The face syndromes of the bottom patch of a configuration of the merged patch are the
merged face syndromes, except at the faces of the top row, which also read the seam qubit
above (Horsman et al., arXiv:1111.4022, Fig. 6). -/
theorem syndrome_embBot (w : RoughQubit m → F2) (r : Fin (m + 1)) (j : Fin m) :
    (hgpHZ (openRepCheck m) (openRepCheck m) *ᵥ (w ∘ embBot m)) (r, j) =
      (hgpHZ (openRepCheck (2 * m + 1)) (openRepCheck m) *ᵥ w) (⟨r.val + (m + 1), by omega⟩, j) +
        if r = 0 then w (seam m j) else 0 := by
  rw [hgpHZ_openRep_mulVec_apply, hgpHZ_openRep_mulVec_apply]
  have hr := r.isLt
  by_cases h : r = 0
  · have hm : 0 < m := by have := j.isLt; omega
    simp only [h, ite_true]
    simp [ext0, embBot, seam, hm, show m ≤ 2 * m by omega, show m < 2 * m by omega]
    ring_nf
    simp [show (2 : F2) = 0 from rfl]
  · have hpos : 0 < r.val := by
      rcases Nat.eq_zero_or_pos r.val with h' | h'
      · exact absurd (Fin.ext h') h
      · exact h'
    simp only [h, ite_false, add_zero]
    have e : r.val - 1 + (m + 1) = r.val + m := by omega
    simp [ext0, embBot, hpos, e, show r.val - 1 < m by omega, show r.val + m ≤ 2 * m by omega,
      show r.val + (m + 1) ≤ 2 * m ↔ r.val < m by omega]

/-- Membership in the dual of the `Z` checks of the patch, through the face syndromes. -/
theorem mem_surfaceCode_C_Z_dual_iff (v : SurfaceQubit m → F2) :
    v ∈ (surfaceCode m).C_Z.dual ↔ hgpHZ (openRepCheck m) (openRepCheck m) *ᵥ v = 0 := by
  rw [surfaceCode, CSSCode.hgp, CSSCode.ofCheck_C_Z, LinearCode.dual_ofGenerator,
    LinearCode.mem_ofCheck]

/-- Membership in the dual of the `Z` checks of the merged patch, through the face syndromes. -/
theorem mem_roughMergeCode_C_Z_dual_iff (v : RoughQubit m → F2) :
    v ∈ (roughMergeCode m).C_Z.dual ↔
      hgpHZ (openRepCheck (2 * m + 1)) (openRepCheck m) *ᵥ v = 0 := by
  rw [roughMergeCode, CSSCode.hgp, CSSCode.ofCheck_C_Z, LinearCode.dual_ofGenerator,
    LinearCode.mem_ofCheck]

/-- **The frame clears the top patch.** If `w` commutes with the `Z` checks of the merged patch
(for instance a representative of a merged codeword), then its top part, corrected by the frame
string `seamFrameTop (w|_seam)`, commutes with the `Z` checks of the top patch
(Horsman et al., arXiv:1111.4022, §3: after the split the seam outcomes are the syndromes of
the faces along the cut). -/
theorem embTop_add_seamFrameTop_mem {w : RoughQubit m → F2}
    (hw : w ∈ (roughMergeCode m).C_Z.dual) :
    w ∘ embTop m + seamFrameTop m (w ∘ seam m) ∈ (surfaceCode m).C_Z.dual := by
  rw [mem_roughMergeCode_C_Z_dual_iff] at hw
  rw [mem_surfaceCode_C_Z_dual_iff]
  funext ⟨r, j⟩
  rw [Matrix.mulVec_add, Pi.add_apply, syndrome_embTop, syndrome_seamFrameTop, hw]
  by_cases h : r = Fin.last m
  · simp [h, CharTwo.add_self_eq_zero]
  · simp [h]

/-- **The frame clears the bottom patch.** The bottom analogue of
`embTop_add_seamFrameTop_mem` (Horsman et al., arXiv:1111.4022, §3). -/
theorem embBot_add_seamFrameBot_mem {w : RoughQubit m → F2}
    (hw : w ∈ (roughMergeCode m).C_Z.dual) :
    w ∘ embBot m + seamFrameBot m (w ∘ seam m) ∈ (surfaceCode m).C_Z.dual := by
  rw [mem_roughMergeCode_C_Z_dual_iff] at hw
  rw [mem_surfaceCode_C_Z_dual_iff]
  funext ⟨r, j⟩
  rw [Matrix.mulVec_add, Pi.add_apply, syndrome_embBot, syndrome_seamFrameBot, hw]
  by_cases h : r = 0
  · simp [h, CharTwo.add_self_eq_zero]
  · simp [h]

/-! ### The grown code on the physical qubits -/

section Grown

variable {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]

omit [Fintype ι₁] [Fintype ι₂] in
private theorem univ_F2 : (Finset.univ : Finset F2) = {0, 1} := by decide

/-- The `X̄ X̄`-symmetrized product of two coset states is twice the projection of their product
onto the `+1` eigenspace of `X(x₁) ⊗ X(x₂)` (Horsman et al., arXiv:1111.4022, §3, eq. mnb). -/
theorem sum_tensorSum_cosetState_eq_measProj (C₁ : CSSCode ι₁) (C₂ : CSSCode ι₂)
    (x₁ a : ι₁ → F2) (x₂ b : ι₂ → F2) :
    ∑ κ : F2, tensorSum (C₁.cosetState (a + κ • x₁)) (C₂.cosetState (b + κ • x₂)) =
      (2 : ℂ) • (Pauli.measProj (blockPauli (Pauli.ofX x₁) (Pauli.ofX x₂)) 0 *ᵥ
        tensorSum (C₁.cosetState a) (C₂.cosetState b)) := by
  rw [univ_F2, Finset.sum_pair (show (0 : F2) ≠ 1 by decide), Pauli.measProj,
    Pauli.signed_zero, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec,
    toMatrix_blockPauli_mulVec_tensorSum, C₁.toMatrix_ofX_mulVec_cosetState,
    C₂.toMatrix_ofX_mulVec_cosetState, smul_smul]
  simp

/-- **The patch state after the split is a code state of the grown code.** For CSS blocks with
`X`-type logical operators `X̄ᵢ = X(xᵢ)` and words `a`, `b` commuting with the `Z` checks, the
state `∑_κ |a + κ x₁ + C_X⟩ ⊗ |b + κ x₂ + C_X⟩` lies in the code space of `grownCode` with
outcome `+1`: the two code spaces with `X̄₁ X̄₂ = +1` added (Horsman et al., arXiv:1111.4022,
§3, eq. mnb; Gottesman, §17.3.3). -/
theorem sum_tensorSum_cosetState_mem_grownCode (C₁ : CSSCode ι₁) (C₂ : CSSCode ι₂)
    (x₁ z₁ : ι₁ → F2) (hx₁ : x₁ ∈ C₁.C_Z.dual) (hz₁ : z₁ ∈ C₁.C_X.dual) (hd₁ : x₁ ⬝ᵥ z₁ = 1)
    (x₂ z₂ : ι₂ → F2) (hx₂ : x₂ ∈ C₂.C_Z.dual) (hz₂ : z₂ ∈ C₂.C_X.dual) (hd₂ : x₂ ⬝ᵥ z₂ = 1)
    {a : ι₁ → F2} {b : ι₂ → F2} (ha : a ∈ C₁.C_Z.dual) (hb : b ∈ C₂.C_Z.dual) :
    ∑ κ : F2, tensorSum (C₁.cosetState (a + κ • x₁)) (C₂.cosetState (b + κ • x₂)) ∈
      (grownCode (LogicalBlock.ofCSS C₁ x₁ z₁ hx₁ hz₁ hd₁)
        (LogicalBlock.ofCSS C₂ x₂ z₂ hx₂ hz₂ hd₂) 0).codeSpace := by
  rw [sum_tensorSum_cosetState_eq_measProj]
  exact Submodule.smul_mem _ _ (measProj_maps_to_mergeStab _ _ _ _ _ _ 0
    (tensorSum_mem_codeSpace_sumBlock (cosetState_mem_codeSpace ha)
      (cosetState_mem_codeSpace hb)))

end Grown

/-! ### The split on the physical qubits -/

/-- The logical `X` string along the last row of `surfaceCode m` has overlap one with the logical
`Z` string along the right column. -/
theorem xRow_dotProduct_surfaceZLogRight (r : Fin (m + 1)) :
    xRow m r ⬝ᵥ surfaceZLogRight m = 1 := by
  simp only [dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type, xRow, surfaceZLogRight,
    Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
  rw [Finset.sum_eq_single r]
  · rw [Finset.sum_eq_single (Fin.last m)]
    · simp
    · intro c _ hc; simp [hc]
    · simp
  · intro r' _ hr'; exact Finset.sum_eq_zero fun c _ => by simp [hr']
  · simp

/-- The top patch of the rough merge as a logical block: `surfaceCode m` with logical `X` the
string along its bottom row `r = m` (next to the seam) and logical `Z` the right column
(Horsman et al., arXiv:1111.4022, Fig. 6). -/
noncomputable def topBlock : LogicalBlock (SurfaceQubit m) :=
  LogicalBlock.ofCSS (surfaceCode m) (xRow m (Fin.last m)) (surfaceZLogRight m)
    (xRow_logical m (Fin.last m)).1 (surfaceZLogRight_mem_dual_C_X m)
    (xRow_dotProduct_surfaceZLogRight m (Fin.last m))

/-- The grown code of the rough merge on the two planar patches: the two code spaces with
`X̄_top X̄_bot = +1` added, where `X̄_top` is the bottom row of the top patch and `X̄_bot` the top
row of the bottom patch (`surfaceLogicalBlock`). -/
noncomputable def roughGrownCode : StabCode (SurfaceQubit m ⊕ SurfaceQubit m) :=
  grownCode (topBlock m) (surfaceLogicalBlock m) 0

/-- **The Pauli frame of the rough split** for the seam outcome `s`: the frame strings
`X(seamFrameTop s)` on the top patch and `X(seamFrameBot s)` on the bottom patch, along the two
rows next to the seam (Horsman et al., arXiv:1111.4022, §3). -/
noncomputable def seamFrame (s : Fin m → F2) : Pauli (SurfaceQubit m ⊕ SurfaceQubit m) :=
  blockPauli (Pauli.ofX (seamFrameTop m s)) (Pauli.ofX (seamFrameBot m s))

/-- The patch state of the split for a representative `w`: the `X̄ X̄`-symmetrized product of the
frame-corrected patch cosets. -/
noncomputable def splitPatchState (w : RoughQubit m → F2) :
    (SurfaceQubit m ⊕ SurfaceQubit m → F2) → ℂ :=
  ∑ κ : F2, tensorSum
    ((surfaceCode m).cosetState
      (w ∘ embTop m + seamFrameTop m (w ∘ seam m) + κ • xRow m (Fin.last m)))
    ((surfaceCode m).cosetState (w ∘ embBot m + seamFrameBot m (w ∘ seam m) + κ • xRow m 0))

/-- The frame-corrected patch state lies in the grown code. -/
theorem splitPatchState_mem {w : RoughQubit m → F2} (hw : w ∈ (roughMergeCode m).C_Z.dual) :
    splitPatchState m w ∈ (roughGrownCode m).codeSpace :=
  sum_tensorSum_cosetState_mem_grownCode _ _ _ _ _ _ _ _ _ _ _ _
    (embTop_add_seamFrameTop_mem m hw) (embBot_add_seamFrameBot_mem m hw)

/-- **The split of a merged coset state, with its frame.** Let `w` represent the coset
`u + C_X` of the merged patch, with `u` commuting with the merged `Z` checks, and let
`s = w|_seam` be the seam outcome. Reading the seam in the `Z` basis leaves
`|s⟩ ⊗ X(f(s)) Φ`, where `f(s)` is the frame `seamFrame s` and `Φ = splitPatchState w` is a code
state of the grown code `roughGrownCode` (`splitPatchState_mem`). So after the split and the
frame correction the two patches carry a `+1` eigenstate of `X̄_top X̄_bot` of the two planar
codes (Horsman et al., arXiv:1111.4022, §3 and eq. mnb; Gottesman, §17.3.3). -/
theorem seamProj_mulVec_roughMerge_cosetState_frame (u w : RoughQubit m → F2)
    (hw : w - u ∈ (roughMergeCode m).C_X) :
    seamProj (seam m) (w ∘ seam m) *ᵥ (roughMergeCode m).cosetState u =
      seamGlue m (Pauli.toMatrix (seamFrame m (w ∘ seam m)) *ᵥ splitPatchState m w)
        (w ∘ seam m) := by
  rw [seamProj_mulVec_roughMerge_cosetState m u w hw, splitPatchState, Matrix.mulVec_sum]
  congr 1
  refine Finset.sum_congr rfl fun κ _ => ?_
  rw [seamFrame, toMatrix_blockPauli_mulVec_tensorSum, CSSCode.toMatrix_ofX_mulVec_cosetState,
    CSSCode.toMatrix_ofX_mulVec_cosetState]
  have e : ∀ {ι : Type} (a f x : ι → F2), a + f + x + f = a + x := fun a f x => by
    rw [add_right_comm, add_assoc a f f, F2.vec_add_self, add_zero]
  rw [e, e]

end LatticeSurgery
