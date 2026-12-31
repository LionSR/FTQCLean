/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.LatticeSurgerySeam
import FTQCLean.Stabilizer.Hilbert.AncillaMeasurement

/-!
# The Pauli frame of the rough split of planar patches

Horsman, Fowler, Devitt and Van Meter, *Surface code quantum computing by lattice surgery*
(arXiv:1111.4022, §3, Fig. 6, eqs. mnb and stabrep) merge two planar patches along their rough
boundaries by measuring the new vertex checks of a row of seam qubits prepared in `|0⟩`, and
split them again by reading the seam qubits in the `Z` basis. `FTQCLean.FT.LatticeSurgerySeam`
proves the seam projection identity on coset states. This module supplies the Pauli frame of the
split and identifies the patch state with a code state of the grown code `grownCode` on the planar
patches; `FTQCLean.FT.LatticeSurgeryMergeSplit` composes merge and split.

## Main declarations

* `LatticeSurgery.seamFrameTop s`, `LatticeSurgery.seamFrameBot s`, `LatticeSurgery.seamFrame s`:
  **the frame.** For the seam outcome `s`, the `X` strings with value `∑_{j < c} s_j` at
  column `c` of the bottom row of the top patch and of the top row of the bottom patch. Their
  face syndromes are `s` on the faces next to the seam (`syndrome_seamFrameTop`,
  `syndrome_seamFrameBot`), which are the syndromes the seam leaves on the patches
  (`syndrome_embTop`, `syndrome_embBot`); so the corrected patch parts commute with the patch
  `Z` checks (`embTop_add_seamFrameTop_mem`, `embBot_add_seamFrameBot_mem`).
* `LatticeSurgery.sum_tensorSum_cosetState_mem_grownCode`: for CSS blocks with `X`-type logical
  operators, `∑_κ |a + κ x̄₁⟩ ⊗ |b + κ x̄₂⟩` lies in the code space of `grownCode`.
* `LatticeSurgery.topBlock`, `LatticeSurgery.roughGrownCode`: the top patch as a logical block
  with `X̄` along the row next to the seam, and the grown code of the two planar patches.
* `LatticeSurgery.seamProj_mulVec_roughMerge_cosetState_frame`,
  `LatticeSurgery.seamProj_mulVec_roughMerge_codeSpace`: **the split.** For every state of the
  merged code space and every seam outcome `s`, the seam readout leaves `|s⟩ ⊗ X(f(s)) Φ` with
  `Φ` in the code space of `roughGrownCode`.
* `LatticeSurgery.synProj_ofX_mulVec_apply`: measuring commuting `X`-type checks with outcomes
  `t` averages the translates by the generated group with the characters of `t`.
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
      ((if 0 < r.val then F2.ext0 (fun i => v (.inr (i, j))) (r.val - 1) else 0) +
        (if r.val < a then F2.ext0 (fun i => v (.inr (i, j))) r.val else 0)) := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
    hgpHZ_apply_inl, hgpHZ_apply_inr]
  congr 1
  · rw [Finset.sum_eq_single r]
    · simp only [ite_true]
      rw [← sum_mul_openRepCheck_row b (fun c => v (.inl (r, c))) j]
      exact Finset.sum_congr rfl fun c _ => mul_comm _ _
    · intro x _ hx; simp [Ne.symm hx]
    · simp
  · rw [← sum_mul_openRepCheck a (F2.ext0 fun i => v (.inr (i, j))) r]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single j]
    · simp [mul_comm]
    · intro k _ hk; simp [Ne.symm hk]
    · simp

/-! ### Measuring `X`-type checks: the syndrome projector as an average of translations -/

section XChecks

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `(-1)^{a + b} = (-1)^a (-1)^b` for `a b : F2`. -/
theorem negOnePow_val_add (a b : F2) :
    (-1 : ℂ) ^ (a + b).val = (-1 : ℂ) ^ a.val * (-1 : ℂ) ^ b.val := by
  rcases F2.eq_zero_or_eq_one a with rfl | rfl <;> rcases F2.eq_zero_or_eq_one b with rfl | rfl
  <;> simp [show (1 : F2) + 1 = 0 from rfl, show (1 : F2).val = 1 from rfl]

/-- `X^v` translates the argument of a state: `(X^v ψ)(y) = ψ(y + v)`. -/
theorem toMatrix_ofX_mulVec_apply' (v : ι → F2) (ψ : (ι → F2) → ℂ) (y : ι → F2) :
    (Pauli.toMatrix (Pauli.ofX v) *ᵥ ψ) y = ψ (y + v) := by
  simp only [Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single (y + v)]
  · rw [Pauli.toMatrix_apply, GenPauli.ofX_x, GenPauli.ofX_z, GenPauli.ofX_phase, add_assoc,
      F2.vec_add_self, add_zero, ite_eq_left rfl, zero_dotProduct]
    simp [show (0 : ZMod 4).val = 0 from rfl, show (0 : F2).val = 0 from rfl]
  · intro x _ hx
    rw [Pauli.toMatrix_apply, GenPauli.ofX_x, ite_eq_right, zero_mul]
    intro h
    apply hx
    rw [h, add_assoc, F2.vec_add_self, add_zero]
  · simp

/-- The measurement projector of an `X`-type operator with outcome `t` averages the two
translates: `(Π_{X^h}^{(t)} ψ)(y) = ½ ∑_κ (-1)^{κ t} ψ(y + κ h)` (Gottesman, eq. (6.61)). -/
theorem measProj_ofX_mulVec_apply (h : ι → F2) (t : F2) (ψ : (ι → F2) → ℂ) (y : ι → F2) :
    (Pauli.measProj (Pauli.ofX h) t *ᵥ ψ) y =
      (1 / 2 : ℂ) * ∑ κ : F2, (-1 : ℂ) ^ (κ * t).val * ψ (y + κ • h) := by
  have huniv : (Finset.univ : Finset F2) = {0, 1} := by decide
  rw [huniv, Finset.sum_pair (show (0 : F2) ≠ 1 by decide), Pauli.measProj, Matrix.smul_mulVec,
    Matrix.add_mulVec, Matrix.one_mulVec]
  rcases F2.eq_zero_or_eq_one t with rfl | rfl
  · simp [toMatrix_ofX_mulVec_apply']
  · simp [Pauli.toMatrix_neg, Matrix.neg_mulVec, toMatrix_ofX_mulVec_apply',
      show (1 : F2).val = 1 from rfl]

/-- **The syndrome projector of `X`-type checks.** Measuring the commuting checks
`X^{h_0}, …, X^{h_{r-1}}` with outcomes `t` is the average of the translates by the elements of
the group they generate, weighted by the characters of `t`:
`(Π_t ψ)(y) = 2^{-r} ∑_κ (-1)^{κ·t} ψ(y + ∑_j κ_j h_j)` (Gottesman, eq. (6.61); Horsman et al.,
arXiv:1111.4022, §3, the merge as the measurement of the new vertex checks). -/
theorem synProj_ofX_mulVec_apply {r : ℕ} (h : Fin r → ι → F2) (t : Fin r → F2)
    (ψ : (ι → F2) → ℂ) (y : ι → F2) :
    (AncillaMeas.synProj (fun j => Pauli.ofX (h j)) t *ᵥ ψ) y =
      (1 / 2 : ℂ) ^ r * ∑ κ : Fin r → F2,
        (-1 : ℂ) ^ (∑ j, κ j * t j).val * ψ (y + ∑ j, κ j • h j) := by
  induction r generalizing y with
  | zero =>
    simp [AncillaMeas.synProj]
  | succ r ih =>
    have hprod : AncillaMeas.synProj (fun j => Pauli.ofX (h j)) t =
        Pauli.measProj (Pauli.ofX (h 0)) (t 0) *
          AncillaMeas.synProj (fun j => Pauli.ofX (h j.succ)) (fun j => t j.succ) := by
      simp [AncillaMeas.synProj, List.ofFn_succ]
    rw [hprod, ← Matrix.mulVec_mulVec, measProj_ofX_mulVec_apply]
    simp_rw [ih]
    conv_rhs => rw [← (Fin.consEquiv (fun _ : Fin (r + 1) => F2)).sum_comp]
    rw [Fintype.sum_prod_type, pow_succ, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun κ₀ _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun κ _ => ?_
    simp only [Fin.consEquiv_apply, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
      negOnePow_val_add, add_assoc]
    ring

end XChecks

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
  · simp [seamFrameTop, F2.ext0, h, seamPrefix_castSucc_add_succ]
  · simp [seamFrameTop, F2.ext0, h]

/-- The face syndromes of the bottom frame: `s_j` on the faces of the top row, `0` elsewhere. -/
theorem syndrome_seamFrameBot (s : Fin m → F2) (r : Fin (m + 1)) (j : Fin m) :
    (hgpHZ (openRepCheck m) (openRepCheck m) *ᵥ seamFrameBot m s) (r, j) =
      if r = 0 then s j else 0 := by
  rw [hgpHZ_openRep_mulVec_apply]
  by_cases h : r = 0
  · simp [seamFrameBot, F2.ext0, h, seamPrefix_castSucc_add_succ]
  · simp [seamFrameBot, F2.ext0, h]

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
    · simp [F2.ext0, embTop, seam, h0, show m - 1 < m by omega, show m < 2 * m + 1 by omega,
        show m - 1 < 2 * m + 1 by omega]
      ring_nf
      simp [show (2 : F2) = 0 from rfl]
    · exact absurd j.isLt (by omega)
  · have hlt : r.val < m := by
      rcases Nat.lt_or_ge r.val m with h' | h'
      · exact h'
      · exact absurd (Fin.ext (by simp; omega)) h
    simp only [h, ite_false, add_zero]
    simp [F2.ext0, embTop, hlt, show r.val < 2 * m + 1 by omega,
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
    simp [F2.ext0, embBot, seam, hm, show m ≤ 2 * m by omega, show m < 2 * m by omega]
    ring_nf
    simp [show (2 : F2) = 0 from rfl]
  · have hpos : 0 < r.val := by
      rcases Nat.eq_zero_or_pos r.val with h' | h'
      · exact absurd (Fin.ext h') h
      · exact h'
    simp only [h, ite_false, add_zero]
    have e : r.val - 1 + (m + 1) = r.val + m := by omega
    simp [F2.ext0, embBot, hpos, e, show r.val - 1 < m by omega, show r.val + m ≤ 2 * m by omega,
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
/-- The two elements of `F2`. -/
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

/-- `seamGlue` is additive in the patch state. -/
theorem seamGlue_add (Ψ Ψ' : (SurfaceQubit m ⊕ SurfaceQubit m → F2) → ℂ) (s : Fin m → F2) :
    seamGlue m (Ψ + Ψ') s = seamGlue m Ψ s + seamGlue m Ψ' s := by
  funext y
  simp only [seamGlue, Pi.add_apply]
  split_ifs <;> simp

/-- `seamGlue` is homogeneous in the patch state. -/
theorem seamGlue_smul (c : ℂ) (Ψ : (SurfaceQubit m ⊕ SurfaceQubit m → F2) → ℂ)
    (s : Fin m → F2) : seamGlue m (c • Ψ) s = c • seamGlue m Ψ s := by
  funext y
  simp only [seamGlue, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> simp

/-- `seamGlue` of the zero patch state is zero. -/
theorem seamGlue_zero (s : Fin m → F2) : seamGlue m 0 s = 0 := by
  funext y
  simp only [seamGlue, Pi.zero_apply]
  split_ifs <;> rfl

/-- A representative of a coset of `C_X` whose base point commutes with the `Z` checks commutes
with the `Z` checks. -/
theorem mem_C_Z_dual_of_sub_mem {ι : Type*} [Fintype ι] (C : CSSCode ι) {u w : ι → F2}
    (hu : u ∈ C.C_Z.dual) (hw : w - u ∈ C.C_X) : w ∈ C.C_Z.dual := by
  have h := C.C_Z.dual.add_mem hu (C.orth hw)
  rwa [add_sub_cancel] at h

/-- **The rough split on the physical qubits, with its frame.** For every state `ψ` of the code
space of the merged patch `roughMergeCode m` and every seam outcome `s`, reading the seam qubits
in the `Z` basis with outcome `s` leaves `|s⟩` on the seam and `X(f(s)) Φ` on the two patches,
with `f(s)` the frame `seamFrame s` and `Φ` a code state of the grown code `roughGrownCode`
(the two planar codes with `X̄_top X̄_bot = +1`). This removes the block-level restriction of
`seamProj_mulVec_roughMerge_cosetState`: the patch state is identified with a code state of the
grown code up to the explicit frame (Horsman et al., arXiv:1111.4022, §3, Fig. 6, eq. mnb). -/
theorem seamProj_mulVec_roughMerge_codeSpace (s : Fin m → F2)
    {ψ : (RoughQubit m → F2) → ℂ} (hψ : ψ ∈ (roughMergeCode m).toStabCode.codeSpace) :
    ∃ Φ ∈ (roughGrownCode m).codeSpace,
      seamProj (seam m) s *ᵥ ψ = seamGlue m (Pauli.toMatrix (seamFrame m s) *ᵥ Φ) s := by
  rw [← span_cosetState_eq_codeSpace] at hψ
  induction hψ using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨u, hu, rfl⟩ := hx
    by_cases h : ∃ w, w - u ∈ (roughMergeCode m).C_X ∧ w ∘ seam m = s
    · obtain ⟨w, hw, rfl⟩ := h
      exact ⟨_, splitPatchState_mem m (mem_C_Z_dual_of_sub_mem _ hu hw),
        seamProj_mulVec_roughMerge_cosetState_frame m u w hw⟩
    · push Not at h
      refine ⟨0, Submodule.zero_mem _, ?_⟩
      rw [seamProj_mulVec_roughMerge_cosetState_eq_zero m u s h, Matrix.mulVec_zero,
        seamGlue_zero]
  | zero => exact ⟨0, Submodule.zero_mem _, by rw [Matrix.mulVec_zero, Matrix.mulVec_zero,
      seamGlue_zero]⟩
  | add x y _ _ hx hy =>
    obtain ⟨Φx, hΦx, ex⟩ := hx
    obtain ⟨Φy, hΦy, ey⟩ := hy
    exact ⟨Φx + Φy, Submodule.add_mem _ hΦx hΦy, by
      rw [Matrix.mulVec_add, ex, ey, Matrix.mulVec_add, seamGlue_add]⟩
  | smul c x _ hx =>
    obtain ⟨Φ, hΦ, e⟩ := hx
    exact ⟨c • Φ, Submodule.smul_mem _ c hΦ, by
      rw [Matrix.mulVec_smul, e, Matrix.mulVec_smul, seamGlue_smul]⟩

end LatticeSurgery
