/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.LatticeSurgerySeamFrame

/-!
# The rough merge and split of planar patches composed

Horsman, Fowler, Devitt and Van Meter, *Surface code quantum computing by lattice surgery*
(arXiv:1111.4022, §3, Fig. 6, eqs. mnb and stabrep) merge two planar patches along their rough
boundaries by measuring the new vertex checks of a row of seam qubits prepared in `|0⟩`, and
split them again by reading the seam qubits in the `Z` basis. This file composes merge and split,
with the frame of `FTQCLean.FT.LatticeSurgerySeamFrame`, into the logical `X̄ X̄` measurement.

## Main statements

* `LatticeSurgery.roughMergeSplit`, `LatticeSurgery.roughMergeSplit_mem_grownCode`: **merge and
  split composed.** For patch code states `ψ₁`, `ψ₂`, vertex outcomes `t` and seam outcome `s`,
  the final state is `2^{-m} (-1)^{∑_c P_s(c) t_c} |s⟩ ⊗ X(f(s)) Π^{X̄X̄}_{∑ t} (ψ₁ ⊗ ψ₂)`, the
  logical `X̄ X̄` measurement with outcome the parity of the vertex outcomes and the frame
  `X(f(s))`; the patch factor lies in the grown code with that outcome.
-/

open Finset Matrix

namespace LatticeSurgery

open CSSCode

variable (m : ℕ)

/-! ### Merge and split composed on the physical qubits -/

/-- The new vertex check `c` of the rough merge, on the seam row of vertices: `X` on the qubit
`(m, c)` of the top patch, on the qubit `(0, c)` of the bottom patch, and on the adjacent seam
qubits (Horsman et al., arXiv:1111.4022, Fig. 6). -/
def seamCheck (c : Fin (m + 1)) : RoughQubit m → F2 :=
  (roughHX m).row (⟨m, by omega⟩, c)

/-- The `X` string with values `κ` along row `r` of `surfaceCode m`. -/
def rowVec (r : Fin (m + 1)) (κ : Fin (m + 1) → F2) : SurfaceQubit m → F2 :=
  Sum.elim (fun p => if p.1 = r then κ p.2 else 0) 0

/-- **A combination of the new vertex checks.** `∑_c κ_c X_c` is `κ` along the bottom row of
the top patch and along the top row of the bottom patch, and `κ_j + κ_{j+1}` on the seam qubit
`j` (Horsman et al., arXiv:1111.4022, Fig. 6). -/
theorem sum_smul_seamCheck (κ : Fin (m + 1) → F2) :
    ∑ c, κ c • seamCheck m c =
      glue m (rowVec m (Fin.last m) κ) (rowVec m 0 κ) (fun j => κ j.castSucc + κ j.succ) := by
  funext q
  rcases q with ⟨r, c'⟩ | ⟨i, j⟩
  · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, seamCheck, roughHX,
      Matrix.row_apply, hgpHX_apply_inl, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true, glue, rowVec, Sum.elim_inl, openRepCheck, Matrix.of_apply]
    have hr := r.isLt
    by_cases h : r.val ≤ m
    · simp only [h, dite_true, Fin.ext_iff, Fin.val_last]
      by_cases h' : r.val = m <;> simp [h', show r.val ≠ m + 1 by omega]
    · simp only [h, dite_false, Fin.ext_iff, Fin.val_zero]
      by_cases h' : r.val = m + 1
      · simp [h']
      · simp [show r.val ≠ m by omega, h', show r.val - (m + 1) ≠ 0 by omega]
  · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, seamCheck, roughHX,
      Matrix.row_apply, hgpHX_apply_inr, mul_ite, mul_zero, glue, rowVec, Sum.elim_inr,
      Pi.zero_apply]
    by_cases h : i.val < m
    · have hne : (⟨m, by omega⟩ : Fin (2 * m + 1)) ≠ i := fun e => by
        rw [← e] at h; exact lt_irrefl _ h
      simp [hne, h]
    · by_cases h' : i.val = m
      · have he : (⟨m, by omega⟩ : Fin (2 * m + 1)) = i := Fin.ext h'.symm
        simp only [he, ite_true, h', dite_true, lt_irrefl, dite_false]
        exact sum_mul_openRepCheck_row m κ j
      · have hne : (⟨m, by omega⟩ : Fin (2 * m + 1)) ≠ i := fun e => h' (by rw [← e])
        simp [hne, h, h']

/-- `seamGlue` read on a glued configuration. -/
theorem seamGlue_glue (Ψ : (SurfaceQubit m ⊕ SurfaceQubit m → F2) → ℂ) (s' : Fin m → F2)
    (A B : SurfaceQubit m → F2) (S : Fin m → F2) :
    seamGlue m Ψ s' (glue m A B S) = if S = s' then Ψ (Sum.elim A B) else 0 := by
  simp [seamGlue, comp_seam_glue, comp_embTop_glue, comp_embBot_glue]

/-- The prefix sum vanishes at column `0`. -/
@[simp] theorem seamPrefix_zero (s : Fin m → F2) : seamPrefix m s 0 = 0 := by
  simp [seamPrefix]

/-- **The vertex outcomes compatible with a seam outcome.** The seam values `κ_j + κ_{j+1}` of a
combination of vertex checks equal `s` exactly when `κ = κ_0 + seamPrefix s`. -/
theorem seamDelta_eq_iff (κ : Fin (m + 1) → F2) (s : Fin m → F2) :
    (fun j : Fin m => κ j.castSucc + κ j.succ) = s ↔ κ = fun c => κ 0 + seamPrefix m s c := by
  constructor
  · intro h
    funext c
    induction c using Fin.induction with
    | zero => simp
    | succ j ih =>
      have h1 := congrFun h j
      have h2 := seamPrefix_castSucc_add_succ m s j
      rw [ih] at h1
      clear ih h
      generalize κ j.succ = x at *
      generalize κ 0 = y at *
      generalize seamPrefix m s j.castSucc = p at *
      generalize seamPrefix m s j.succ = q at *
      generalize s j = z at *
      revert x y p q z
      decide
  · intro h
    funext j
    rw [h]
    simp only
    rw [add_add_add_comm, CharTwo.add_self_eq_zero, zero_add, seamPrefix_castSucc_add_succ]

/-- Summing over the vertex outcomes compatible with the seam outcome `s` is summing over the
two values of `κ_0`. -/
theorem sum_ite_seamDelta (s : Fin m → F2) (F : (Fin (m + 1) → F2) → ℂ) :
    ∑ κ : Fin (m + 1) → F2,
        (if (fun j : Fin m => κ j.castSucc + κ j.succ) = s then F κ else 0) =
      ∑ κ₀ : F2, F (fun c => κ₀ + seamPrefix m s c) := by
  rw [← Finset.sum_filter]
  have hinj : Function.Injective fun κ₀ : F2 => fun c : Fin (m + 1) => κ₀ + seamPrefix m s c :=
    fun a b e => by simpa using congrFun e 0
  have himg : Finset.univ.filter (fun κ : Fin (m + 1) → F2 =>
      (fun j : Fin m => κ j.castSucc + κ j.succ) = s) =
      Finset.univ.image fun κ₀ : F2 => fun c : Fin (m + 1) => κ₀ + seamPrefix m s c := by
    ext κ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    rw [seamDelta_eq_iff]
    constructor
    · intro h; exact ⟨κ 0, h.symm⟩
    · rintro ⟨κ₀, rfl⟩; simp
  rw [himg, Finset.sum_image fun a _ b _ e => hinj e]

/-- The row string of the compatible vertex outcomes is `κ₀` times the logical row plus the
frame string. -/
theorem rowVec_seamPrefix (r : Fin (m + 1)) (κ₀ : F2) (s : Fin m → F2) :
    rowVec m r (fun c => κ₀ + seamPrefix m s c) =
      Sum.elim (fun p => if p.1 = r then seamPrefix m s p.2 else 0) 0 + κ₀ • Rect.xRow m m r := by
  funext q
  rcases q with ⟨r', c⟩ | ⟨i, j⟩
  · by_cases h : r' = r <;> simp [rowVec, Rect.xRow, h, add_comm]
  · simp [rowVec, Rect.xRow]

/-- A coset state read at a translated argument is the translated coset state. -/
theorem cosetState_apply_add {ι : Type*} [Fintype ι] [DecidableEq ι] (C : CSSCode ι)
    (a v y : ι → F2) : C.cosetState a (y + v) = C.cosetState (a + v) y := by
  rw [← Pauli.toMatrix_ofX_mulVec_apply v (C.cosetState a) y, C.toMatrix_ofX_mulVec_cosetState]

/-- The projection onto the `(-1)^b` eigenspace of `X(x₁) ⊗ X(x₂)` of a product of coset states
(Horsman et al., arXiv:1111.4022, §3, eq. stabrep). -/
theorem measProj_xx_tensorSum_cosetState {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] (C₁ : CSSCode ι₁) (C₂ : CSSCode ι₂)
    (x₁ a : ι₁ → F2) (x₂ b : ι₂ → F2) (β : F2) :
    Pauli.measProj (blockPauli (Pauli.ofX x₁) (Pauli.ofX x₂)) β *ᵥ
        tensorSum (C₁.cosetState a) (C₂.cosetState b) =
      (1 / 2 : ℂ) • ∑ κ : F2, ((-1 : ℂ) ^ (κ * β).val) •
        tensorSum (C₁.cosetState (a + κ • x₁)) (C₂.cosetState (b + κ • x₂)) := by
  have huniv : (Finset.univ : Finset F2) = {0, 1} := by decide
  rw [huniv, Finset.sum_pair (show (0 : F2) ≠ 1 by decide), Pauli.measProj, Matrix.smul_mulVec,
    Matrix.add_mulVec, Matrix.one_mulVec]
  rcases F2.eq_zero_or_eq_one β with rfl | rfl
  · simp [toMatrix_blockPauli_mulVec_tensorSum, CSSCode.toMatrix_ofX_mulVec_cosetState]
  · simp [Pauli.toMatrix_neg, Matrix.neg_mulVec, toMatrix_blockPauli_mulVec_tensorSum,
      CSSCode.toMatrix_ofX_mulVec_cosetState, show (1 : F2).val = 1 from rfl]

/-- **Merge and split of two planar patches, composed on the physical qubits.** Start from the
coset states `|a + C_X⟩` (top) and `|b + C_X⟩` (bottom) of `surfaceCode m` and the seam qubits in
`|0⟩`. Measure the `m + 1` new vertex checks `seamCheck c` (outcomes `t`; the merge), then read
the seam qubits in the `Z` basis (outcome `s`; the split). The result is
`2^{-m} (-1)^{∑_c P_s(c) t_c} |s⟩ ⊗ X(f(s)) Π^{X̄X̄}_{b} (|a + C_X⟩ ⊗ |b + C_X⟩)`, where
`b = ∑_c t_c` is the parity of the vertex outcomes, `Π^{X̄X̄}_b` the projector onto the `(-1)^b`
eigenspace of `X̄_top X̄_bot`, `f(s) = seamFrame s` the frame and `P_s = seamPrefix s`. So the
composed merge and split is the logical `X̄ X̄` measurement with outcome the parity of the vertex
outcomes, followed by the explicit Pauli frame `X(f(s))`, for every outcome pair `(t, s)`
(Horsman et al., arXiv:1111.4022, §3, eqs. mnb and stabrep, Fig. 6). -/
theorem roughMergeSplit_cosetState (a b : SurfaceQubit m → F2) (t : Fin (m + 1) → F2)
    (s : Fin m → F2) :
    seamProj (seam m) s *ᵥ
        (AncillaMeas.synProj (fun c => Pauli.ofX (seamCheck m c)) t *ᵥ
          seamGlue m (tensorSum ((surfaceCode m).cosetState a) ((surfaceCode m).cosetState b))
            0) =
      ((1 / 2 : ℂ) ^ m * (-1 : ℂ) ^ (∑ c, seamPrefix m s c * t c).val) •
        seamGlue m (Pauli.toMatrix (seamFrame m s) *ᵥ
          (Pauli.measProj (blockPauli (Pauli.ofX (Rect.xRow m m (Fin.last m)))
              (Pauli.ofX (Rect.xRow m m 0)))
            (∑ c, t c) *ᵥ
            tensorSum ((surfaceCode m).cosetState a) ((surfaceCode m).cosetState b))) s := by
  funext y
  rw [seamProj_mulVec_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hy : y ∘ seam m = s
  swap
  · simp [hy, seamGlue]
  simp only [hy, ite_true, seamGlue]
  rw [synProj_ofX_mulVec_apply]
  simp only [sum_smul_seamCheck]
  have hyg : ∀ A B S, y + glue m A B S = glue m (y ∘ embTop m + A) (y ∘ embBot m + B) (s + S) := by
    intro A B S
    conv_lhs => rw [← glue_parts m y]
    rw [hy, ← glue_add]
  have hiff : ∀ κ : Fin (m + 1) → F2,
      ((s + fun j : Fin m => κ j.castSucc + κ j.succ) = 0 ↔
        (fun j : Fin m => κ j.castSucc + κ j.succ) = s) := by
    intro κ
    constructor
    · intro h
      funext j
      have := congrFun h j
      exact (CharTwo.add_eq_zero.mp this).symm
    · intro h
      rw [h, F2.vec_add_self]
  simp only [hyg, seamGlue_glue, hiff, mul_ite, mul_zero]
  rw [sum_ite_seamDelta, measProj_xx_tensorSum_cosetState, Matrix.mulVec_smul, Matrix.mulVec_sum,
    Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun κ₀ _ => ?_
  rw [Matrix.mulVec_smul, seamFrame, toMatrix_blockPauli_mulVec_tensorSum,
    CSSCode.toMatrix_ofX_mulVec_cosetState, CSSCode.toMatrix_ofX_mulVec_cosetState,
    rowVec_seamPrefix, rowVec_seamPrefix]
  simp only [tensorSum, Sum.elim_comp_inl, Sum.elim_comp_inr, Pi.smul_apply, smul_eq_mul]
  rw [← seamFrameTop, ← seamFrameBot, cosetState_apply_add, cosetState_apply_add]
  have hsign : (∑ j, (κ₀ + seamPrefix m s j) * t j) =
      κ₀ * ∑ c, t c + ∑ c, seamPrefix m s c * t c := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun c _ => by ring
  have e1 : ∀ {ι : Type} (a f x : ι → F2), a + (f + x) = a + x + f := fun a f x => by
    rw [add_comm f x, add_assoc]
  rw [hsign, F2.neg_one_pow_val_add, e1, e1, pow_succ]
  ring

/-- The joint logical operator `X̄_top X̄_bot` of the two patches is the `X` string along the two
rows next to the seam. -/
theorem xxOp_topBlock :
    xxOp (topBlock m) (surfaceLogicalBlock m) =
      blockPauli (Pauli.ofX (Rect.xRow m m (Fin.last m))) (Pauli.ofX (Rect.xRow m m 0)) := rfl

/-- The product with the zero state on the first factor vanishes. -/
private theorem tensorSum_zero_left' {ι₁ ι₂ : Type*} (ψ : (ι₂ → F2) → ℂ) :
    tensorSum (0 : (ι₁ → F2) → ℂ) ψ = 0 := by
  funext x; simp [tensorSum]

/-- The product with the zero state on the second factor vanishes. -/
private theorem tensorSum_zero_right' {ι₁ ι₂ : Type*} (ψ : (ι₁ → F2) → ℂ) :
    tensorSum ψ (0 : (ι₂ → F2) → ℂ) = 0 := by
  funext x; simp [tensorSum]

/-- **Merge and split of two planar patches: the logical `X̄ X̄` measurement with its frame.**
For code states `ψ₁`, `ψ₂` of the two patches `surfaceCode m`, the seam qubits in `|0⟩`, the
new vertex checks measured with outcomes `t` (the rough merge) and the seam qubits read in the
`Z` basis with outcome `s` (the split), the final state is
`2^{-m} (-1)^{∑_c P_s(c) t_c} |s⟩ ⊗ X(f(s)) Π^{X̄_top X̄_bot}_{∑ t} (ψ₁ ⊗ ψ₂)`, and the patch
factor `Π^{X̄_top X̄_bot}_{∑ t} (ψ₁ ⊗ ψ₂)` lies in the grown code with outcome `∑_c t_c`
(`roughMergeSplit_mem_grownCode`). This is the logical `X̄ X̄` measurement of Horsman et al.
(arXiv:1111.4022, §3, eqs. mnb and stabrep) on the physical qubits of the planar code, with the
explicit Pauli frame `seamFrame s` and the outcome the parity of the vertex outcomes. -/
theorem roughMergeSplit (t : Fin (m + 1) → F2) (s : Fin m → F2)
    {ψ₁ ψ₂ : (SurfaceQubit m → F2) → ℂ} (h₁ : ψ₁ ∈ (surfaceCode m).toStabCode.codeSpace)
    (h₂ : ψ₂ ∈ (surfaceCode m).toStabCode.codeSpace) :
    seamProj (seam m) s *ᵥ
        (AncillaMeas.synProj (fun c => Pauli.ofX (seamCheck m c)) t *ᵥ
          seamGlue m (tensorSum ψ₁ ψ₂) 0) =
      ((1 / 2 : ℂ) ^ m * (-1 : ℂ) ^ (∑ c, seamPrefix m s c * t c).val) •
        seamGlue m (Pauli.toMatrix (seamFrame m s) *ᵥ
          (Pauli.measProj (xxOp (topBlock m) (surfaceLogicalBlock m)) (∑ c, t c) *ᵥ
            tensorSum ψ₁ ψ₂)) s := by
  rw [xxOp_topBlock]
  rw [← span_cosetState_eq_codeSpace] at h₁ h₂
  induction h₁ using Submodule.span_induction generalizing ψ₂ with
  | mem x hx =>
    obtain ⟨a, -, rfl⟩ := hx
    induction h₂ using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨b, -, rfl⟩ := hx
      exact roughMergeSplit_cosetState m a b t s
    | zero =>
      simp only [tensorSum_zero_right', seamGlue_zero, Matrix.mulVec_zero, smul_zero]
    | add x y _ _ hx hy =>
      simp only [tensorSum_add_right, seamGlue_add, Matrix.mulVec_add, hx, hy, smul_add]
    | smul c x _ hx =>
      simp only [tensorSum_smul_right, seamGlue_smul, Matrix.mulVec_smul, hx, smul_comm c]
  | zero =>
    simp only [tensorSum_zero_left', seamGlue_zero, Matrix.mulVec_zero, smul_zero]
  | add x y _ _ hx hy =>
    simp only [tensorSum_add_left, seamGlue_add, Matrix.mulVec_add, hx h₂, hy h₂, smul_add]
  | smul c x _ hx =>
    simp only [tensorSum_smul_left, seamGlue_smul, Matrix.mulVec_smul, hx h₂, smul_comm c]

/-- The patch factor of `roughMergeSplit` is a code state of the grown code with outcome
`∑_c t_c`: the two patches with `X̄_top X̄_bot = (-1)^{∑ t}` added (Horsman et al.,
arXiv:1111.4022, §3, eq. mnb). -/
theorem roughMergeSplit_mem_grownCode (t : Fin (m + 1) → F2)
    {ψ₁ ψ₂ : (SurfaceQubit m → F2) → ℂ} (h₁ : ψ₁ ∈ (surfaceCode m).toStabCode.codeSpace)
    (h₂ : ψ₂ ∈ (surfaceCode m).toStabCode.codeSpace) :
    Pauli.measProj (xxOp (topBlock m) (surfaceLogicalBlock m)) (∑ c, t c) *ᵥ tensorSum ψ₁ ψ₂ ∈
      (grownCode (topBlock m) (surfaceLogicalBlock m) (∑ c, t c)).codeSpace :=
  measProj_maps_to_mergeStab _ _ _ _ _ _ _ (tensorSum_mem_codeSpace_sumBlock h₁ h₂)

end LatticeSurgery
