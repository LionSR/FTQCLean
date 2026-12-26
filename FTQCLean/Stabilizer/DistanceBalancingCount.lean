/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.DistanceBalancing

/-!
# Distance balancing: the number of logical qubits and the check weights

The distance-balanced code `DistanceBalancing.code C H` of a based complex `C` and a classical
check matrix `H` (M. B. Hastings, arXiv:1611.03790; S. Evra, T. Kaufman, G. Zémor,
arXiv:2004.07935, Theorem `thm:product`; N. P. Breuckmann, J. N. Eberhardt, arXiv:2103.06309v2,
§4.1) is the CSS code at degree `1` of the tensor product `C ⊗ A`,
`A = (𝔽₂^r → 𝔽₂^m, Hᵀ)`. The Künneth formula gives the number of logical qubits
`k' = k l + (r_X − rank H_X)(r − rank H)`, `l = dim ker H`, and the check weights are bounded by
sums of those of the two codes.

## Main definitions

* `DistanceBalancing.tensorEquiv₀`, `tensorEquiv₁`, `tensorEquiv₂`: the cells of `C ⊗ A` in
  degrees `0`, `1`, `2`.

## Main statements

* `DistanceBalancing.numLogical_code`: `k' = kl + (r_X − rank H_X)(r − rank H)`;
  `numLogical_code_of_rank`: `k' = kl` for independent classical checks.
* `DistanceBalancing.zDistance_code`: `d_Z' = d_Z`.
* `DistanceBalancing.rowWeightLe_checkX`, `rowWeightLe_checkZ`, `colWeightLe_checkX`,
  `colWeightLe_checkZ`: check weights bounded by sums of those of the two codes.
-/

open Finset Matrix Module
open scoped Kronecker

namespace DistanceBalancing

variable {C : BasedComplex} {R M : Type} [Fintype R] [Fintype M] [DecidableEq R] [DecidableEq M]
  {H : Matrix R M F2}


/-! ### The balanced code as a tensor product of complexes -/

variable (C H) in
/-- The cells of degree `0` of `C ⊗ A`, `A = (𝔽₂^r → 𝔽₂^m, Hᵀ)`, are `C₀ × [m]`. -/
def tensorEquiv₀ : (C.tensor (BasedComplex.ofMatrix Hᵀ)).Cell 0 ≃ C.Cell 0 × M where
  toFun c :=
    match c with
    | ⟨⟨(0, 0), _⟩, p⟩ => p
    | ⟨⟨(0, _ + 1), h⟩, _⟩ => absurd (Finset.mem_antidiagonal.1 h) (by omega)
    | ⟨⟨(_ + 1, _), h⟩, _⟩ => absurd (Finset.mem_antidiagonal.1 h) (by omega)
  invFun p := ⟨Antidiag.mk 0 0 rfl, p⟩
  left_inv c := by
    rcases c with ⟨⟨⟨a, b⟩, hab⟩, p⟩
    have h := Finset.mem_antidiagonal.1 hab
    match a, b with
    | 0, 0 => rfl
    | 0, _ + 1 => omega
    | _ + 1, _ => omega
  right_inv _ := rfl

variable (C H) in
/-- The cells of degree `1` of `C ⊗ A` are the qubits `(C₁ × [m]) ⊕ (C₀ × [r])`. -/
def tensorEquiv₁ : (C.tensor (BasedComplex.ofMatrix Hᵀ)).Cell 1 ≃ Qubit C R M where
  toFun c :=
    match c with
    | ⟨⟨(1, 0), _⟩, p⟩ => Sum.inl p
    | ⟨⟨(0, 1), _⟩, p⟩ => Sum.inr p
    | ⟨⟨(0, 0), h⟩, _⟩ => absurd (Finset.mem_antidiagonal.1 h) (by omega)
    | ⟨⟨(0, _ + 2), h⟩, _⟩ => absurd (Finset.mem_antidiagonal.1 h) (by omega)
    | ⟨⟨(1, _ + 1), h⟩, _⟩ => absurd (Finset.mem_antidiagonal.1 h) (by omega)
    | ⟨⟨(_ + 2, _), h⟩, _⟩ => absurd (Finset.mem_antidiagonal.1 h) (by omega)
  invFun
    | Sum.inl p => ⟨Antidiag.mk 1 0 rfl, p⟩
    | Sum.inr p => ⟨Antidiag.mk 0 1 rfl, p⟩
  left_inv c := by
    rcases c with ⟨⟨⟨a, b⟩, hab⟩, p⟩
    have h := Finset.mem_antidiagonal.1 hab
    match a, b with
    | 1, 0 => rfl
    | 0, 1 => rfl
    | 0, 0 => omega
    | 0, _ + 2 => omega
    | 1, _ + 1 => omega
    | _ + 2, _ => omega
  right_inv q := by cases q <;> rfl

variable (C H) in
/-- The cells of degree `2` of `C ⊗ A` are the `Z`-checks `(C₂ × [m]) ⊕ (C₁ × [r])`. -/
def tensorEquiv₂ :
    (C.tensor (BasedComplex.ofMatrix Hᵀ)).Cell 2 ≃ (C.Cell 2 × M) ⊕ (C.Cell 1 × R) where
  toFun c :=
    match c with
    | ⟨⟨(2, 0), _⟩, p⟩ => Sum.inl p
    | ⟨⟨(1, 1), _⟩, p⟩ => Sum.inr p
    | ⟨⟨(0, 2), _⟩, (_, y)⟩ => Empty.elim y
    | ⟨⟨(0, 0), h⟩, _⟩ => absurd (Finset.mem_antidiagonal.1 h) (by omega)
    | ⟨⟨(0, 1), h⟩, _⟩ => absurd (Finset.mem_antidiagonal.1 h) (by omega)
    | ⟨⟨(0, _ + 3), h⟩, _⟩ => absurd (Finset.mem_antidiagonal.1 h) (by omega)
    | ⟨⟨(1, 0), h⟩, _⟩ => absurd (Finset.mem_antidiagonal.1 h) (by omega)
    | ⟨⟨(1, _ + 2), h⟩, _⟩ => absurd (Finset.mem_antidiagonal.1 h) (by omega)
    | ⟨⟨(2, _ + 1), h⟩, _⟩ => absurd (Finset.mem_antidiagonal.1 h) (by omega)
    | ⟨⟨(_ + 3, _), h⟩, _⟩ => absurd (Finset.mem_antidiagonal.1 h) (by omega)
  invFun
    | Sum.inl p => ⟨Antidiag.mk 2 0 rfl, p⟩
    | Sum.inr p => ⟨Antidiag.mk 1 1 rfl, p⟩
  left_inv c := by
    rcases c with ⟨⟨⟨a, b⟩, hab⟩, p⟩
    have h := Finset.mem_antidiagonal.1 hab
    match a, b with
    | 2, 0 => rfl
    | 1, 1 => rfl
    | 0, 2 => exact Empty.elim p.2
    | 0, 0 => omega
    | 0, 1 => omega
    | 0, _ + 3 => omega
    | 1, 0 => omega
    | 1, _ + 2 => omega
    | 2, _ + 1 => omega
    | _ + 3, _ => omega
  right_inv q := by cases q <;> rfl

variable (C H) in
/-- The `X`-check matrix is the boundary `∂ : (C ⊗ A)₁ → (C ⊗ A)₀` (EKZ, arXiv:2004.07935,
Definition `def:product`). -/
theorem tensor_d_zero :
    (C.tensor (BasedComplex.ofMatrix Hᵀ)).d 0 =
      (checkX C H).submatrix (tensorEquiv₀ C H) (tensorEquiv₁ C H) := by
  ext r c
  rcases r with ⟨⟨⟨a, b⟩, hab⟩, ⟨i, j⟩⟩
  rcases c with ⟨⟨⟨a', b'⟩, hab'⟩, q⟩
  have h1 := Finset.mem_antidiagonal.1 hab
  have h2 := Finset.mem_antidiagonal.1 hab'
  match a, b, a', b' with
  | 0, 0, 1, 0 =>
    rcases q with ⟨i', j'⟩
    change BasedComplex.tensorBlock C (BasedComplex.ofMatrix Hᵀ) 0 0 1 0 (i, j) (i', j') = _
    rw [BasedComplex.tensorBlock_succ_left]
    change (C.d 0 ⊗ₖ (1 : Matrix M M F2)) (i, j) (i', j') = checkX C H (i, j) (Sum.inl (i', j'))
    simp [checkX, Matrix.kroneckerMap_apply, Matrix.one_apply]
  | 0, 0, 0, 1 =>
    rcases q with ⟨i', j'⟩
    change BasedComplex.tensorBlock C (BasedComplex.ofMatrix Hᵀ) 0 0 0 1 (i, j) (i', j') = _
    rw [BasedComplex.tensorBlock_succ_right]
    change ((1 : Matrix (C.Cell 0) (C.Cell 0) F2) ⊗ₖ Hᵀ) (i, j) (i', j') =
      checkX C H (i, j) (Sum.inr (i', j'))
    simp [checkX, Matrix.kroneckerMap_apply, Matrix.one_apply]
    rfl
  | 0, 0, 0, 0 => omega
  | 0, 0, 0, _ + 2 => omega
  | 0, 0, 1, _ + 1 => omega
  | 0, 0, _ + 2, _ => omega
  | 0, _ + 1, _, _ => omega
  | _ + 1, _, _, _ => omega

variable (C H) in
/-- The `Z`-check matrix is the transposed boundary `∂ : (C ⊗ A)₂ → (C ⊗ A)₁`. -/
theorem tensor_d_one_transpose :
    ((C.tensor (BasedComplex.ofMatrix Hᵀ)).d 1)ᵀ =
      (checkZ C H).submatrix (tensorEquiv₂ C H) (tensorEquiv₁ C H) := by
  ext r c
  rcases r with ⟨⟨⟨a, b⟩, hab⟩, p⟩
  rcases c with ⟨⟨⟨a', b'⟩, hab'⟩, q⟩
  have h1 := Finset.mem_antidiagonal.1 hab
  have h2 := Finset.mem_antidiagonal.1 hab'
  match a, b, a', b' with
  | 2, 0, 1, 0 =>
    rcases p with ⟨i, j⟩
    rcases q with ⟨i', j'⟩
    change BasedComplex.tensorBlock C (BasedComplex.ofMatrix Hᵀ) 1 0 2 0 (i', j') (i, j) = _
    rw [BasedComplex.tensorBlock_succ_left]
    change (C.d 1 ⊗ₖ (1 : Matrix M M F2)) (i', j') (i, j) =
      checkZ C H (Sum.inl (i, j)) (Sum.inl (i', j'))
    simp only [Nat.reduceAdd, kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero,
      checkZ, of_apply, Sum.elim_inl]
    split_ifs with h1 h2 h2 <;> first | rfl | exact absurd h1.symm h2 | exact absurd h2.symm h1
  | 2, 0, 0, 1 =>
    rcases p with ⟨i, j⟩
    rcases q with ⟨i', j'⟩
    change BasedComplex.tensorBlock C (BasedComplex.ofMatrix Hᵀ) 0 1 2 0 (i', j') (i, j) = _
    rw [BasedComplex.tensorBlock_eq_zero _ _ (by omega) (by omega)]
    rfl
  | 1, 1, 1, 0 =>
    rcases p with ⟨i, j⟩
    rcases q with ⟨i', j'⟩
    change BasedComplex.tensorBlock C (BasedComplex.ofMatrix Hᵀ) 1 0 1 1 (i', j') (i, j) = _
    rw [BasedComplex.tensorBlock_succ_right]
    change ((1 : Matrix (C.Cell 1) (C.Cell 1) F2) ⊗ₖ Hᵀ) (i', j') (i, j) =
      checkZ C H (Sum.inr (i, j)) (Sum.inl (i', j'))
    simp only [kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul, checkZ, of_apply,
      Sum.elim_inr, Sum.elim_inl]
    exact if_congr eq_comm rfl rfl
  | 1, 1, 0, 1 =>
    rcases p with ⟨i, j⟩
    rcases q with ⟨i', j'⟩
    change BasedComplex.tensorBlock C (BasedComplex.ofMatrix Hᵀ) 0 1 1 1 (i', j') (i, j) = _
    rw [BasedComplex.tensorBlock_succ_left]
    change (C.d 0 ⊗ₖ (1 : Matrix R R F2)) (i', j') (i, j) =
      checkZ C H (Sum.inr (i, j)) (Sum.inr (i', j'))
    simp only [Nat.reduceAdd, kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero,
      checkZ, of_apply, Sum.elim_inr]
    split_ifs with h1 h2 h2 <;> first | rfl | exact absurd h1.symm h2 | exact absurd h2.symm h1
  | 0, 2, _, _ => exact Empty.elim p.2
  | 0, 0, _, _ => omega
  | 0, 1, _, _ => omega
  | 0, _ + 3, _, _ => omega
  | 1, 0, _, _ => omega
  | 1, _ + 2, _, _ => omega
  | 2, _ + 1, _, _ => omega
  | _ + 3, _, _, _ => omega
  | 2, 0, 0, 0 => omega
  | 2, 0, 0, _ + 2 => omega
  | 2, 0, 1, _ + 1 => omega
  | 2, 0, _ + 2, _ => omega
  | 1, 1, 0, 0 => omega
  | 1, 1, 0, _ + 2 => omega
  | 1, 1, 1, _ + 1 => omega
  | 1, 1, _ + 2, _ => omega


variable (C H) in
/-- The balanced code and the CSS code at degree `1` of `C ⊗ A` have the same number of logical
qubits. -/
theorem numLogical_code_eq_tensor :
    (code C H).toStabCode.numLogical =
      ((C.tensor (BasedComplex.ofMatrix Hᵀ)).css 0).toStabCode.numLogical := by
  have h1 := CSSCode.numLogical_ofCheck_add (checkX C H) (checkZ C H) checkX_mul_checkZ_transpose
  have h2 := CSSCode.numLogical_ofCheck_add ((C.tensor (BasedComplex.ofMatrix Hᵀ)).d 0)
    ((C.tensor (BasedComplex.ofMatrix Hᵀ)).d 1)ᵀ
    (by rw [Matrix.transpose_transpose]; exact (C.tensor _).sq 0)
  have hr0 : ((C.tensor (BasedComplex.ofMatrix Hᵀ)).d 0).rank = (checkX C H).rank := by
    rw [tensor_d_zero, Matrix.rank_submatrix]
  have hr1 : ((C.tensor (BasedComplex.ofMatrix Hᵀ)).d 1)ᵀ.rank = (checkZ C H).rank := by
    rw [tensor_d_one_transpose, Matrix.rank_submatrix]
  have hc : Fintype.card ((C.tensor (BasedComplex.ofMatrix Hᵀ)).Cell (0 + 1)) =
      Fintype.card (Qubit C R M) := Fintype.card_congr (tensorEquiv₁ C H)
  rw [hr0, hr1] at h2
  change (code C H).toStabCode.numLogical + _ + _ = _ at h1
  change ((C.tensor (BasedComplex.ofMatrix Hᵀ)).css 0).toStabCode.numLogical + _ + _ = _ at h2
  omega

variable (C H) in
/-- **The number of logical qubits of the balanced code** (Breuckmann–Eberhardt,
arXiv:2103.06309v2, §4.1, L510), by the Künneth formula
(`BasedComplex.betti_tensor_eq`): `k' = k l + (r_X − rank H_X)(r − rank H)`, where
`l = dim ker H`. -/
theorem numLogical_code :
    (code C H).toStabCode.numLogical =
      (C.css 0).toStabCode.numLogical * Module.finrank F2 (LinearCode.ofCheck H) +
        (Fintype.card (C.Cell 0) - (C.d 0).rank) * (Fintype.card R - H.rank) := by
  rw [numLogical_code_eq_tensor, BasedComplex.numLogical_css_eq_betti,
    BasedComplex.betti_tensor_eq, BasedComplex.numLogical_css_eq_betti]
  have hA0 : (BasedComplex.ofMatrix Hᵀ).betti 0 = Module.finrank F2 (LinearCode.ofCheck H) := by
    rw [BasedComplex.betti_ofMatrix_zero, Matrix.transpose_transpose]
  have hA1 : (BasedComplex.ofMatrix Hᵀ).betti 1 = Fintype.card R - H.rank := by
    rw [BasedComplex.betti_ofMatrix_one]
    have := LinearCode.finrank_ofCheck_add_rank Hᵀ
    rw [Matrix.rank_transpose] at this
    omega
  have hC0 : C.betti 0 = Fintype.card (C.Cell 0) - (C.d 0).rank := rfl
  simp [Finset.Nat.antidiagonal_succ, hA0, hA1, hC0]
  ring

/-- With independent classical checks the balanced code encodes `k l` qubits
(EKZ, arXiv:2004.07935, Theorem `thm:product`). -/
theorem numLogical_code_of_rank (hH : H.rank = Fintype.card R) :
    (code C H).toStabCode.numLogical =
      (C.css 0).toStabCode.numLogical * Module.finrank F2 (LinearCode.ofCheck H) := by
  rw [numLogical_code, hH, Nat.sub_self, mul_zero, add_zero]

/-- **The `Z`-distance of the balanced code** (Breuckmann–Eberhardt, arXiv:2103.06309v2, §4.1,
L510): with independent classical checks and a nonzero classical code,
`d_Z' = d_Z`. -/
theorem zDistance_code (hH : H.rank = Fintype.card R)
    (hl : ∃ f : M → F2, H *ᵥ f = 0 ∧ f ≠ 0) :
    (code C H).zDistance = (C.css 0).zDistance := by
  refine le_antisymm (zDistance_code_le hl) ?_
  cases h : (C.css 0).zDistance with
  | top =>
    rw [top_le_iff, CSSCode.zDistance_eq_top_iff, numLogical_code_of_rank hH,
      (CSSCode.zDistance_eq_top_iff).1 h, zero_mul]
  | coe dZ =>
    exact CSSCode.le_zDistance_iff.2 (zDistGE_code hH (CSSCode.le_zDistance_iff.1 h.symm.le))


/-! ### Check weights -/

variable (C H) in
theorem checkX_eq_submatrix :
    checkX C H = ((C.tensor (BasedComplex.ofMatrix Hᵀ)).d 0).submatrix
      (tensorEquiv₀ C H).symm (tensorEquiv₁ C H).symm := by
  rw [tensor_d_zero]; ext; simp

variable (C H) in
theorem checkZ_eq_submatrix :
    checkZ C H = ((C.tensor (BasedComplex.ofMatrix Hᵀ)).d 1)ᵀ.submatrix
      (tensorEquiv₂ C H).symm (tensorEquiv₁ C H).symm := by
  rw [tensor_d_one_transpose]; ext; simp

omit [DecidableEq R] in
variable (C H) in
/-- The weight of the `X`-check `(c₀, a)`: the weight of the `X`-check `c₀` of the original code
plus the number of classical checks on the bit `a`. -/
theorem hammingNorm_row_checkX (c0 : C.Cell 0) (a : M) :
    hammingNorm ((checkX C H).row (c0, a)) =
      hammingNorm ((C.d 0).row c0) + hammingNorm (H.col a) := by
  classical
  rw [checkX_eq_submatrix]
  change hammingNorm (((C.tensor (BasedComplex.ofMatrix Hᵀ)).d 0).row
    ⟨Antidiag.mk 0 0 rfl, (c0, a)⟩ ∘ (tensorEquiv₁ C H).symm) = _
  rw [hammingNorm_comp_equiv]
  exact (BasedComplex.hammingNorm_row_tensor _ _ _ _).trans rfl

variable (C H) in
/-- The weight of the `Z`-check `(c₂, a)`: the weight of the `Z`-check `c₂` of the original
code. -/
theorem hammingNorm_row_checkZ_inl (c2 : C.Cell 2) (a : M) :
    hammingNorm ((checkZ C H).row (Sum.inl (c2, a))) = hammingNorm ((C.d 1).col c2) := by
  rw [checkZ_eq_submatrix]
  change hammingNorm (((C.tensor (BasedComplex.ofMatrix Hᵀ)).d 1).col
    ⟨Antidiag.mk 2 0 rfl, (c2, a)⟩ ∘ (tensorEquiv₁ C H).symm) = _
  rw [hammingNorm_comp_equiv]
  exact (BasedComplex.hammingNorm_col_tensor _ _ _ _).trans rfl

variable (C H) in
/-- The weight of the `Z`-check `(c₁, b)`: the number of `X`-checks of the original code on the
qubit `c₁` plus the weight of the classical check `b`. -/
theorem hammingNorm_row_checkZ_inr (c1 : C.Cell 1) (b : R) :
    hammingNorm ((checkZ C H).row (Sum.inr (c1, b))) =
      hammingNorm ((C.d 0).col c1) + hammingNorm (H.row b) := by
  rw [checkZ_eq_submatrix]
  change hammingNorm (((C.tensor (BasedComplex.ofMatrix Hᵀ)).d 1).col
    ⟨Antidiag.mk 1 1 rfl, (c1, b)⟩ ∘ (tensorEquiv₁ C H).symm) = _
  rw [hammingNorm_comp_equiv]
  exact (BasedComplex.hammingNorm_col_tensor _ _ _ _).trans rfl

omit [DecidableEq M] in
theorem hammingNorm_ite_snd {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β] (b₀ : β)
    (f : α → F2) :
    hammingNorm (fun p : α × β => if p.2 = b₀ then f p.1 else 0) = hammingNorm f := by
  simp only [hammingNorm, Finset.card_filter, Fintype.sum_prod_type_right]
  rw [Finset.sum_eq_single b₀ (fun b _ hb => by simp [hb]) (by simp)]
  simp

omit [DecidableEq M] in
theorem hammingNorm_ite_fst {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] (a₀ : α)
    (f : β → F2) :
    hammingNorm (fun p : α × β => if p.1 = a₀ then f p.2 else 0) = hammingNorm f := by
  simp only [hammingNorm, Finset.card_filter, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single a₀ (fun b _ hb => by simp [hb]) (by simp)]
  simp

omit [Fintype R] [DecidableEq R] in
variable (C H) in
/-- The number of `X`-checks on the qubit `(c₁, a)`. -/
theorem hammingNorm_col_checkX_inl (c1 : C.Cell 1) (a : M) :
    hammingNorm ((checkX C H).col (Sum.inl (c1, a))) = hammingNorm ((C.d 0).col c1) := by
  have : (checkX C H).col (Sum.inl (c1, a)) =
      fun p : C.Cell 0 × M => if p.2 = a then (C.d 0).col c1 p.1 else 0 := by
    funext p; simp [checkX, Matrix.col]
  rw [this, hammingNorm_ite_snd]

omit [Fintype R] [DecidableEq R] in
variable (C H) in
/-- The number of `X`-checks on the qubit `(c₀, b)`: the weight of the classical check `b`. -/
theorem hammingNorm_col_checkX_inr (c0 : C.Cell 0) (b : R) :
    hammingNorm ((checkX C H).col (Sum.inr (c0, b))) = hammingNorm (H.row b) := by
  have : (checkX C H).col (Sum.inr (c0, b)) =
      fun p : C.Cell 0 × M => if p.1 = c0 then H.row b p.2 else 0 := by
    funext p; simp [checkX, Matrix.col, Matrix.row]
  rw [this, hammingNorm_ite_fst]

variable (C H) in
/-- The number of `Z`-checks on the qubit `(c₁, a)`. -/
theorem hammingNorm_col_checkZ_inl (c1 : C.Cell 1) (a : M) :
    hammingNorm ((checkZ C H).col (Sum.inl (c1, a))) =
      hammingNorm ((C.d 1).row c1) + hammingNorm (H.col a) := by
  rw [checkZ_eq_submatrix]
  change hammingNorm (((C.tensor (BasedComplex.ofMatrix Hᵀ)).d 1).row
    ⟨Antidiag.mk 1 0 rfl, (c1, a)⟩ ∘ (tensorEquiv₂ C H).symm) = _
  rw [hammingNorm_comp_equiv]
  exact (BasedComplex.hammingNorm_row_tensor _ _ _ _).trans rfl

variable (C H) in
/-- The number of `Z`-checks on the qubit `(c₀, b)`. -/
theorem hammingNorm_col_checkZ_inr (c0 : C.Cell 0) (b : R) :
    hammingNorm ((checkZ C H).col (Sum.inr (c0, b))) = hammingNorm ((C.d 0).row c0) := by
  rw [checkZ_eq_submatrix]
  change hammingNorm (((C.tensor (BasedComplex.ofMatrix Hᵀ)).d 1).row
    ⟨Antidiag.mk 0 1 rfl, (c0, b)⟩ ∘ (tensorEquiv₂ C H).symm) = _
  rw [hammingNorm_comp_equiv]
  have : hammingNorm (((BasedComplex.ofMatrix Hᵀ).d 1).row b) = 0 :=
    (hammingNorm_eq_zero).2 (funext fun e => Empty.elim e)
  exact (BasedComplex.hammingNorm_row_tensor _ _ _ _).trans (congrArg (_ + ·) this)

omit [DecidableEq R] in
/-- **The balanced code is LDPC** (Breuckmann–Eberhardt, arXiv:2103.06309v2, §4.1, L510; EKZ,
arXiv:2004.07935, Theorem `thm:product`): the `X`-check weights are at most `w_X + c`, where
`w_X` bounds the `X`-check weights of the original code and `c` the number of classical checks
on a bit. -/
theorem rowWeightLe_checkX {wX c : ℕ} (h0 : (C.d 0).RowWeightLe wX) (hH : H.ColWeightLe c) :
    (checkX C H).RowWeightLe (wX + c) := fun ⟨c0, a⟩ => by
  rw [hammingNorm_row_checkX]; exact Nat.add_le_add (h0 c0) (hH a)

/-- The `Z`-check weights of the balanced code are at most `max w_Z (q_X + w)`, where `w_Z`
bounds the `Z`-check weights of the original code, `q_X` the number of its `X`-checks on a
qubit, and `w` the weights of the classical checks. -/
theorem rowWeightLe_checkZ {wZ qX w : ℕ} (h1 : (C.d 1).ColWeightLe wZ)
    (h0 : (C.d 0).ColWeightLe qX) (hH : H.RowWeightLe w) :
    (checkZ C H).RowWeightLe (max wZ (qX + w)) := fun i => by
  rcases i with ⟨c2, a⟩ | ⟨c1, b⟩
  · rw [hammingNorm_row_checkZ_inl]; exact (h1 c2).trans (le_max_left _ _)
  · rw [hammingNorm_row_checkZ_inr]
    exact (Nat.add_le_add (h0 c1) (hH b)).trans (le_max_right _ _)

omit [Fintype R] [DecidableEq R] in
/-- Every qubit of the balanced code is in at most `max q_X w` `X`-checks. -/
theorem colWeightLe_checkX {qX w : ℕ} (h0 : (C.d 0).ColWeightLe qX) (hH : H.RowWeightLe w) :
    (checkX C H).ColWeightLe (max qX w) := fun q => by
  rcases q with ⟨c1, a⟩ | ⟨c0, b⟩
  · rw [hammingNorm_col_checkX_inl]; exact (h0 c1).trans (le_max_left _ _)
  · rw [hammingNorm_col_checkX_inr]; exact (hH b).trans (le_max_right _ _)

/-- Every qubit of the balanced code is in at most `max (q_Z + c) w_X` `Z`-checks, where `q_Z`
bounds the number of `Z`-checks of the original code on a qubit. -/
theorem colWeightLe_checkZ {qZ wX c : ℕ} (h1 : (C.d 1).RowWeightLe qZ)
    (h0 : (C.d 0).RowWeightLe wX) (hH : H.ColWeightLe c) :
    (checkZ C H).ColWeightLe (max (qZ + c) wX) := fun q => by
  rcases q with ⟨c1, a⟩ | ⟨c0, b⟩
  · rw [hammingNorm_col_checkZ_inl]
    exact (Nat.add_le_add (h1 c1) (hH a)).trans (le_max_left _ _)
  · rw [hammingNorm_col_checkZ_inr]; exact (h0 c0).trans (le_max_right _ _)

end DistanceBalancing
