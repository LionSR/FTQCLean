/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.PhantomInterblockMulti

/-!
# Arbitrary `CNOT` circuits across `2^a` phantom codeblocks

arXiv:2601.20927 (phantom codes), Thm. `thm:phantom_css_interblock_cnot_circuits`, first part:
any logical `CNOT` circuit on `2^a` codeblocks of a CSS phantom code can be implemented in
physical depth at most `4 (2^a - 1)`, up to a residual permutation of the logical qubits.

The circuit is the invertible block matrix `X : Matrix β β (Matrix lam lam F₂)` of
`Codes/PhantomInterblockMulti.lean`, and depth is counted by `CSSCode.MultiBlock.Achievable`
(transversal layers count one, in-block layers zero). A **permutation of the logical qubits** is
a block matrix whose flattening `Matrix.comp` is the permutation matrix of some
`σ : Equiv.Perm (β × lam)` (`CSSCode.MultiBlock.IsLogicalPerm`); `P * Y` is `Y` with its rows
permuted by `σ`.

The proof follows the source's recursive block PLDU decomposition (eq. `recursive_PLDU`), with the
permutations pulled to the left at every level: split the `2^{a+1}` blocks into two halves,
permute rows so that the top-left half is invertible (the footnote to eq. `PLDU`, here
`CSSCode.Interblock.exists_perm_det_toBlocks₁₁_ne_zero` applied to the flattened matrix), factor
`[[A, B], [C, D]] = [[1, 0], [C A⁻¹, 1]] · diag(A, S) · [[1, A⁻¹ B], [0, 1]]` with the Schur
complement `S = D - C A⁻¹ B`, recurse on `A` and `S` in parallel, and move the two recursive
permutations through the lower-triangular factor. The two triangular factors cost `2 · 2^a` each
by the cyclic schedule (`CSSCode.MultiBlock.achievable_upper`, `achievable_lower`), so the depth
`d_a` satisfies `d_{a+1} = d_a + 4 · 2^a`, `d_0 = 0`, giving `4 (2^a - 1)`; the source counts the
same rounds level by level.

## Main results

* `CSSCode.MultiBlock.IsLogicalPerm`: permutations of the logical qubits, closed under products,
  inverses, parallel composition and relabelling of blocks.
* `CSSCode.MultiBlock.exists_isLogicalPerm_isUnit_toBlocks₁₁`: the row-permutation step on two
  halves of blocks.
* `CSSCode.MultiBlock.exists_isLogicalPerm_mul_achievable`: **the first part of
  `thm:phantom_css_interblock_cnot_circuits`**: every invertible `X` on `2^a` blocks is `P * Y`
  with `P` a permutation of the logical qubits and `Y` of depth at most `4 (2^a - 1)`.
* `CSSCode.MultiBlock.exists_comp_submatrix_eq_comp_achievable`: the same statement on the
  flattened binary matrices, `comp X = (comp Y).submatrix σ id`.

**Scope restriction (depth model):** as in `Codes/PhantomInterblockMulti.lean`, depth is counted
in the matrix model (transversal layer one, in-block layer zero), and the in-block layers are
realized by qubit permutations through the single-block
`CSSCode.LogicalBasis.PhantomIn.exists_inBlock`, not assembled over all blocks here. The residual
permutation is not implemented physically; Remark `remark:phantom_css_interblock_cnot_circuits`
(depth `8k + 8` for it) is not formalized. Recorded in
`docs/paper-gaps/koh26_phantom_codes_scope.tex`,
Section 5.
-/

open Matrix

namespace CSSCode

namespace MultiBlock

variable {lam : Type*} [Fintype lam] [DecidableEq lam]

section LogicalPerm

variable {β : Type*} [Fintype β] [DecidableEq β]

/-- A **permutation of the logical qubits** (arXiv:2601.20927, proof of
Thm. `thm:phantom_css_interblock_cnot_circuits`, the residual permutation matrix `P` of
eq. `recursive_PLDU`): a block matrix whose flattening is the permutation matrix of some
`σ : Equiv.Perm (β × lam)`, so that `P * Y` permutes the rows of `Y` by `σ`. -/
def IsLogicalPerm (P : Matrix β β (Matrix lam lam F2)) : Prop :=
  ∃ σ : Equiv.Perm (β × lam),
    comp β β lam lam F2 P = (1 : Matrix (β × lam) (β × lam) F2).submatrix σ id

omit [Fintype lam] [DecidableEq lam] [Fintype β] [DecidableEq β] in
/-- `comp` of a block matrix with entrywise data. -/
theorem comp_eq_iff (X : Matrix β β (Matrix lam lam F2))
    (Z : Matrix (β × lam) (β × lam) F2) :
    comp β β lam lam F2 X = Z ↔ ∀ i j k l, X i j k l = Z (i, k) (j, l) := by
  constructor
  · rintro rfl i j k l; rfl
  · intro h; ext ⟨i, k⟩ ⟨j, l⟩; exact h i j k l

/-- A permutation of the logical qubits permutes the rows of the flattened matrix. -/
theorem IsLogicalPerm.comp_mul {P : Matrix β β (Matrix lam lam F2)} {σ : Equiv.Perm (β × lam)}
    (hσ : comp β β lam lam F2 P = (1 : Matrix (β × lam) (β × lam) F2).submatrix σ id)
    (X : Matrix β β (Matrix lam lam F2)) :
    comp β β lam lam F2 (P * X) = (comp β β lam lam F2 X).submatrix σ id := by
  rw [← compRingEquiv_apply, map_mul, compRingEquiv_apply, compRingEquiv_apply, hσ]
  ext x y
  simp [Matrix.mul_apply, Matrix.one_apply]

omit [Fintype lam] [Fintype β] in
/-- The identity is a permutation of the logical qubits. -/
theorem isLogicalPerm_one : IsLogicalPerm (1 : Matrix β β (Matrix lam lam F2)) :=
  ⟨1, by rw [comp_one]; rfl⟩

/-- Products of permutations of the logical qubits. -/
theorem IsLogicalPerm.mul {P Q : Matrix β β (Matrix lam lam F2)} (hP : IsLogicalPerm P)
    (hQ : IsLogicalPerm Q) : IsLogicalPerm (P * Q) := by
  obtain ⟨σ, hσ⟩ := hP
  obtain ⟨τ, hτ⟩ := hQ
  refine ⟨σ.trans τ, ?_⟩
  rw [IsLogicalPerm.comp_mul hσ, hτ, submatrix_submatrix]
  rfl

/-- A permutation of the logical qubits has a two-sided inverse which is again one. -/
theorem IsLogicalPerm.exists_inv {P : Matrix β β (Matrix lam lam F2)} (hP : IsLogicalPerm P) :
    ∃ Q, IsLogicalPerm Q ∧ P * Q = 1 ∧ Q * P = 1 := by
  obtain ⟨σ, hσ⟩ := hP
  let Q : Matrix β β (Matrix lam lam F2) :=
    (comp β β lam lam F2).symm ((1 : Matrix (β × lam) (β × lam) F2).submatrix σ.symm id)
  have hQ : comp β β lam lam F2 Q = (1 : Matrix (β × lam) (β × lam) F2).submatrix σ.symm id :=
    (comp β β lam lam F2).apply_symm_apply _
  refine ⟨Q, ⟨σ.symm, hQ⟩, ?_, ?_⟩
  · apply (comp β β lam lam F2).injective
    rw [IsLogicalPerm.comp_mul hσ, hQ, comp_one]
    ext x y
    simp [Matrix.one_apply]
  · apply (comp β β lam lam F2).injective
    rw [IsLogicalPerm.comp_mul hQ, hσ, comp_one]
    ext x y
    simp [Matrix.one_apply]

omit [Fintype lam] [DecidableEq lam] [Fintype β] [DecidableEq β] in
/-- `comp` of a relabelled block matrix. -/
theorem comp_reindex {β' : Type*} (e : β ≃ β')
    (X : Matrix β β (Matrix lam lam F2)) :
    comp β' β' lam lam F2 (Matrix.reindex e e X) =
      Matrix.reindex (e.prodCongr (Equiv.refl lam)) (e.prodCongr (Equiv.refl lam))
        (comp β β lam lam F2 X) := by
  ext ⟨i, k⟩ ⟨j, l⟩
  rfl

omit [Fintype lam] [Fintype β] in
/-- Relabelling the blocks preserves permutations of the logical qubits. -/
theorem IsLogicalPerm.reindex {β' : Type*} [DecidableEq β']
    {P : Matrix β β (Matrix lam lam F2)} (hP : IsLogicalPerm P) (e : β ≃ β') :
    IsLogicalPerm (Matrix.reindex e e P) := by
  obtain ⟨σ, hσ⟩ := hP
  let f : β × lam ≃ β' × lam := e.prodCongr (Equiv.refl lam)
  refine ⟨(f.symm.trans σ).trans f, ?_⟩
  rw [comp_reindex, hσ]
  ext x y
  simp only [reindex_apply, submatrix_apply, id, Matrix.one_apply, Equiv.trans_apply]
  change (if σ (f.symm x) = f.symm y then (1 : F2) else 0) =
    if f (σ (f.symm x)) = y then 1 else 0
  congr 1
  exact propext ⟨fun h => by rw [h]; exact f.apply_symm_apply y,
    fun h => by rw [← h]; exact (f.symm_apply_apply _).symm⟩

omit [Fintype lam] [Fintype β] in
/-- Permutations of the logical qubits on two disjoint sets of blocks combine. -/
theorem IsLogicalPerm.fromBlocks {β₂ : Type*} [DecidableEq β₂]
    {P₁ : Matrix β β (Matrix lam lam F2)} {P₂ : Matrix β₂ β₂ (Matrix lam lam F2)}
    (h₁ : IsLogicalPerm P₁) (h₂ : IsLogicalPerm P₂) :
    IsLogicalPerm (Matrix.fromBlocks P₁ 0 0 P₂) := by
  obtain ⟨σ₁, hσ₁⟩ := h₁
  obtain ⟨σ₂, hσ₂⟩ := h₂
  rw [comp_eq_iff] at hσ₁ hσ₂
  let e := Equiv.sumProdDistrib β β₂ lam
  refine ⟨(e.trans (Equiv.sumCongr σ₁ σ₂)).trans e.symm, ?_⟩
  rw [comp_eq_iff]
  rintro (i | i) (j | j) k l
  · simp only [fromBlocks_apply₁₁, hσ₁, submatrix_apply, id, Matrix.one_apply, Equiv.trans_apply,
      e, Equiv.sumProdDistrib_apply_left, Equiv.sumCongr_apply, Sum.map_inl]
    congr 1
    apply propext
    obtain ⟨b, m⟩ := σ₁ (i, k)
    simp
  · simp only [fromBlocks_apply₁₂, Matrix.zero_apply, submatrix_apply, id, Matrix.one_apply,
      Equiv.trans_apply, e, Equiv.sumProdDistrib_apply_left, Equiv.sumCongr_apply, Sum.map_inl]
    obtain ⟨b, m⟩ := σ₁ (i, k)
    simp
  · simp only [fromBlocks_apply₂₁, Matrix.zero_apply, submatrix_apply, id, Matrix.one_apply,
      Equiv.trans_apply, e, Equiv.sumProdDistrib_apply_right, Equiv.sumCongr_apply,
      Sum.map_inr]
    obtain ⟨b, m⟩ := σ₂ (i, k)
    simp
  · simp only [fromBlocks_apply₂₂, hσ₂, submatrix_apply, id, Matrix.one_apply, Equiv.trans_apply,
      e, Equiv.sumProdDistrib_apply_right, Equiv.sumCongr_apply, Sum.map_inr]
    congr 1
    apply propext
    obtain ⟨b, m⟩ := σ₂ (i, k)
    simp

end LogicalPerm

section RowPerm

variable {β : Type*} [Fintype β] [DecidableEq β]

/-- **The row-permutation step on two halves of blocks** (arXiv:2601.20927, footnote to
eq. `PLDU`, applied at every level of eq. `recursive_PLDU`): for an invertible block matrix on
two halves of blocks, some permutation of the logical qubits makes the top-left half
invertible. -/
theorem exists_isLogicalPerm_isUnit_toBlocks₁₁
    {X : Matrix (β ⊕ β) (β ⊕ β) (Matrix lam lam F2)} (hX : IsUnit X) :
    ∃ P, IsLogicalPerm P ∧ IsUnit (P * X).toBlocks₁₁ := by
  classical
  let e := Equiv.sumProdDistrib β β lam
  let Z : Matrix ((β × lam) ⊕ (β × lam)) ((β × lam) ⊕ (β × lam)) F2 :=
    Matrix.reindex e e (comp _ _ _ _ _ X)
  have hZ : Z.det ≠ 0 := by
    have h1 : IsUnit (comp _ _ _ _ _ X) := (isUnit_comp_iff _ _ _).2 hX
    have h2 : IsUnit Z := by
      rw [show Z = Matrix.reindexAlgEquiv F2 F2 e (comp _ _ _ _ _ X) from rfl]
      exact h1.map _
    exact ((Matrix.isUnit_iff_isUnit_det _).1 h2).ne_zero
  obtain ⟨σ', hσ'⟩ := Interblock.exists_perm_det_toBlocks₁₁_ne_zero hZ
  let σ : Equiv.Perm ((β ⊕ β) × lam) := (e.trans σ').trans e.symm
  let P : Matrix (β ⊕ β) (β ⊕ β) (Matrix lam lam F2) :=
    (comp _ _ _ _ _).symm ((1 : Matrix ((β ⊕ β) × lam) ((β ⊕ β) × lam) F2).submatrix σ id)
  have hP : comp _ _ _ _ _ P = (1 : Matrix ((β ⊕ β) × lam) ((β ⊕ β) × lam) F2).submatrix σ id :=
    (comp _ _ _ _ _).apply_symm_apply _
  refine ⟨P, ⟨σ, hP⟩, ?_⟩
  have hcomp : comp _ _ _ _ _ (P * X).toBlocks₁₁ = (Z.submatrix σ' id).toBlocks₁₁ := by
    ext ⟨i, k⟩ ⟨j, l⟩
    have := congrFun (congrFun (IsLogicalPerm.comp_mul hP X) (Sum.inl i, k)) (Sum.inl j, l)
    simp only [comp_apply, submatrix_apply, id] at this
    simp only [comp_apply, toBlocks₁₁, of_apply, this, Z, reindex_apply, submatrix_apply, id]
    rfl
  rw [← isUnit_comp_iff, hcomp, Matrix.isUnit_iff_isUnit_det]
  exact isUnit_iff_ne_zero.2 hσ'

end RowPerm

section General

variable {β : Type*} [Fintype β] [DecidableEq β]

/-- One level of the recursion (arXiv:2601.20927, eq. `recursive_PLDU`): if both halves of
every invertible matrix on `β` blocks factor as a permutation times depth `d`, then every
invertible matrix on `β ⊕ β` blocks factors as a permutation times depth
`d + 4 |β|`. -/
theorem exists_isLogicalPerm_mul_achievable_sum {d : ℕ}
    (ih : ∀ X : Matrix β β (Matrix lam lam F2), IsUnit X →
      ∃ P Y, IsLogicalPerm P ∧ Achievable d Y ∧ X = P * Y)
    {X : Matrix (β ⊕ β) (β ⊕ β) (Matrix lam lam F2)} (hX : IsUnit X) :
    ∃ P Y, IsLogicalPerm P ∧ Achievable (2 * Fintype.card β + d + 2 * Fintype.card β) Y ∧
      X = P * Y := by
  obtain ⟨P₀, hP₀, hA⟩ := exists_isLogicalPerm_isUnit_toBlocks₁₁ hX
  obtain ⟨Q₀, hQ₀, hPQ₀, hQP₀⟩ := hP₀.exists_inv
  set X' := P₀ * X with hX'def
  set A := X'.toBlocks₁₁
  set B := X'.toBlocks₁₂
  set C := X'.toBlocks₂₁
  set D := X'.toBlocks₂₂
  set A' := Ring.inverse A
  set S := D - C * A' * B
  have hAA' : A * A' = 1 := Ring.mul_inverse_cancel _ hA
  have hA'A : A' * A = 1 := Ring.inverse_mul_cancel _ hA
  have hfac : X' = Matrix.fromBlocks 1 0 (C * A') 1 * Matrix.fromBlocks A 0 0 S *
      Matrix.fromBlocks 1 (A' * B) 0 1 := by
    simp only [fromBlocks_multiply, Matrix.mul_one, Matrix.one_mul, Matrix.mul_zero,
      Matrix.zero_mul, add_zero, zero_add]
    rw [← Matrix.mul_assoc A, hAA', Matrix.one_mul, Matrix.mul_assoc C, hA'A, Matrix.mul_one]
    rw [← Matrix.mul_assoc C A' B]
    simp only [S, add_sub_cancel]
    exact (fromBlocks_toBlocks X').symm
  -- the Schur complement is invertible
  have hX'u : IsUnit X' := (show IsUnit P₀ from ⟨⟨P₀, Q₀, hPQ₀, hQP₀⟩, rfl⟩).mul hX
  have hS : IsUnit S := by
    have hL : IsUnit (Matrix.fromBlocks 1 0 (C * A') 1 :
        Matrix (β ⊕ β) (β ⊕ β) (Matrix lam lam F2)) := by
      refine ⟨⟨Matrix.fromBlocks 1 0 (C * A') 1, Matrix.fromBlocks 1 0 (-(C * A')) 1, ?_, ?_⟩,
        rfl⟩ <;>
        simp [fromBlocks_multiply, fromBlocks_one]
    have hU : IsUnit (Matrix.fromBlocks 1 (A' * B) 0 1 :
        Matrix (β ⊕ β) (β ⊕ β) (Matrix lam lam F2)) := by
      refine ⟨⟨Matrix.fromBlocks 1 (A' * B) 0 1, Matrix.fromBlocks 1 (-(A' * B)) 0 1, ?_, ?_⟩,
        rfl⟩ <;>
        simp [fromBlocks_multiply, fromBlocks_one]
    have hM : IsUnit (Matrix.fromBlocks A 0 0 S) := by
      have := (hL.unit⁻¹.isUnit.mul hX'u).mul hU.unit⁻¹.isUnit
      convert this using 1
      rw [hfac]
      simp only [Matrix.mul_assoc, IsUnit.mul_val_inv, Matrix.mul_one]
      rw [← Matrix.mul_assoc, IsUnit.val_inv_mul, Matrix.one_mul]
    have h1 : (1 : Matrix (β ⊕ β) (β ⊕ β) (Matrix lam lam F2)).toBlocks₂₂ = 1 := by
      ext i j : 1; simp [toBlocks₂₂, Matrix.one_apply]
    obtain ⟨⟨M, N, hMN, hNM⟩, hMe⟩ := hM
    simp only at hMe
    subst hMe
    refine ⟨⟨S, N.toBlocks₂₂, ?_, ?_⟩, rfl⟩
    · have := congrArg Matrix.toBlocks₂₂ hMN
      rw [← fromBlocks_toBlocks N, fromBlocks_multiply, h1] at this
      simpa using this
    · have := congrArg Matrix.toBlocks₂₂ hNM
      rw [← fromBlocks_toBlocks N, fromBlocks_multiply, h1] at this
      simpa using this
  obtain ⟨PA, YA, hPA, hYA, hAe⟩ := ih A hA
  obtain ⟨PS, YS, hPS, hYS, hSe⟩ := ih S hS
  obtain ⟨QS, -, hPQS, -⟩ := hPS.exists_inv
  set W := QS * (C * A') * PA
  have hmove : Matrix.fromBlocks 1 0 (C * A') 1 * Matrix.fromBlocks PA 0 0 PS =
      Matrix.fromBlocks PA 0 0 PS * Matrix.fromBlocks 1 0 W 1 := by
    simp only [fromBlocks_multiply, Matrix.mul_one, Matrix.one_mul, Matrix.mul_zero,
      Matrix.zero_mul, add_zero, zero_add, W, ← Matrix.mul_assoc, hPQS]
  have hdiag : Matrix.fromBlocks A 0 0 S =
      Matrix.fromBlocks PA 0 0 PS * Matrix.fromBlocks YA 0 0 YS := by
    rw [fromBlocks_multiply, hAe, hSe]; simp
  refine ⟨Q₀ * Matrix.fromBlocks PA 0 0 PS,
    Matrix.fromBlocks 1 0 W 1 * Matrix.fromBlocks YA 0 0 YS * Matrix.fromBlocks 1 (A' * B) 0 1,
    hQ₀.mul (hPA.fromBlocks hPS),
    ((achievable_lower (lam := lam) W).mul (hYA.fromBlocks hYS)).mul (achievable_upper _), ?_⟩
  calc X = Q₀ * X' := by rw [hX'def, ← Matrix.mul_assoc, hQP₀, Matrix.one_mul]
    _ = _ := by
      rw [hfac, hdiag]
      simp only [← Matrix.mul_assoc]
      rw [Matrix.mul_assoc Q₀ (Matrix.fromBlocks 1 0 (C * A') 1), hmove]
      simp only [Matrix.mul_assoc]

/-- **Arbitrary `CNOT` circuits on `2^a` phantom codeblocks** (arXiv:2601.20927,
Thm. `thm:phantom_css_interblock_cnot_circuits`, first part): every invertible logical `CNOT`
circuit `X` on `2^a` blocks is `P * Y` with `P` a permutation of the logical qubits and `Y` a
product of in-block layers and at most `4 (2^a - 1)` transversal layers. -/
theorem exists_isLogicalPerm_mul_achievable :
    ∀ (a : ℕ) (X : Matrix (Fin (2 ^ a)) (Fin (2 ^ a)) (Matrix lam lam F2)), IsUnit X →
      ∃ P Y, IsLogicalPerm P ∧ Achievable (4 * (2 ^ a - 1)) Y ∧ X = P * Y
  | 0, X, hX => by
    have h0 : ∀ b : Fin (2 ^ 0), b = 0 := fun b =>
      Fin.ext (by have := b.isLt; simp only [pow_zero] at this; simp)
    have hXd : X = diagonal fun b => X b b := by
      ext b c : 1
      rw [h0 b, h0 c]; simp
    obtain ⟨u, hu⟩ := hX
    have hXN : X * (↑u⁻¹ : Matrix (Fin (2 ^ 0)) (Fin (2 ^ 0)) (Matrix lam lam F2)) = 1 := by
      rw [← hu]; exact u.mul_inv
    have hdet : (X 0 0).det ≠ 0 := by
      have := congrFun (congrFun hXN 0) 0
      rw [Matrix.mul_apply, Finset.sum_eq_single 0 (fun b _ hb => absurd (h0 b) hb) (by simp),
        Matrix.one_apply_eq] at this
      have hd := congrArg Matrix.det this
      rw [det_mul, det_one] at hd
      exact left_ne_zero_of_mul_eq_one hd
    refine ⟨1, X, isLogicalPerm_one, achievable_zero_of_isInBlock ⟨fun b => X b b, ?_, hXd⟩,
      (Matrix.one_mul _).symm⟩
    intro b; rw [h0 b]; exact hdet
  | a + 1, X, hX => by
    have hXr : IsUnit (Matrix.reindex (halves a).symm (halves a).symm X) := by
      rw [← coe_reindexRingEquiv]
      exact hX.map _
    obtain ⟨P, Y, hP, hY, he⟩ :=
      exists_isLogicalPerm_mul_achievable_sum (exists_isLogicalPerm_mul_achievable a) hXr
    refine ⟨Matrix.reindex (halves a) (halves a) P, Matrix.reindex (halves a) (halves a) Y,
      hP.reindex _, ?_, ?_⟩
    · have h := hY.reindex (halves a)
      rw [Fintype.card_fin] at h
      have h1 : 1 ≤ 2 ^ a := Nat.one_le_two_pow
      have e : 2 * 2 ^ a + 4 * (2 ^ a - 1) + 2 * 2 ^ a = 4 * (2 ^ (a + 1) - 1) := by
        rw [pow_succ]; omega
      rwa [e] at h
    · rw [← coe_reindexRingEquiv, ← map_mul, ← he, coe_reindexRingEquiv]
      ext i j : 1
      simp

/-- **Arbitrary `CNOT` circuits on `2^a` phantom codeblocks, flattened** (arXiv:2601.20927,
Thm. `thm:phantom_css_interblock_cnot_circuits`, first part): for every invertible logical
`CNOT` circuit `X` on `2^a` blocks there are a permutation `σ` of the `2^a k` logical qubits and
a circuit `Y` of in-block layers and at most `4 (2^a - 1)` transversal layers with
`comp X = (comp Y).submatrix σ id`. -/
theorem exists_comp_submatrix_eq_comp_achievable (a : ℕ)
    (X : Matrix (Fin (2 ^ a)) (Fin (2 ^ a)) (Matrix lam lam F2)) (hX : IsUnit X) :
    ∃ σ : Equiv.Perm (Fin (2 ^ a) × lam), ∃ Y, Achievable (4 * (2 ^ a - 1)) Y ∧
      comp _ _ _ _ _ X = (comp _ _ _ _ _ Y).submatrix σ id := by
  obtain ⟨P, Y, ⟨σ, hσ⟩, hY, rfl⟩ := exists_isLogicalPerm_mul_achievable a X hX
  exact ⟨σ, Y, hY, IsLogicalPerm.comp_mul hσ Y⟩

end General

end MultiBlock

end CSSCode
