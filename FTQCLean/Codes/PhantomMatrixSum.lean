/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.PhantomInterblockCNOT

/-!
# Binary matrices as sums of two invertible matrices

arXiv:2601.20927 (phantom codes), proof of
Lemma `lemma:phantom_css_interblock_cnot_circuits_two_codeblocks`, cites
[Malcolm et al., Lemma IX.7]: a binary square matrix that is not invertible is a sum of two
invertible matrices. This file proves the fact, which removes the hypothesis `hsum` from the
two-block depth bounds of `Codes/PhantomInterblockCNOT.lean`.

The proof: Gaussian elimination writes `U = L D L'` with `L, L'` invertible and `D` diagonal;
a zero diagonal entry `D_{i₀ i₀} = 0` exists when `U` is singular. With `S` the cyclic shift,
`(S v)_i = v_{i+1}`, both `S` and `D + S` are invertible (a vector killed by `D + S` satisfies
`v_{i+1} = D_{ii} v_i`, hence vanishes all the way round the cycle from `i₀`), and over `F₂`
`D = S + (D + S)`.

**Exceptions.** The statement is "invertible *or* a sum of two invertible matrices": an invertible
matrix need not be a sum of two invertible ones. The `1 × 1` matrix `(1)` is the smallest
exception, since the only invertible `1 × 1` binary matrix is `(1)` and `1 + 1 = 0`
(`CSSCode.Interblock.not_sumTwoUnits_one_fin_one`). The source only uses the singular case.

## Main results

* `CSSCode.Interblock.sumTwoUnits_of_det_eq_zero`: a singular binary square matrix is a sum of
  two invertible matrices.
* `CSSCode.Interblock.det_ne_zero_or_sumTwoUnits`: the hypothesis `hsum` of
  `Codes/PhantomInterblockCNOT.lean`, for every finite index type.
* `CSSCode.Interblock.exists_upper'`, `exists_lower'`, `exists_of_det_toBlocks₁₁_ne_zero'`,
  `exists_submatrix_eq_eval'`: the depth bounds without `hsum`.
* `CSSCode.Interblock.exists_perm_det_toBlocks₁₁_ne_zero`: the row-permutation step of the
  footnote to eq. `PLDU` (an invertible `2λ × 2λ` matrix has `λ` rows whose top-left block is
  invertible), the hypothesis `hP`.
* `CSSCode.Interblock.exists_submatrix_eq_eval_of_det_ne_zero`: the two-block lemma with no
  hypothesis beyond invertibility.
-/

open Matrix

namespace CSSCode

namespace Interblock

/-- The cyclic shift `(S v)_i = v_{i + 1}` on `Fin (k + 1)`, used to split a singular diagonal
matrix into two invertible ones (proof of [Malcolm et al., Lemma IX.7] as cited in
arXiv:2601.20927, Lemma `lemma:phantom_css_interblock_cnot_circuits_two_codeblocks`). -/
def cyclicShift (k : ℕ) : Matrix (Fin (k + 1)) (Fin (k + 1)) F2 :=
  Matrix.of fun i j => if j = i + 1 then 1 else 0

theorem cyclicShift_mulVec (k : ℕ) (v : Fin (k + 1) → F2) (i : Fin (k + 1)) :
    (cyclicShift k *ᵥ v) i = v (i + 1) := by
  simp [cyclicShift, mulVec, dotProduct]

open Fin.NatCast in
/-- Every index is reached from `i₀ + 1` by repeated steps `j ↦ j + 1`. -/
theorem forall_of_step {k : ℕ} {P : Fin (k + 1) → Prop} (i₀ : Fin (k + 1))
    (h₀ : P (i₀ + 1)) (hstep : ∀ j, P j → P (j + 1)) (j : Fin (k + 1)) : P j := by
  have key : ∀ t : ℕ, P (i₀ + 1 + (Nat.cast t : Fin (k + 1))) := by
    intro t
    induction t with
    | zero => simpa using h₀
    | succ t ih =>
      have := hstep _ ih
      simpa [Nat.cast_succ, add_assoc] using this
  have := key (j - i₀ - 1).val
  rwa [Fin.cast_val_eq_self, show i₀ + 1 + (j - i₀ - 1) = j by abel] at this

/-- The cyclic shift is invertible. -/
theorem det_cyclicShift_ne_zero (k : ℕ) : (cyclicShift k).det ≠ 0 := by
  intro h
  obtain ⟨v, hv, hSv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
  apply hv
  funext j
  have h1 : ∀ i, v (i + 1) = 0 := fun i => by
    have := congrFun hSv i
    rwa [cyclicShift_mulVec] at this
  simpa using h1 (j - 1)

/-- **A diagonal matrix with a zero entry plus the cyclic shift is invertible**: a vector killed
by `D + S` satisfies `v_{i+1} = D_{ii} v_i` (over `F₂`), and vanishes from `i₀ + 1` on round the
cycle when `D_{i₀ i₀} = 0`. -/
theorem det_diagonal_add_cyclicShift_ne_zero {k : ℕ} (d : Fin (k + 1) → F2) {i₀ : Fin (k + 1)}
    (hi₀ : d i₀ = 0) : (diagonal d + cyclicShift k).det ≠ 0 := by
  intro h
  obtain ⟨v, hv, hSv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
  have hrel : ∀ i, d i * v i + v (i + 1) = 0 := fun i => by
    have := congrFun hSv i
    rwa [add_mulVec, Pi.add_apply, mulVec_diagonal, cyclicShift_mulVec] at this
  apply hv
  funext j
  refine forall_of_step (P := fun j => v j = 0) i₀ ?_ (fun j hj => ?_) j
  · simpa [hi₀] using hrel i₀
  · simpa [hj] using hrel j

/-- Over `F₂`, a diagonal matrix with a zero entry is a sum of two invertible matrices:
`D = S + (D + S)`. -/
theorem sumTwoUnits_diagonal {k : ℕ} (d : Fin (k + 1) → F2) {i₀ : Fin (k + 1)}
    (hi₀ : d i₀ = 0) : SumTwoUnits (diagonal d) := by
  refine ⟨cyclicShift k, diagonal d + cyclicShift k, det_cyclicShift_ne_zero k,
    det_diagonal_add_cyclicShift_ne_zero d hi₀, ?_⟩
  have h2 : cyclicShift k + cyclicShift k = 0 := by
    ext i j
    simp [CharTwo.add_self_eq_zero]
  rw [add_comm (diagonal d), ← add_assoc, h2, zero_add]

/-- Sums of two invertible matrices are preserved by multiplication with invertible matrices on
both sides. -/
theorem SumTwoUnits.mul_mul {lam : Type*} [Fintype lam] [DecidableEq lam]
    {U P Q : Matrix lam lam F2} (hU : SumTwoUnits U) (hP : P.det ≠ 0) (hQ : Q.det ≠ 0) :
    SumTwoUnits (P * U * Q) := by
  obtain ⟨U₁, U₂, h₁, h₂, rfl⟩ := hU
  refine ⟨P * U₁ * Q, P * U₂ * Q, ?_, ?_, by rw [Matrix.mul_add, Matrix.add_mul]⟩ <;>
    simp [det_mul, hP, hQ, h₁, h₂]

/-- **[Malcolm et al., Lemma IX.7]** (as cited in arXiv:2601.20927, proof of
Lemma `lemma:phantom_css_interblock_cnot_circuits_two_codeblocks`), on `Fin (k + 1)`: a singular
binary matrix is a sum of two invertible matrices. -/
theorem sumTwoUnits_of_det_eq_zero_fin {k : ℕ} {U : Matrix (Fin (k + 1)) (Fin (k + 1)) F2}
    (hU : U.det = 0) : SumTwoUnits U := by
  obtain ⟨L, L', d, hLd⟩ := Pivot.exists_list_transvec_mul_mul_list_transvec_eq_diagonal U
  set P := (L.map TransvectionStruct.toMatrix).prod
  set Q := (L'.map TransvectionStruct.toMatrix).prod
  have hP : P.det = 1 := TransvectionStruct.det_toMatrix_prod L
  have hQ : Q.det = 1 := TransvectionStruct.det_toMatrix_prod L'
  have hd : ∃ i₀, d i₀ = 0 := by
    by_contra hne
    push Not at hne
    have := congrArg det hLd
    rw [det_mul, det_mul, hP, hQ, hU, det_diagonal] at this
    simp only [mul_zero] at this
    exact Finset.prod_ne_zero_iff.2 (fun i _ => hne i) this.symm
  obtain ⟨i₀, hi₀⟩ := hd
  have hPu : IsUnit P.det := by rw [hP]; exact isUnit_one
  have hQu : IsUnit Q.det := by rw [hQ]; exact isUnit_one
  have hUeq : U = P⁻¹ * diagonal d * Q⁻¹ := by
    rw [← hLd]
    simp only [Matrix.mul_assoc, mul_nonsing_inv Q hQu, Matrix.mul_one]
    rw [← Matrix.mul_assoc, nonsing_inv_mul P hPu, Matrix.one_mul]
  rw [hUeq]
  exact (sumTwoUnits_diagonal d hi₀).mul_mul (det_inv_ne_zero (by rw [hP]; exact one_ne_zero))
    (det_inv_ne_zero (by rw [hQ]; exact one_ne_zero))

/-- **[Malcolm et al., Lemma IX.7]** (as cited in arXiv:2601.20927, proof of
Lemma `lemma:phantom_css_interblock_cnot_circuits_two_codeblocks`): a singular binary square
matrix, over any finite index type, is a sum of two invertible matrices. -/
theorem sumTwoUnits_of_det_eq_zero {lam : Type*} [Fintype lam] [DecidableEq lam]
    {U : Matrix lam lam F2} (hU : U.det = 0) : SumTwoUnits U := by
  obtain ⟨k, hk⟩ : ∃ k, Fintype.card lam = k + 1 := by
    rcases h : Fintype.card lam with _ | k
    · exfalso
      have : IsEmpty lam := Fintype.card_eq_zero_iff.1 h
      rw [det_isEmpty] at hU
      exact one_ne_zero hU
    · exact ⟨k, rfl⟩
  let e : lam ≃ Fin (k + 1) := Fintype.equivOfCardEq (by rw [hk, Fintype.card_fin])
  have hU' : (Matrix.reindex e e U).det = 0 := by rw [det_reindex_self, hU]
  obtain ⟨V₁, V₂, h₁, h₂, hV⟩ := sumTwoUnits_of_det_eq_zero_fin hU'
  refine ⟨Matrix.reindex e.symm e.symm V₁, Matrix.reindex e.symm e.symm V₂,
    by rwa [det_reindex_self], by rwa [det_reindex_self], ?_⟩
  ext i j
  have := congrFun (congrFun hV (e i)) (e j)
  simpa using this

/-- **Every binary square matrix is invertible or a sum of two invertible matrices**
([Malcolm et al., Lemma IX.7], as cited in arXiv:2601.20927, proof of
Lemma `lemma:phantom_css_interblock_cnot_circuits_two_codeblocks`): the hypothesis `hsum` of
`CSSCode.Interblock.exists_of_det_toBlocks₁₁_ne_zero`. -/
theorem det_ne_zero_or_sumTwoUnits {lam : Type*} [Fintype lam] [DecidableEq lam]
    (U : Matrix lam lam F2) : U.det ≠ 0 ∨ SumTwoUnits U := by
  by_cases h : U.det = 0
  · exact Or.inr (sumTwoUnits_of_det_eq_zero h)
  · exact Or.inl h

/-- **The exception**: the invertible `1 × 1` matrix `(1)` is not a sum of two invertible
matrices, so "invertible or a sum of two invertible matrices" cannot be strengthened to "a sum of
two invertible matrices" ([Malcolm et al., Lemma IX.7], as cited in arXiv:2601.20927). -/
theorem not_sumTwoUnits_one_fin_one : ¬ SumTwoUnits (1 : Matrix (Fin 1) (Fin 1) F2) := by
  rintro ⟨U₁, U₂, h₁, h₂, h⟩
  have e₁ : U₁ 0 0 = 1 := by
    rw [det_unique] at h₁
    exact (ZMod.two_ne_zero_iff_eq_one _).1 h₁
  have e₂ : U₂ 0 0 = 1 := by
    rw [det_unique] at h₂
    exact (ZMod.two_ne_zero_iff_eq_one _).1 h₂
  have := congrFun (congrFun h 0) 0
  rw [Matrix.add_apply, e₁, e₂, Matrix.one_apply_eq] at this
  exact absurd this (by decide)

variable {lam : Type*} [Fintype lam] [DecidableEq lam]

/-- **Unidirectional circuits need depth at most two**, with no matrix hypothesis
(arXiv:2601.20927, Lemma `lemma:phantom_css_interblock_cnot_circuits_two_codeblocks`, second
part): `[[1, U], [0, 1]]` is in-block layers and at most two transversal `CNOT`s. -/
theorem exists_upper' (U : Matrix lam lam F2) :
    ∃ L : List (Gate lam), eval L = fromBlocks 1 U 0 1 ∧ depth L ≤ 2 :=
  exists_upper (det_ne_zero_or_sumTwoUnits U)

/-- The lower-triangular analogue of `exists_upper'`. -/
theorem exists_lower' (L : Matrix lam lam F2) :
    ∃ W : List (Gate lam), eval W = fromBlocks 1 0 L 1 ∧ depth W ≤ 2 :=
  exists_lower (det_ne_zero_or_sumTwoUnits L)

/-- **Depth four when the top-left block is invertible**, with no matrix hypothesis
(arXiv:2601.20927, eq. `PLDU` with `P = 1`). -/
theorem exists_of_det_toBlocks₁₁_ne_zero' {X : Matrix (lam ⊕ lam) (lam ⊕ lam) F2}
    (hX : X.det ≠ 0) (hA : X.toBlocks₁₁.det ≠ 0) :
    ∃ L : List (Gate lam), eval L = X ∧ depth L ≤ 4 :=
  exists_of_det_toBlocks₁₁_ne_zero hX hA det_ne_zero_or_sumTwoUnits

/-- **Arbitrary `CNOT` circuits between two phantom codeblocks** (arXiv:2601.20927,
Lemma `lemma:phantom_css_interblock_cnot_circuits_two_codeblocks`, first part), with `hsum`
discharged: up to a permutation of the logical qubits, every invertible `X` is in-block layers
and at most four transversal `CNOT`s.

The row-permutation hypothesis `hP` is supplied by `exists_perm_det_toBlocks₁₁_ne_zero`, which
gives the hypothesis-free form `exists_submatrix_eq_eval_of_det_ne_zero`. -/
theorem exists_submatrix_eq_eval' {X : Matrix (lam ⊕ lam) (lam ⊕ lam) F2} (hX : X.det ≠ 0)
    (hP : ∃ σ : Equiv.Perm (lam ⊕ lam), (X.submatrix σ id).toBlocks₁₁.det ≠ 0) :
    ∃ σ : Equiv.Perm (lam ⊕ lam), ∃ L : List (Gate lam),
      eval L = X.submatrix σ id ∧ depth L ≤ 4 :=
  exists_submatrix_eq_eval hX hP det_ne_zero_or_sumTwoUnits

/-- **The row-permutation step** (arXiv:2601.20927, footnote to eq. `PLDU`): for an invertible
`X ∈ GL(2k, F₂)` some permutation of the rows makes the top-left `k × k` block invertible. The
first `k` columns of `X` are independent, so their rows span `F₂^k`; a basis among those rows
gives `k` rows forming an invertible matrix, moved to the top by a permutation. -/
theorem exists_perm_det_toBlocks₁₁_ne_zero {X : Matrix (lam ⊕ lam) (lam ⊕ lam) F2}
    (hX : X.det ≠ 0) : ∃ σ : Equiv.Perm (lam ⊕ lam), (X.submatrix σ id).toBlocks₁₁.det ≠ 0 := by
  classical
  let rows : lam ⊕ lam → (lam → F2) := fun r j => X r (Sum.inl j)
  -- the rows of the first `k` columns span `F₂^k`
  have hspan : Submodule.span F2 (Set.range rows) = ⊤ := by
    by_contra hne
    obtain ⟨φ, hφ, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
    let v : lam → F2 := fun j => φ (Pi.single j 1)
    have hφv : ∀ w, φ w = w ⬝ᵥ v := by
      intro w
      conv_lhs => rw [pi_eq_sum_univ w]
      simp only [map_sum, map_smul, smul_eq_mul, dotProduct, v]
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 2
      funext i
      simp [Pi.single_apply, eq_comm]
    have hv0 : v ≠ 0 := by
      intro h
      apply hφ
      ext w
      simp [hφv, h]
    apply hX
    rw [← Matrix.exists_mulVec_eq_zero_iff]
    refine ⟨Sum.elim v 0, fun h => hv0 (funext fun j => congrFun h (Sum.inl j)), ?_⟩
    funext r
    have h0 : φ (rows r) = 0 := hle (Submodule.subset_span ⟨r, rfl⟩)
    rw [hφv] at h0
    simpa [mulVec, dotProduct, Fintype.sum_sum_type, rows] using h0
  -- a basis among the rows
  obtain ⟨b, hbs, hbspan, hbli⟩ := exists_linearIndependent F2 (Set.range rows)
  have hcard : Fintype.card b = Fintype.card lam := by
    have h1 := finrank_span_eq_card hbli
    rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq, hbspan, hspan, finrank_top,
      Module.finrank_fintype_fun_eq_card] at h1
    exact h1.symm
  let e : lam ≃ b := Fintype.equivOfCardEq hcard.symm
  let g : b → lam ⊕ lam := fun x => (hbs x.property).choose
  have hg : ∀ x, rows (g x) = x := fun x => (hbs x.property).choose_spec
  let f : lam → lam ⊕ lam := g ∘ e
  have hf : Function.Injective f := by
    intro i i' h
    have := congrArg rows h
    simp only [f, Function.comp_apply, hg] at this
    exact e.injective (Subtype.ext this)
  let e' : Set.range (Sum.inl : lam → lam ⊕ lam) ≃ Set.range f :=
    (Equiv.ofInjective _ Sum.inl_injective).symm.trans (Equiv.ofInjective f hf)
  let σ : Equiv.Perm (lam ⊕ lam) := e'.extendSubtype
  have hσ : ∀ i, σ (Sum.inl i) = f i := by
    intro i
    have := e'.extendSubtype_apply_of_mem (Sum.inl i) ⟨i, rfl⟩
    rw [this]
    simp [e']
  refine ⟨σ, fun hdet => ?_⟩
  have hrow : (X.submatrix σ id).toBlocks₁₁.row = Subtype.val ∘ e := by
    funext i j
    change X (σ (Sum.inl i)) (Sum.inl j) = _
    rw [hσ]
    exact congrFun (hg (e i)) j
  have hli : LinearIndependent F2 (X.submatrix σ id).toBlocks₁₁.row := by
    rw [hrow]
    exact hbli.comp e e.injective
  have hu := Matrix.linearIndependent_row_iff_isUnit.1 hli
  exact ((Matrix.isUnit_iff_isUnit_det _).1 hu).ne_zero hdet

/-- **Arbitrary `CNOT` circuits between two phantom codeblocks** (arXiv:2601.20927,
Lemma `lemma:phantom_css_interblock_cnot_circuits_two_codeblocks`, first part), with both cited
matrix facts proved: up to a permutation `σ` of the `2k` logical qubits, every invertible `X` is
in-block layers and at most four transversal `CNOT`s. -/
theorem exists_submatrix_eq_eval_of_det_ne_zero {X : Matrix (lam ⊕ lam) (lam ⊕ lam) F2}
    (hX : X.det ≠ 0) :
    ∃ σ : Equiv.Perm (lam ⊕ lam), ∃ L : List (Gate lam),
      eval L = X.submatrix σ id ∧ depth L ≤ 4 :=
  exists_submatrix_eq_eval' hX (exists_perm_det_toBlocks₁₁_ne_zero hX)

end Interblock

end CSSCode
