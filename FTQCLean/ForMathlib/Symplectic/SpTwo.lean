/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.LinearAlgebra.SymplecticGroup
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card

/-!
# `Sp(2, R) = SL(2, R)`

For `n = 1` the symplectic group coincides with the special linear group. This is a TODO in
`Mathlib.LinearAlgebra.SymplecticGroup`. For `R = 𝔽₂` it identifies the single-qubit Clifford
group modulo Paulis with `SL(2, 𝔽₂) ≅ S₃`.

* `SymplecticTwo.mul_J_mul_transpose` : `A J Aᵀ = det A • J` for every `2 × 2` matrix.
* `SymplecticTwo.mem_symplecticGroup_iff` : `A ∈ Sp(2, R) ↔ det A = 1`.
* `SymplecticTwo.equivSL` : the group isomorphism `Sp(2, R) ≃* SL(2, R)`.
* `SymplecticTwo.card_symplecticGroup_field` : `|Sp(2, 𝔽_q)| = q (q² - 1)`.

Here `2 × 2` means indexing by `l ⊕ l` with `l` a singleton (`[Unique l]`).
-/

open Matrix

namespace SymplecticTwo

variable {l R : Type*} [Unique l] [DecidableEq l] [CommRing R]

/-- Reindexing `l ⊕ l` with `l` a singleton as `Fin 2`. -/
def e : l ⊕ l ≃ Fin 2 :=
  (Equiv.sumCongr (Equiv.ofUnique l (Fin 1)) (Equiv.ofUnique l (Fin 1))).trans finSumFinEquiv

lemma det_eq (A : Matrix (l ⊕ l) (l ⊕ l) R) :
    A.det = A (.inl default) (.inl default) * A (.inr default) (.inr default) -
      A (.inl default) (.inr default) * A (.inr default) (.inl default) := by
  rw [← det_reindex_self (e (l := l)), det_fin_two]
  rfl

/-- For a `2 × 2` matrix, `A J Aᵀ = det A • J`. -/
theorem mul_J_mul_transpose (A : Matrix (l ⊕ l) (l ⊕ l) R) :
    A * J l R * Aᵀ = A.det • J l R := by
  rw [det_eq]
  ext (i | i) (j | j) <;>
  · obtain rfl := Unique.eq_default i
    obtain rfl := Unique.eq_default j
    simp [J, Matrix.mul_apply, Fintype.sum_sum_type, fromBlocks]
    ring

/-- `Aᵀ J A = det A • J` as well. -/
theorem transpose_mul_J_mul (A : Matrix (l ⊕ l) (l ⊕ l) R) :
    Aᵀ * J l R * A = A.det • J l R := by
  simpa [det_transpose] using mul_J_mul_transpose Aᵀ

lemma J_inr_inl : J l R (.inr default) (.inl default) = 1 := by simp [J]

/-- **`Sp(2, R) = SL(2, R)`**: a `2 × 2` matrix is symplectic iff its determinant is `1`. -/
theorem mem_symplecticGroup_iff {A : Matrix (l ⊕ l) (l ⊕ l) R} :
    A ∈ symplecticGroup l R ↔ A.det = 1 := by
  rw [SymplecticGroup.mem_iff, mul_J_mul_transpose]
  refine ⟨fun h => ?_, fun h => by rw [h, one_smul]⟩
  have := congrFun₂ h (.inr default) (.inl default)
  simpa [J_inr_inl] using this

/-- The group isomorphism `Sp(2, R) ≃* SL(2, R)`. -/
def equivSL : symplecticGroup l R ≃* SpecialLinearGroup (l ⊕ l) R where
  toFun A := ⟨A, mem_symplecticGroup_iff.1 A.property⟩
  invFun B := ⟨B, mem_symplecticGroup_iff.2 B.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

@[simp] lemma coe_equivSL (A : symplecticGroup l R) : ((equivSL A : SpecialLinearGroup _ R) :
    Matrix (l ⊕ l) (l ⊕ l) R) = A := rfl

/-- Reindexing `SL(l ⊕ l)` as `SL(Fin 2)`. -/
def slFin : SpecialLinearGroup (l ⊕ l) R ≃ SpecialLinearGroup (Fin 2) R where
  toFun A := ⟨reindex e e A.val, by rw [det_reindex_self]; exact A.property⟩
  invFun B := ⟨reindex e.symm e.symm B.val, by rw [det_reindex_self]; exact B.property⟩
  left_inv A := Subtype.ext (by simp)
  right_inv B := Subtype.ext (by simp)

/-- `|Sp(2, 𝔽_q)| = |SL(2, 𝔽_q)| = q (q² - 1)`. For `q = 2` this is the order `6` of the
single-qubit Clifford group modulo Paulis and phases. -/
theorem card_symplecticGroup_field {𝔽 : Type*} [Field 𝔽] [Fintype 𝔽] :
    Nat.card (symplecticGroup l 𝔽) = Fintype.card 𝔽 * (Fintype.card 𝔽 ^ 2 - 1) := by
  rw [Nat.card_congr (equivSL.toEquiv.trans (slFin (l := l))),
    card_SL_field]
  simp only [Fin.prod_univ_two, Fin.val_zero, Fin.val_one, pow_zero, pow_one]
  set q := Fintype.card 𝔽
  have hq : 1 < q := Fintype.one_lt_card
  have h : (q ^ 2 - 1) * (q ^ 2 - q) = q * (q ^ 2 - 1) * (q - 1) := by
    have h1 : 1 ≤ q ^ 2 := Nat.one_le_pow _ _ (by omega)
    have h2 : q ≤ q ^ 2 := Nat.le_self_pow (by norm_num) q
    zify [h1, h2, hq.le]
    ring
  rw [h, Nat.mul_div_cancel _ (by omega)]

end SymplecticTwo
