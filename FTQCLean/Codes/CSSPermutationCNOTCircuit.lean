/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.CSSPermutationCNOT
import FTQCLean.Clifford.Gate
import Mathlib.LinearAlgebra.Matrix.Transvection

/-!
# The logical action of a CSS permutation automorphism as an explicit CNOT circuit

arXiv:2601.20927 (phantom codes), App. *Conditions for permutation CNOT gate sets*,
Prop. `prop:only_cnot_circuits_css_logical_basis`: a qubit permutation preserving a CSS code acts
on a CSS logical basis by a logical CNOT circuit.

`Codes/CSSPermutationCNOT.lean` proves that the logical action has `X` matrix `A` and `Z` matrix
`B = A^{-T}`. Here the circuit is made explicit:

* `Matrix.exists_eq_prod_transvection_of_det_ne_zero`: every invertible binary matrix is a product
  of transvections `1 + E_{ij}`, `i ≠ j` (from Mathlib's transvection decomposition, the diagonal
  factor being `1` over `F₂`);
* `Matrix.inv_transpose_prod_transvection`: the inverse transpose of a product of transvections
  `1 + E_{ij}` is the product, in the same order, of the transvections `1 + E_{ji}`;
* `CSSCode.exists_permLogicalMatrix_eq_prod_cnot`: the logical symplectic matrix
  `diag(Aᵀ, Bᵀ)` of a permutation automorphism (in the column convention of
  `PauliAut.symplecticMatrix`) is the symplectic matrix of a product of logical CNOT gates
  `PauliAut.cnot`.

This is the binary (Heisenberg-picture) statement. The action on the code space, the logical
Pauli corrections and the phantom-code constructions of the source are not formalized.
-/

open Matrix

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Ordered pairs of distinct indices: the control and the target of a CNOT gate. -/
abbrev CNOTIndex (n : Type*) : Type _ := {p : n × n // p.1 ≠ p.2}

/-- A binary transvection `1 + E_{ij}` is an involution. -/
theorem transvection_one_mul_self {i j : n} (h : i ≠ j) :
    transvection i j (1 : F2) * transvection i j 1 = 1 := by
  rw [transvection_mul_transvection_same _ _ h, CharTwo.add_self_eq_zero, transvection_zero]

omit [Fintype n] in
theorem transvection_transpose {R : Type*} [CommRing R] (i j : n) (c : R) :
    (transvection i j c)ᵀ = transvection j i c := by
  simp [transvection, Matrix.transpose_add, Matrix.transpose_single]

/-- `(1 + E_{ij})^{-T} = 1 + E_{ji}` over `F₂`. -/
theorem inv_transpose_transvection_one {i j : n} (h : i ≠ j) :
    (transvection i j (1 : F2))⁻¹ᵀ = transvection j i 1 := by
  rw [Matrix.inv_eq_right_inv (transvection_one_mul_self h), transvection_transpose]

/-- The inverse transpose of a product of binary transvections `1 + E_{ij}` is the product, in the
same order, of the transvections `1 + E_{ji}`: the `Z` action of a CNOT circuit. -/
theorem inv_transpose_prod_transvection (L : List (CNOTIndex n)) :
    ((L.map fun p => transvection p.val.1 p.val.2 (1 : F2)).prod)⁻¹ᵀ =
      (L.map fun p => transvection p.val.2 p.val.1 (1 : F2)).prod := by
  induction L with
  | nil => simp
  | cons p L ih =>
    simp only [List.map_cons, List.prod_cons]
    rw [Matrix.mul_inv_rev, Matrix.transpose_mul, ih, inv_transpose_transvection_one p.property]

/-- **Every invertible binary matrix is a product of transvections** `1 + E_{ij}` with `i ≠ j`.
Over `F₂` the diagonal factor of Mathlib's decomposition
(`Matrix.diagonal_transvection_induction_of_det_ne_zero`) is the identity, and a transvection
`1 + c E_{ij}` is either the identity or `1 + E_{ij}`. -/
theorem exists_eq_prod_transvection_of_det_ne_zero (M : Matrix n n F2) (hM : M.det ≠ 0) :
    ∃ L : List (CNOTIndex n), M = (L.map fun p => transvection p.val.1 p.val.2 (1 : F2)).prod := by
  refine diagonal_transvection_induction_of_det_ne_zero
    (fun N => ∃ L : List (CNOTIndex n), N = (L.map fun p => transvection p.val.1 p.val.2 1).prod)
    M hM ?_ ?_ ?_
  · intro D hD
    refine ⟨[], ?_⟩
    have hD1 : D = 1 := by
      funext i
      rw [det_diagonal] at hD
      rcases F2.eq_zero_or_eq_one (D i) with h | h
      · exact absurd h (Finset.prod_ne_zero_iff.1 hD i (Finset.mem_univ i))
      · exact h
    simp [hD1]
  · intro t
    rcases F2.eq_zero_or_eq_one t.c with h | h
    · exact ⟨[], by simp [TransvectionStruct.toMatrix, h]⟩
    · exact ⟨[⟨(t.i, t.j), t.hij⟩], by simp [TransvectionStruct.toMatrix, h]⟩
  · rintro A B - - ⟨L, rfl⟩ ⟨L', rfl⟩
    exact ⟨L ++ L', by simp [List.prod_append]⟩

/-- A product of block-diagonal matrices is block diagonal, with the products of the blocks. -/
theorem prod_fromBlocks_diag {α : Type*} (L : List α) (f g : α → Matrix n n F2) :
    (L.map fun a => fromBlocks (f a) 0 0 (g a)).prod =
      fromBlocks (L.map f).prod 0 0 (L.map g).prod := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.prod_cons, ih, fromBlocks_multiply]
    simp

end Matrix

namespace CSSCode

variable {ι lam : Type*} [Fintype ι] [Fintype lam] [DecidableEq lam]

/-- The **logical symplectic matrix** of a qubit permutation in a CSS logical basis, in the column
convention of `PauliAut.symplecticMatrix`: `diag(Aᵀ, Bᵀ)` with `A = permXMatrix`,
`B = permZMatrix` (arXiv:2601.20927, eq. `bias_preserving_circuit_symplectic`). -/
def permLogicalMatrix (x z : lam → ι → F2) (σ : Equiv.Perm ι) :
    Matrix (lam ⊕ lam) (lam ⊕ lam) F2 :=
  fromBlocks (permXMatrix x z σ)ᵀ 0 0 (permZMatrix x z σ)ᵀ

variable (C : CSSCode ι) {σ : Equiv.Perm ι} (hσ : C.IsPermAut σ) (x z : lam → ι → F2)
  (hx : ∀ j, x j ∈ C.C_Z.dual) (hz : ∀ j, z j ∈ C.C_X.dual)
  (hpair : ∀ l j, z l ⬝ᵥ x j = if l = j then 1 else 0)
  (hcard : Fintype.card lam = C.toStabCode.numLogical)
include hσ hx hz hpair hcard

/-- The logical `X` action matrix of a permutation automorphism is invertible. -/
theorem det_permXMatrix_ne_zero : (permXMatrix x z σ).det ≠ 0 := by
  have h := congrArg det (permXMatrix_mul_permZMatrix_transpose C hσ x z hx hz hpair hcard)
  rw [det_mul, det_one] at h
  exact left_ne_zero_of_mul_eq_one h

/-- **A permutation automorphism acts as an explicit logical CNOT circuit** (arXiv:2601.20927,
Prop. `prop:only_cnot_circuits_css_logical_basis`): there is a list of (control, target) pairs of
logical qubits such that the logical symplectic matrix of `σ` is the product of the symplectic
matrices of the CNOT gates `PauliAut.cnot c t`, in that order. -/
theorem exists_permLogicalMatrix_eq_prod_cnot :
    ∃ L : List (CNOTIndex lam), permLogicalMatrix x z σ =
      (L.map fun p => (PauliAut.cnot p.val.1 p.val.2 p.property).symplecticMatrix).prod := by
  obtain ⟨L, hL⟩ := exists_eq_prod_transvection_of_det_ne_zero (permXMatrix x z σ)ᵀ
    (by rw [det_transpose]; exact det_permXMatrix_ne_zero C hσ x z hx hz hpair hcard)
  refine ⟨L.map fun p => ⟨(p.val.2, p.val.1), p.property.symm⟩, ?_⟩
  have hB : (permZMatrix x z σ)ᵀ = ((permXMatrix x z σ)ᵀ)⁻¹ᵀ := by
    rw [permZMatrix_eq C hσ x z hx hz hpair hcard, transpose_transpose, ← transpose_nonsing_inv,
      transpose_transpose]
  have hZ := inv_transpose_prod_transvection L
  rw [← hL] at hZ
  simp only [List.map_map, Function.comp_def, PauliAut.symplecticMatrix_cnot, Symp.cnotMatrix]
  rw [prod_fromBlocks_diag, permLogicalMatrix, hB, hZ, hL]
  rfl

end CSSCode
