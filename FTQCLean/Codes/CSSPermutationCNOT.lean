/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CSS
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Qubit permutations of a CSS code act as logical CNOT circuits

arXiv:2601.20927 (phantom codes), App. *Conditions for permutation CNOT gate sets*,
Prop. `prop:only_cnot_circuits_css_logical_basis` and Prop. `prop:phantom_gateset_symplectic_css`.

Let `C` be a CSS code and `σ` a permutation of its qubits that preserves both `C_X` and `C_Z`
(`CSSCode.IsPermAut`). Fix a CSS logical basis: words `x_i ∈ C_Z^⊥` and `z_i ∈ C_X^⊥` with
`z_i ⬝ x_j = δ_ij`, one pair for each encoded qubit. The permuted operators are again logical, and

* `CSSCode.permX_sub_mem`: `x_i ∘ σ ≡ ∑_j A_{ij} x_j (mod C_X)` with `A_{ij} = z_j ⬝ (x_i ∘ σ)`;
* `CSSCode.permZ_sub_mem`: `z_i ∘ σ ≡ ∑_j B_{ij} z_j (mod C_Z)` with `B_{ij} = x_j ⬝ (z_i ∘ σ)`;
* `CSSCode.permXMatrix_mul_permZMatrix_transpose`: `A Bᵀ = 1`, so `B = A^{-T}`
  (`CSSCode.permZMatrix_eq`).

So the logical action of `σ` has the symplectic matrix `diag(A, A^{-T})` with `A ∈ GL(k, F₂)`:
it is the action of the logical CNOT circuit with matrix `A` (eq.
`bias_preserving_circuit_symplectic`). This is the binary (Heisenberg-picture) content of the
source's proposition; the action on the code space and the logical Pauli corrections are not
formalized here.

The completeness of the logical basis enters through `CSSCode.sup_span_eq_of_pairing`: the
`X`-stabilizers and the `x_i` span `C_Z^⊥`.
-/

open Matrix Module

namespace CSSCode

variable {ι lam : Type*} [Fintype ι] [Fintype lam] [DecidableEq lam]

/-! ### Completeness of a dually paired logical basis -/

omit [Fintype ι] [Fintype lam] in
/-- A family `x` paired with `z` by `z_l ⬝ x_j = δ_lj` is linearly independent. -/
theorem linearIndependent_of_pairing [Fintype ι] (x z : lam → ι → F2)
    (hpair : ∀ l j, z l ⬝ᵥ x j = if l = j then 1 else 0) : LinearIndependent F2 x := by
  rw [linearIndependent_iff']
  intro s c hc l hl
  have := congrArg (fun v => z l ⬝ᵥ v) hc
  simp only [dotProduct_sum, dotProduct_smul, hpair, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, hl, ite_true, dotProduct_zero] at this
  exact this

/-- **Completeness of a logical basis.** If `S ≤ N`, the words `x_j ∈ N` are paired with words
`z_l` orthogonal to `S` by `z_l ⬝ x_j = δ_lj`, and `dim N = dim S + |lam|`, then `S` and the
`x_j` span `N`. -/
theorem sup_span_eq_of_pairing {S N : LinearCode F2 ι} (hSN : S ≤ N) (x z : lam → ι → F2)
    (hx : ∀ j, x j ∈ N) (hzS : ∀ l, ∀ c ∈ S, z l ⬝ᵥ c = 0)
    (hpair : ∀ l j, z l ⬝ᵥ x j = if l = j then 1 else 0)
    (hdim : finrank F2 N = finrank F2 S + Fintype.card lam) :
    S ⊔ Submodule.span F2 (Set.range x) = N := by
  classical
  have hli := linearIndependent_of_pairing x z hpair
  have hinf : S ⊓ Submodule.span F2 (Set.range x) = ⊥ := by
    rw [eq_bot_iff]
    rintro v ⟨hvS, hvx⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_range_iff_exists_fun F2 |>.1 hvx
    have hc : ∀ l, c l = 0 := by
      intro l
      have := hzS l _ hvS
      simpa [dotProduct_sum, dotProduct_smul, hpair] using this
    simp [hc]
  have hle : S ⊔ Submodule.span F2 (Set.range x) ≤ N :=
    sup_le hSN (Submodule.span_le.2 (Set.range_subset_iff.2 hx))
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq S (Submodule.span F2 (Set.range x))
  rw [hinf, finrank_bot, add_zero, finrank_span_eq_card hli] at h1
  exact Submodule.eq_of_le_of_finrank_le hle (by omega)

/-- In a complete CSS logical basis, a vector of `C_Z^⊥` orthogonal to every `z_l` is an
`X`-stabilizer. -/
theorem mem_C_X_of_pairing (C : CSSCode ι) (x z : lam → ι → F2) (hx : ∀ j, x j ∈ C.C_Z.dual)
    (hz : ∀ j, z j ∈ C.C_X.dual) (hpair : ∀ l j, z l ⬝ᵥ x j = if l = j then 1 else 0)
    (hcard : Fintype.card lam = C.toStabCode.numLogical) {y : ι → F2} (hy : y ∈ C.C_Z.dual)
    (hyz : ∀ l, z l ⬝ᵥ y = 0) : y ∈ C.C_X := by
  classical
  have hdim : finrank F2 C.C_Z.dual = finrank F2 C.C_X + Fintype.card lam := by
    have h1 := LinearCode.finrank_dual_add_finrank C.C_Z
    have h2 := C.numLogical_toStabCode_add
    omega
  have hzS : ∀ l, ∀ c ∈ C.C_X, z l ⬝ᵥ c = 0 := fun l c hc => by
    rw [dotProduct_comm]; exact LinearCode.mem_dual.1 (hz l) c hc
  rw [← sup_span_eq_of_pairing C.orth x z hx hzS hpair hdim, Submodule.mem_sup] at hy
  obtain ⟨c, hc, s, hs, rfl⟩ := hy
  obtain ⟨b, rfl⟩ := Submodule.mem_span_range_iff_exists_fun F2 |>.1 hs
  have hb : ∀ l, b l = 0 := by
    intro l
    have := hyz l
    rw [dotProduct_add, hzS l c hc, zero_add] at this
    simpa [dotProduct_sum, dotProduct_smul, hpair] using this
  simpa [hb] using hc

/-- The `Z` analogue of `mem_C_X_of_pairing`: a vector of `C_X^⊥` orthogonal to every `x_l` is a
`Z`-stabilizer. -/
theorem mem_C_Z_of_pairing (C : CSSCode ι) (x z : lam → ι → F2) (hx : ∀ j, x j ∈ C.C_Z.dual)
    (hz : ∀ j, z j ∈ C.C_X.dual) (hpair : ∀ l j, z l ⬝ᵥ x j = if l = j then 1 else 0)
    (hcard : Fintype.card lam = C.toStabCode.numLogical) {y : ι → F2} (hy : y ∈ C.C_X.dual)
    (hyx : ∀ l, x l ⬝ᵥ y = 0) : y ∈ C.C_Z := by
  classical
  have hdim : finrank F2 C.C_X.dual = finrank F2 C.C_Z + Fintype.card lam := by
    have h1 := LinearCode.finrank_dual_add_finrank C.C_X
    have h2 := C.numLogical_toStabCode_add
    omega
  have hxS : ∀ l, ∀ c ∈ C.C_Z, x l ⬝ᵥ c = 0 := fun l c hc => by
    rw [dotProduct_comm]; exact LinearCode.mem_dual.1 (hx l) c hc
  have hpair' : ∀ l j, x l ⬝ᵥ z j = if l = j then 1 else 0 := by
    intro l j
    rw [dotProduct_comm, hpair]
    simp only [eq_comm]
  rw [← sup_span_eq_of_pairing C.C_Z_le_C_X_dual z x hz hxS hpair' hdim, Submodule.mem_sup] at hy
  obtain ⟨c, hc, s, hs, rfl⟩ := hy
  obtain ⟨b, rfl⟩ := Submodule.mem_span_range_iff_exists_fun F2 |>.1 hs
  have hb : ∀ l, b l = 0 := by
    intro l
    have := hyx l
    rw [dotProduct_add, hxS l c hc, zero_add] at this
    simpa [dotProduct_sum, dotProduct_smul, hpair'] using this
  simpa [hb] using hc

/-! ### Permutation automorphisms -/

/-- A qubit permutation `σ` is an automorphism of the CSS code `C`: it preserves the `X`- and the
`Z`-stabilizer codes (arXiv:2601.20927, eqs. of Prop. `prop:phantom_gateset_symplectic_css`,
`H_x P Hᵀ_z = H_z P Hᵀ_x = 0`). -/
def IsPermAut (C : CSSCode ι) (σ : Equiv.Perm ι) : Prop :=
  (∀ v : ι → F2, v ∘ σ ∈ C.C_X ↔ v ∈ C.C_X) ∧ ∀ v : ι → F2, v ∘ σ ∈ C.C_Z ↔ v ∈ C.C_Z

omit [Fintype ι] in
theorem dotProduct_comp_perm [Fintype ι] (σ : Equiv.Perm ι) (u v : ι → F2) :
    (u ∘ σ) ⬝ᵥ (v ∘ σ) = u ⬝ᵥ v :=
  Fintype.sum_equiv σ _ _ fun _ => rfl

/-- The dual of a code preserved by `σ` is preserved by `σ`. -/
theorem comp_mem_dual {D : LinearCode F2 ι} {σ : Equiv.Perm ι}
    (hD : ∀ v : ι → F2, v ∘ σ ∈ D ↔ v ∈ D) {y : ι → F2} (hy : y ∈ D.dual) : y ∘ σ ∈ D.dual := by
  rw [LinearCode.mem_dual] at hy ⊢
  intro c hc
  have hc' : c ∘ σ.symm ∈ D := by
    rw [← hD]
    convert hc using 1
    funext i; simp
  have := hy _ hc'
  rw [← dotProduct_comp_perm σ] at this
  convert this using 2
  funext i; simp

/-- The logical `X` action matrix `A_{ij} = z_j ⬝ (x_i ∘ σ)` of a qubit permutation. -/
def permXMatrix (x z : lam → ι → F2) (σ : Equiv.Perm ι) : Matrix lam lam F2 :=
  Matrix.of fun i j => z j ⬝ᵥ (x i ∘ σ)

/-- The logical `Z` action matrix `B_{ij} = x_j ⬝ (z_i ∘ σ)` of a qubit permutation. -/
def permZMatrix (x z : lam → ι → F2) (σ : Equiv.Perm ι) : Matrix lam lam F2 :=
  Matrix.of fun i j => x j ⬝ᵥ (z i ∘ σ)

variable (C : CSSCode ι) {σ : Equiv.Perm ι} (hσ : C.IsPermAut σ) (x z : lam → ι → F2)
  (hx : ∀ j, x j ∈ C.C_Z.dual) (hz : ∀ j, z j ∈ C.C_X.dual)
  (hpair : ∀ l j, z l ⬝ᵥ x j = if l = j then 1 else 0)
  (hcard : Fintype.card lam = C.toStabCode.numLogical)
include hσ hx hz hpair hcard

/-- **Logical `X` action of a permutation automorphism** (arXiv:2601.20927,
Prop. `prop:only_cnot_circuits_css_logical_basis`): `X̄_i ∘ σ = ∏_j X̄_j^{A_{ij}}` modulo
`X`-stabilizers. -/
theorem permX_sub_mem (i : lam) :
    x i ∘ σ - ∑ j, permXMatrix x z σ i j • x j ∈ C.C_X := by
  refine C.mem_C_X_of_pairing x z hx hz hpair hcard ?_ fun l => ?_
  · exact Submodule.sub_mem _ (comp_mem_dual hσ.2 (hx i))
      (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hx j))
  · simp [dotProduct_sub, dotProduct_sum, dotProduct_smul, hpair, permXMatrix]

/-- **Logical `Z` action of a permutation automorphism**: `Z̄_i ∘ σ = ∏_j Z̄_j^{B_{ij}}` modulo
`Z`-stabilizers. -/
theorem permZ_sub_mem (i : lam) :
    z i ∘ σ - ∑ j, permZMatrix x z σ i j • z j ∈ C.C_Z := by
  have hpair' : ∀ l j, x l ⬝ᵥ z j = if l = j then 1 else 0 := by
    intro l j
    rw [dotProduct_comm, hpair]
    simp only [eq_comm]
  refine C.mem_C_Z_of_pairing x z hx hz hpair hcard ?_ fun l => ?_
  · exact Submodule.sub_mem _ (comp_mem_dual hσ.1 (hz i))
      (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hz j))
  · simp [dotProduct_sub, dotProduct_sum, dotProduct_smul, hpair', permZMatrix]

/-- **The logical action is a CNOT circuit** (arXiv:2601.20927,
Prop. `prop:only_cnot_circuits_css_logical_basis` and eq. `bias_preserving_circuit_symplectic`):
the `X` and `Z` action matrices satisfy `A Bᵀ = 1`, so the symplectic matrix of the logical action
is `diag(A, A^{-T})`. -/
theorem permXMatrix_mul_permZMatrix_transpose :
    permXMatrix x z σ * (permZMatrix x z σ)ᵀ = 1 := by
  ext i l
  have hX := permX_sub_mem C hσ x z hx hz hpair hcard i
  have hZ := permZ_sub_mem C hσ x z hx hz hpair hcard l
  set cx := x i ∘ σ - ∑ j, permXMatrix x z σ i j • x j with hcx
  set cz := z l ∘ σ - ∑ j, permZMatrix x z σ l j • z j with hcz
  have ex : x i ∘ σ = cx + ∑ j, permXMatrix x z σ i j • x j := (sub_add_cancel _ _).symm
  have ez : z l ∘ σ = cz + ∑ j, permZMatrix x z σ l j • z j := (sub_add_cancel _ _).symm
  have h1 : cz ⬝ᵥ cx = 0 := C.dotProduct_eq_zero' hX hZ
  have h2 : ∀ j, cz ⬝ᵥ x j = 0 := fun j => LinearCode.mem_dual.1 (hx j) cz hZ
  have h3 : ∀ m, z m ⬝ᵥ cx = 0 := fun m => by
    rw [dotProduct_comm]; exact LinearCode.mem_dual.1 (hz m) cx hX
  have key := dotProduct_comp_perm σ (z l) (x i)
  rw [hpair l i, ex, ez] at key
  simp only [add_dotProduct, dotProduct_add, sum_dotProduct, dotProduct_sum, smul_dotProduct,
    dotProduct_smul, h1, h2, h3, hpair, smul_eq_mul, mul_zero, Finset.sum_const_zero, zero_add,
    mul_ite, mul_one, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at key
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.transpose_apply]
  have hsym : (if i = l then (1 : F2) else 0) = if l = i then 1 else 0 := by
    simp only [eq_comm]
  rw [hsym, key]

/-- The `Z` action of a permutation automorphism is the inverse transpose of its `X` action,
`B = A^{-T}` (arXiv:2601.20927, eq. `bias_preserving_circuit_symplectic`). -/
theorem permZMatrix_eq :
    permZMatrix x z σ = (permXMatrix x z σ)⁻¹ᵀ := by
  rw [Matrix.inv_eq_right_inv (permXMatrix_mul_permZMatrix_transpose C hσ x z hx hz hpair hcard),
    Matrix.transpose_transpose]

end CSSCode
