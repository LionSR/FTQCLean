/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.ProductCodes.HGP
import FTQCLean.Stabilizer.ProductCodes.Homological.HomomorphicCNOT
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Homomorphic CNOTs between hypergraph product codes; puncturing and augmenting

The homomorphic CNOT of `FTQCLean.Stabilizer.ProductCodes.Homological.HomomorphicCNOT` for
hypergraph products: two chain maps of the classical factors induce a CNOT pattern between the
product codes (Xu et al., arXiv:2407.18490, §III.A), and deleting columns of a check matrix and
appending new checks is such a chain map (§III.B), which gives the ancilla codes of the source's
gadgets.

## Main definitions

* `hgpQubitMap`: the qubit map of the hypergraph product induced by two classical chain maps.
* `punctureAugment`, `punctureIncl`, `punctureProj`: the puncture–augment construction.

## Main statements

* `mapAut_homCNOT_hgp`: the hypergraph-product instance of the homomorphic CNOT.
* `mul_punctureIncl_eq`: the puncture–augment homomorphism `H γ₁ = H^S = γ₀ H^{S,+H₀}`
  (Prop. *Puncturing–Augmenting homomorphism*), with no rank hypothesis.
* `mapAut_homCNOT_hgp_punctureAugment`: the resulting CNOT pattern between two product codes.
-/

open Matrix
open scoped Kronecker

/-! ### The hypergraph-product instance -/

section HGP

variable {rA nA rB nB rA' nA' rB' nB' : Type*}
  [Fintype rA] [Fintype nA] [Fintype rB] [Fintype nB]
  [Fintype rA'] [Fintype nA'] [Fintype rB'] [Fintype nB']
  [DecidableEq rA] [DecidableEq nA] [DecidableEq rB] [DecidableEq nB]
  [DecidableEq rA'] [DecidableEq nA'] [DecidableEq rB'] [DecidableEq nB']

omit [Fintype rA] [Fintype nA] [Fintype rB] [Fintype nB] [DecidableEq nA] [DecidableEq rB] in
theorem hgpHX_eq_fromCols (A : Matrix rA nA F2) (B : Matrix rB nB F2) :
    hgpHX A B = Matrix.fromCols (A ⊗ₖ (1 : Matrix nB nB F2)) ((1 : Matrix rA rA F2) ⊗ₖ Bᵀ) :=
  rfl

omit [Fintype rA] [Fintype nA] [Fintype rB] [Fintype nB] [DecidableEq rA] [DecidableEq nB] in
theorem hgpHZ_transpose_eq_fromRows (A : Matrix rA nA F2) (B : Matrix rB nB F2) :
    (hgpHZ A B)ᵀ = Matrix.fromRows ((1 : Matrix nA nA F2) ⊗ₖ Bᵀ) (A ⊗ₖ (1 : Matrix rB rB F2)) := by
  ext (p | p) q <;> simp [hgpHZ, Matrix.kroneckerMap_apply, Matrix.one_apply, eq_comm]

/-- The qubit map of the hypergraph product induced by a chain map `(α₁, α₀)` of the first factor
`nA → rA` (check matrix `A`) and a chain map `(β₁, β₀)` of the second factor `rB → nB` (boundary
`Bᵀ`): `γ₁ = (α₁ ⊗ β₀) ⊕ (α₀ ⊗ β₁)` on `(nA × nB) ⊕ (rA × rB)` (arXiv:2407.18490,
eq. (total_complex_homo)). -/
def hgpQubitMap (α₁ : Matrix nA nA' F2) (α₀ : Matrix rA rA' F2) (β₁ : Matrix rB rB' F2)
    (β₀ : Matrix nB nB' F2) :
    Matrix ((nA × nB) ⊕ (rA × rB)) ((nA' × nB') ⊕ (rA' × rB')) F2 :=
  Matrix.fromBlocks (α₁ ⊗ₖ β₀) 0 0 (α₀ ⊗ₖ β₁)

/-- **Classically induced homomorphic CNOT for hypergraph product codes** (arXiv:2407.18490,
Prop. *Classically induced homomorphism for homological product codes*, `D = 2`). If
`A α₁ = α₀ A'` and `Bᵀ β₁ = β₀ B'ᵀ`, the CNOT pattern of `hgpQubitMap α₁ α₀ β₁ β₀` from
`CSSCode.hgp A B` to `CSSCode.hgp A' B'` preserves the joint stabilizer. -/
theorem mapAut_homCNOT_hgp (A : Matrix rA nA F2) (B : Matrix rB nB F2) (A' : Matrix rA' nA' F2)
    (B' : Matrix rB' nB' F2) (α₁ : Matrix nA nA' F2) (α₀ : Matrix rA rA' F2)
    (β₁ : Matrix rB rB' F2) (β₀ : Matrix nB nB' F2) (hA : A * α₁ = α₀ * A')
    (hB : Bᵀ * β₁ = β₀ * B'ᵀ) :
    ((CSSCode.hgp A B).directSum (CSSCode.hgp A' B')).toStabCode.mapAut
        (PauliAut.homCNOT (hgpQubitMap α₁ α₀ β₁ β₀)) =
      ((CSSCode.hgp A B).directSum (CSSCode.hgp A' B')).toStabCode := by
  refine CSSCode.mapAut_homCNOT_ofCheck _ _ _ _ _ _ _ (α₀ ⊗ₖ β₀) (α₁ ⊗ₖ β₁) ?_ ?_
  · rw [hgpHX_eq_fromCols, hgpHX_eq_fromCols, hgpQubitMap, Matrix.fromCols_mul_fromBlocks,
      Matrix.mul_fromCols]
    simp only [Matrix.mul_zero, add_zero, zero_add, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
      Matrix.mul_one, hA, hB]
  · rw [hgpHZ_transpose_eq_fromRows, hgpHZ_transpose_eq_fromRows, hgpQubitMap,
      Matrix.fromBlocks_mul_fromRows, Matrix.fromRows_mul]
    simp only [Matrix.zero_mul, add_zero, zero_add, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
      Matrix.mul_one, hA, hB]

end HGP

/-! ### Puncturing and augmenting -/

section Puncture

variable {r n m : Type*} [Fintype r] [Fintype n] [Fintype m] [DecidableEq r] [DecidableEq n]

/-- **Puncturing and augmenting** (arXiv:2407.18490, Defs. *Puncturing and shortening* and
*Augmenting and expurgating*): delete the columns of `H` indexed by `S`, then append the new
checks `H₀` on the remaining bits, `H^{S,+H₀} = (H|_{n∖S} ; H₀)`. -/
def punctureAugment (H : Matrix r n F2) (S : Finset n) (H₀ : Matrix m {j // j ∉ S} F2) :
    Matrix (r ⊕ m) {j // j ∉ S} F2 :=
  Matrix.fromRows (H.submatrix id Subtype.val) H₀

/-- The bit map `γ₁` of the puncture–augment homomorphism: the inclusion of the remaining bits
`n ∖ S` into `n` (arXiv:2407.18490, eq. (puncturing_maps)). -/
def punctureIncl (S : Finset n) : Matrix n {j // j ∉ S} F2 :=
  (1 : Matrix n n F2).submatrix id Subtype.val

variable (r m) in
/-- The check map `γ₀ = (I, 0)` of the puncture–augment homomorphism, forgetting the new
checks (arXiv:2407.18490, eq. (puncturing_maps)). -/
def punctureProj : Matrix r (r ⊕ m) F2 :=
  Matrix.fromCols 1 0

omit [Fintype n] in
@[simp] theorem punctureIncl_apply (S : Finset n) (i : n) (j : {j // j ∉ S}) :
    punctureIncl S i j = if i = j.val then 1 else 0 := by
  simp [punctureIncl, Matrix.one_apply]

/-- `x ᵥ* γ₁` restricts `x` to the remaining bits. -/
@[simp] theorem vecMul_punctureIncl (S : Finset n) (x : n → F2) (j : {j // j ∉ S}) :
    (x ᵥ* punctureIncl S) j = x j.val := by
  simp [Matrix.vecMul, dotProduct]

/-- `γ₁ *ᵥ v` extends `v` by zero on the punctured bits. -/
theorem punctureIncl_mulVec (S : Finset n) (v : {j // j ∉ S} → F2) (i : n) :
    (punctureIncl S *ᵥ v) i = if h : i ∈ S then 0 else v ⟨i, h⟩ := by
  simp only [Matrix.mulVec, dotProduct, punctureIncl_apply, ite_mul, one_mul, zero_mul]
  split_ifs with h
  · refine Finset.sum_eq_zero fun j _ => ?_
    simp only [ite_eq_right_iff]
    intro hij
    exact absurd (hij ▸ h) j.property
  · rw [Finset.sum_eq_single ⟨i, h⟩]
    · simp
    · intro j _ hj
      simp only [ite_eq_right_iff]
      intro hij
      exact absurd (Subtype.ext hij.symm) hj
    · intro h'; exact absurd (Finset.mem_univ _) h'

omit [Fintype r] [DecidableEq r] in
theorem mul_punctureIncl (H : Matrix r n F2) (S : Finset n) :
    H * punctureIncl S = H.submatrix id Subtype.val := by
  ext i j
  simp [Matrix.mul_apply]

omit [Fintype n] [DecidableEq n] in
theorem punctureProj_mul_punctureAugment (H : Matrix r n F2) (S : Finset n)
    (H₀ : Matrix m {j // j ∉ S} F2) :
    punctureProj r m * punctureAugment H S H₀ = H.submatrix id Subtype.val := by
  rw [punctureProj, punctureAugment, Matrix.fromCols_mul_fromRows, Matrix.one_mul,
    Matrix.zero_mul, add_zero]

/-- **Puncture–augment homomorphism** (arXiv:2407.18490, Prop. *Puncturing–Augmenting
homomorphism for classical codes*): `H γ₁ = H^S = γ₀ H^{S,+H₀}`.

**Correction (rank hypothesis):** the source writes `γ₀ = (I_{n−k}, 0)` and so takes `H` with
`n − k` rows, that is, of full row rank. With `γ₀ = (I_r, 0)` for the actual number `r` of rows
the identity holds for every `H`. -/
theorem mul_punctureIncl_eq (H : Matrix r n F2) (S : Finset n) (H₀ : Matrix m {j // j ∉ S} F2) :
    H * punctureIncl S = punctureProj r m * punctureAugment H S H₀ := by
  rw [mul_punctureIncl, punctureProj_mul_punctureAugment]

end Puncture

section HGPPuncture

variable {rA nA rB nB m : Type*}
  [Fintype rA] [Fintype nA] [Fintype rB] [Fintype nB] [Fintype m]
  [DecidableEq rA] [DecidableEq nA] [DecidableEq rB] [DecidableEq nB] [DecidableEq m]

/-- **Homomorphic CNOT from a punctured and augmented hypergraph product** (arXiv:2407.18490,
§III.C and Alg. *Horizontal PPMs*). Puncturing the first factor `A` on `S` and augmenting it with
`H₀` gives an ancilla code `hgp (A^{S,+H₀}) B` whose qubits are identified with the qubits of
`hgp A B` outside `S × nB` (and with the old check qubits); the CNOT pattern of this
identification preserves the joint stabilizer. -/
theorem mapAut_homCNOT_hgp_punctureAugment (A : Matrix rA nA F2) (B : Matrix rB nB F2)
    (S : Finset nA) (H₀ : Matrix m {j // j ∉ S} F2) :
    ((CSSCode.hgp A B).directSum (CSSCode.hgp (punctureAugment A S H₀) B)).toStabCode.mapAut
        (PauliAut.homCNOT (hgpQubitMap (punctureIncl S) (punctureProj rA m) 1 1)) =
      ((CSSCode.hgp A B).directSum (CSSCode.hgp (punctureAugment A S H₀) B)).toStabCode :=
  mapAut_homCNOT_hgp _ _ _ _ _ _ _ _ (mul_punctureIncl_eq A S H₀)
    (by rw [Matrix.mul_one, Matrix.one_mul])

end HGPPuncture
