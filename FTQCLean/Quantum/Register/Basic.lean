/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Logic.Equiv.Prod
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Registers: configurations, cuts, placement and tensor structure

A register is a finite type `ι` of sites together with a basis type `X i` for each site. Its
configurations are the dependent functions `∀ i, X i`, a state vector is a function
`(∀ i, X i) → ℂ`, and an operator is a matrix indexed by configurations. The register of the
qubits `ι` is the special case `X = fun _ ↦ ZMod 2`, whose configurations are `ι → ZMod 2`;
a register of qudits with basis type `α` has configurations `ι → α`. No statement of this
file needs a cast between these spellings: `ι → α` is the dependent function type of the
constant family.

The tensor structure is expressed through equivalences of configuration types:

* a set `S` of sites cuts a configuration into its part on `S` and its part off `S`;
* a sum `ι ⊕ κ` of two registers has configurations that are pairs;
* a product `κ × ι` (several blocks of the same shape) has configurations that are
  `κ`-tuples of block configurations.

The definitions are spelled exactly as the corresponding definitions of the sites layer of the
companion library (`cutEquiv`, `place`, `piKronecker`), so that the two can be identified by
`rfl` if that library becomes a dependency.

Source: Gottesman, Sections 1.3 and 2.4.2 (registers, p. 32), Section 9.1 (blocks).

## Main definitions

* `Register.cut`: the cut of a configuration along a set of sites.
* `Register.blocks`: configurations of `κ × ι` as `κ`-tuples of configurations of `ι`.
* `Register.snocSites`: the sites of `l` levels and one more position as the sites of `l + 1`
  levels.
* `Matrix.kronVec`, `Matrix.piVec`: product vectors of two vectors and of a family of vectors.
* `Matrix.placeOn`: the operator `K ⊗ 1` for `K` acting on the sites of `S`.
* `Matrix.reducedOn`: the partial trace over the sites outside `S`.
* `Matrix.piKron`: the product operator `⨂ i, K i` of a family of single-site matrices,
  rectangular in general.
* `Matrix.sumKron`: the tensor product of matrices on the two parts of a sum of registers.
* `Matrix.onBlocks`: an operator on `κ × ι` read as an operator on `κ` sites.

## Main statements

* `Matrix.placeOn_apply`: the entries of `K ⊗ 1`.
* `Matrix.trace_placeOn_mul`: `Tr ((K ⊗ 1) A) = Tr (K Tr_{Sᶜ} A)`.
* `Matrix.trace_reducedOn`, `Matrix.reducedOn_placeOn`, `Matrix.placeOn_injective`.
* `Matrix.piKron_one_add`: `⨂ i, (1 + B i)` as a sum over sets of sites.
* `Matrix.piKron_sum`, `Matrix.trace_piKron`, `Matrix.piKron_update_add`.
* `Matrix.piKron_mul`, `Matrix.piKron_one`, `Matrix.piKron_conjTranspose`.
* `Matrix.sumKron_mul`, `Matrix.sumKron_conjTranspose`, `Matrix.sumKron_one`.
-/

open Matrix
open scoped Kronecker

variable {ι κ : Type*}

namespace Register

/-- The cut of a configuration of the register `X` along a set `S` of sites: its restriction
to `S` and its restriction to the complement of `S`. -/
def cut [DecidableEq ι] (X : ι → Type*) (S : Finset ι) :
    (∀ i, X i) ≃ (∀ i : {i // i ∈ S}, X i) × (∀ i : {i // i ∉ S}, X i) :=
  Equiv.piEquivPiSubtypeProd (· ∈ S) X

@[simp]
theorem cut_apply_fst [DecidableEq ι] (X : ι → Type*) (S : Finset ι) (σ : ∀ i, X i)
    (i : {i // i ∈ S}) : (cut X S σ).1 i = σ i :=
  rfl

@[simp]
theorem cut_apply_snd [DecidableEq ι] (X : ι → Type*) (S : Finset ι) (σ : ∀ i, X i)
    (i : {i // i ∉ S}) : (cut X S σ).2 i = σ i :=
  rfl

theorem cut_symm_apply_of_mem [DecidableEq ι] {X : ι → Type*} {S : Finset ι}
    (a : ∀ i : {i // i ∈ S}, X i) (y : ∀ i : {i // i ∉ S}, X i) {i : ι} (hi : i ∈ S) :
    (cut X S).symm (a, y) i = a ⟨i, hi⟩ := by
  simp [cut, Equiv.piEquivPiSubtypeProd, hi]

theorem cut_symm_apply_of_notMem [DecidableEq ι] {X : ι → Type*} {S : Finset ι}
    (a : ∀ i : {i // i ∈ S}, X i) (y : ∀ i : {i // i ∉ S}, X i) {i : ι} (hi : i ∉ S) :
    (cut X S).symm (a, y) i = y ⟨i, hi⟩ := by
  simp [cut, Equiv.piEquivPiSubtypeProd, hi]

/-- Two configurations have the same part off `S` exactly when they agree at every site
outside `S`. -/
theorem cut_snd_eq_iff [DecidableEq ι] {X : ι → Type*} {S : Finset ι} (σ τ : ∀ i, X i) :
    (cut X S σ).2 = (cut X S τ).2 ↔ ∀ v ∉ S, σ v = τ v := by
  simp [cut, funext_iff]

/-- Configurations of the sites `κ × ι` as `κ`-tuples of configurations of blocks: block `k`
consists of the sites `(k, i)`. This regroups a register of several blocks as a register whose
sites are the blocks. -/
def blocks (X : κ × ι → Type*) : (∀ p, X p) ≃ ∀ k, ∀ i, X (k, i) where
  toFun f k i := f (k, i)
  invFun g p := g p.1 p.2
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem blocks_apply (X : κ × ι → Type*) (f : ∀ p, X p) (k : κ) (i : ι) :
    blocks X f k i = f (k, i) :=
  rfl

@[simp]
theorem blocks_symm_apply (X : κ × ι → Type*) (g : ∀ k, ∀ i, X (k, i)) (p : κ × ι) :
    (blocks X).symm g p = g p.1 p.2 :=
  rfl

/-- The pairs (tuple, next entry) as the tuples of one more entry, the new one last. For the sites
of concatenated codes: the sites of `l` levels and a position at the finest level are the sites of
`l + 1` levels. -/
def snocSites (ι : Type*) (l : ℕ) : (Fin l → ι) × ι ≃ (Fin (l + 1) → ι) :=
  (Equiv.prodComm _ _).trans (Fin.snocEquiv fun _ ↦ ι)

@[simp] theorem snocSites_apply {ι : Type*} {l : ℕ} (x : (Fin l → ι) × ι) :
    snocSites ι l x = Fin.snoc x.1 x.2 := rfl

end Register

namespace Matrix

section ProductVectors

variable {X Y X' Y' : Type*}

/-- The product vector `ψ ⊗ φ` of two vectors. -/
def kronVec (ψ : X → ℂ) (φ : Y → ℂ) : X × Y → ℂ := fun p => ψ p.1 * φ p.2

/-- A Kronecker product of matrices acts factorwise on a product vector. -/
theorem kronecker_mulVec_kronVec [Fintype X] [Fintype Y] (A : Matrix X' X ℂ) (B : Matrix Y' Y ℂ)
    (ψ : X → ℂ) (φ : Y → ℂ) : (A ⊗ₖ B) *ᵥ kronVec ψ φ = kronVec (A *ᵥ ψ) (B *ᵥ φ) := by
  funext p
  simp only [mulVec, dotProduct, kronVec, kroneckerMap_apply, Fintype.sum_prod_type,
    Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_mul_mul_comm _ _ _ _

theorem kronVec_zero (ψ : X → ℂ) : kronVec ψ (0 : Y → ℂ) = 0 := by
  funext p
  exact mul_zero _

/-- The inner product of two product vectors is the product of the inner products. -/
theorem dotProduct_kronVec [Fintype X] [Fintype Y] (ψ ψ' : X → ℂ) (φ φ' : Y → ℂ) :
    star (kronVec ψ φ) ⬝ᵥ kronVec ψ' φ' = (star ψ ⬝ᵥ ψ') * (star φ ⬝ᵥ φ') := by
  simp only [dotProduct, kronVec, Pi.star_apply, star_mul', Fintype.sum_prod_type,
    Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_mul_mul_comm _ _ _ _

/-- The projector onto a product vector is the Kronecker product of the projectors. -/
theorem vecMulVec_kronVec (ψ : X → ℂ) (φ : Y → ℂ) :
    vecMulVec (kronVec ψ φ) (star (kronVec ψ φ)) =
      vecMulVec ψ (star ψ) ⊗ₖ vecMulVec φ (star φ) := by
  ext p q
  simp only [vecMulVec_apply, kronVec, Pi.star_apply, star_mul', kroneckerMap_apply]
  exact mul_mul_mul_comm _ _ _ _

/-- The product vector `⨂_i φ_i` of a family of vectors. -/
def piVec {κ X : Type*} [Fintype κ] (φ : κ → X → ℂ) : (κ → X) → ℂ := fun x => ∏ i, φ i (x i)

end ProductVectors

section Cut

variable [Fintype ι] [DecidableEq ι] {X : ι → Type*} [∀ i, DecidableEq (X i)]

/-- The operator `K ⊗ 1` on the whole register, for an operator `K` on the sites of `S`. -/
def placeOn (S : Finset ι)
    (K : Matrix (∀ i : {i // i ∈ S}, X i) (∀ i : {i // i ∈ S}, X i) ℂ) :
    Matrix (∀ i, X i) (∀ i, X i) ℂ :=
  reindex (Register.cut X S).symm (Register.cut X S).symm
    (K ⊗ₖ (1 : Matrix (∀ i : {i // i ∉ S}, X i) (∀ i : {i // i ∉ S}, X i) ℂ))

/-- Entries of `K ⊗ 1`: zero unless the two configurations agree off `S`, and then the entry
of `K` at their parts on `S`. -/
theorem placeOn_apply (S : Finset ι)
    (K : Matrix (∀ i : {i // i ∈ S}, X i) (∀ i : {i // i ∈ S}, X i) ℂ) (σ τ : ∀ i, X i) :
    placeOn S K σ τ = if ∀ v ∉ S, σ v = τ v then K (fun v ↦ σ v) (fun v ↦ τ v) else 0 := by
  simp only [placeOn, reindex_apply, Equiv.symm_symm, submatrix_apply, kroneckerMap_apply,
    Matrix.one_apply, mul_ite, mul_one, mul_zero, Register.cut_snd_eq_iff]
  rfl

/-- Entries of `K ⊗ 1` at configurations given by their cuts. -/
theorem placeOn_cut_apply (S : Finset ι)
    (K : Matrix (∀ i : {i // i ∈ S}, X i) (∀ i : {i // i ∈ S}, X i) ℂ)
    (a b : ∀ i : {i // i ∈ S}, X i) (y z : ∀ i : {i // i ∉ S}, X i) :
    placeOn S K ((Register.cut X S).symm (a, y)) ((Register.cut X S).symm (b, z)) =
      if y = z then K a b else 0 := by
  simp [placeOn, Matrix.one_apply]

theorem placeOn_one (S : Finset ι) : placeOn (X := X) S 1 = 1 := by
  simp [placeOn]

theorem placeOn_mul [∀ i, Fintype (X i)] (S : Finset ι)
    (K L : Matrix (∀ i : {i // i ∈ S}, X i) (∀ i : {i // i ∈ S}, X i) ℂ) :
    placeOn S (K * L) = placeOn S K * placeOn S L := by
  simp only [placeOn, reindex_apply, Equiv.symm_symm, submatrix_mul_equiv,
    ← mul_kronecker_mul, mul_one]

theorem placeOn_conjTranspose (S : Finset ι)
    (K : Matrix (∀ i : {i // i ∈ S}, X i) (∀ i : {i // i ∈ S}, X i) ℂ) :
    (placeOn S K)ᴴ = placeOn S Kᴴ := by
  simp [placeOn, conjTranspose_kronecker]

theorem placeOn_add (S : Finset ι)
    (K L : Matrix (∀ i : {i // i ∈ S}, X i) (∀ i : {i // i ∈ S}, X i) ℂ) :
    placeOn S (K + L) = placeOn S K + placeOn S L := by
  ext σ τ
  simp only [placeOn_apply, Matrix.add_apply]
  split_ifs <;> simp

theorem placeOn_smul (S : Finset ι) (c : ℂ)
    (K : Matrix (∀ i : {i // i ∈ S}, X i) (∀ i : {i // i ∈ S}, X i) ℂ) :
    placeOn S (c • K) = c • placeOn S K := by
  ext σ τ
  simp only [placeOn_apply, Matrix.smul_apply]
  split_ifs <;> simp

/-- Placement is injective when every site has a basis state: the entries of `K` are entries
of `K ⊗ 1`. -/
theorem placeOn_injective [∀ i, Nonempty (X i)] (S : Finset ι) :
    Function.Injective (placeOn (X := X) S) := by
  intro K L h
  ext a b
  let y : ∀ i : {i // i ∉ S}, X i := fun _ ↦ Classical.arbitrary _
  simpa [placeOn_cut_apply] using congrFun (congrFun h ((Register.cut X S).symm (a, y)))
    ((Register.cut X S).symm (b, y))

end Cut

section Reduced

variable [Fintype ι] [DecidableEq ι] {X : ι → Type*} [∀ i, Fintype (X i)]

/-- The partial trace of `A` over the sites outside `S`: an operator on the sites of `S`.
For a density operator this is the reduced state on `S`. It is not normalized. -/
def reducedOn (S : Finset ι) (A : Matrix (∀ i, X i) (∀ i, X i) ℂ) :
    Matrix (∀ i : {i // i ∈ S}, X i) (∀ i : {i // i ∈ S}, X i) ℂ :=
  of fun a b ↦ ∑ y : (∀ i : {i // i ∉ S}, X i),
    A ((Register.cut X S).symm (a, y)) ((Register.cut X S).symm (b, y))

theorem reducedOn_apply (S : Finset ι) (A : Matrix (∀ i, X i) (∀ i, X i) ℂ)
    (a b : ∀ i : {i // i ∈ S}, X i) :
    reducedOn S A a b = ∑ y : (∀ i : {i // i ∉ S}, X i),
      A ((Register.cut X S).symm (a, y)) ((Register.cut X S).symm (b, y)) :=
  rfl

/-- Summing a function of configurations along the cut by `S`: first over the part on `S`,
then over the part off `S`. -/
theorem _root_.Register.sum_cut (S : Finset ι) (f : (∀ i, X i) → ℂ) :
    ∑ σ, f σ = ∑ a : (∀ i : {i // i ∈ S}, X i), ∑ y : (∀ i : {i // i ∉ S}, X i),
      f ((Register.cut X S).symm (a, y)) := by
  rw [← Fintype.sum_prod_type', Equiv.sum_comp (Register.cut X S).symm f]

/-- The partial trace is dual to placement: `Tr ((K ⊗ 1) A) = Tr (K Tr_{Sᶜ} A)`. This is the
identity that turns a statement about expectation values of operators supported on `S` into a
statement about reduced states (Gottesman, proof of Proposition 2.12, p. 41). -/
theorem trace_placeOn_mul [∀ i, DecidableEq (X i)] (S : Finset ι)
    (K : Matrix (∀ i : {i // i ∈ S}, X i) (∀ i : {i // i ∈ S}, X i) ℂ)
    (A : Matrix (∀ i, X i) (∀ i, X i) ℂ) :
    (placeOn S K * A).trace = (K * reducedOn S A).trace := by
  simp only [trace, diag_apply, Matrix.mul_apply, reducedOn_apply, Finset.mul_sum,
    Register.sum_cut S,
    placeOn_cut_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm

/-- The partial trace preserves the trace. -/
theorem trace_reducedOn (S : Finset ι) (A : Matrix (∀ i, X i) (∀ i, X i) ℂ) :
    (reducedOn S A).trace = A.trace := by
  simp only [trace, diag_apply, reducedOn_apply, Register.sum_cut S fun σ ↦ A σ σ]

/-- The partial trace is additive. -/
theorem reducedOn_add (S : Finset ι) (A B : Matrix (∀ i, X i) (∀ i, X i) ℂ) :
    reducedOn S (A + B) = reducedOn S A + reducedOn S B := by
  ext a b
  simp [reducedOn_apply, Finset.sum_add_distrib]

/-- The partial trace is homogeneous. -/
theorem reducedOn_smul (S : Finset ι) (c : ℂ) (A : Matrix (∀ i, X i) (∀ i, X i) ℂ) :
    reducedOn S (c • A) = c • reducedOn S A := by
  ext a b
  simp [reducedOn_apply, Finset.mul_sum]

/-- The partial trace commutes with the conjugate transpose. -/
theorem reducedOn_conjTranspose (S : Finset ι) (A : Matrix (∀ i, X i) (∀ i, X i) ℂ) :
    (reducedOn S A)ᴴ = reducedOn S Aᴴ := by
  ext a b
  simp [reducedOn_apply, conjTranspose_apply]

/-- The partial trace of `K ⊗ 1` over the sites outside `S` is `K` times the dimension of the
complementary register. -/
theorem reducedOn_placeOn [∀ i, DecidableEq (X i)] (S : Finset ι)
    (K : Matrix (∀ i : {i // i ∈ S}, X i) (∀ i : {i // i ∈ S}, X i) ℂ) :
    reducedOn S (placeOn S K) = (Fintype.card (∀ i : {i // i ∉ S}, X i) : ℂ) • K := by
  ext a b
  simp [reducedOn_apply, placeOn_cut_apply]

end Reduced

section PiKron

variable [Fintype ι] {X Y Z : ι → Type*}

/-- The product operator `⨂ i, K i` of a family of single-site matrices: its entry at two
configurations is the product of the entries of the factors. The factors may be rectangular,
so this also gives the tensor power of an encoder. -/
def piKron (K : ∀ i, Matrix (X i) (Y i) ℂ) : Matrix (∀ i, X i) (∀ i, Y i) ℂ :=
  of fun x y ↦ ∏ i, K i (x i) (y i)

@[simp]
theorem piKron_apply (K : ∀ i, Matrix (X i) (Y i) ℂ) (x : ∀ i, X i) (y : ∀ i, Y i) :
    piKron K x y = ∏ i, K i (x i) (y i) :=
  rfl

/-- A scalar on every factor of a product operator comes out as their product. -/
theorem piKron_smul (c : ι → ℂ) (K : ∀ i, Matrix (X i) (Y i) ℂ) :
    piKron (fun i => c i • K i) = (∏ i, c i) • piKron K := by
  ext x y
  simp [Finset.prod_mul_distrib]

theorem piKron_mul [DecidableEq ι] [∀ i, Fintype (Y i)] (K : ∀ i, Matrix (X i) (Y i) ℂ)
    (L : ∀ i, Matrix (Y i) (Z i) ℂ) :
    piKron K * piKron L = piKron fun i ↦ K i * L i := by
  ext x z
  simp only [Matrix.mul_apply, piKron_apply, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum fun i j ↦ K i (x i) j * L i j (z i)).symm

@[simp]
theorem piKron_one [∀ i, DecidableEq (X i)] :
    piKron (fun i ↦ (1 : Matrix (X i) (X i) ℂ)) = 1 := by
  ext x y
  simp only [piKron_apply, Matrix.one_apply, Finset.prod_ite_zero, Finset.prod_const_one,
    Finset.mem_univ, forall_const, funext_iff]

theorem piKron_conjTranspose (K : ∀ i, Matrix (X i) (Y i) ℂ) :
    (piKron K)ᴴ = piKron fun i ↦ (K i)ᴴ := by
  ext x y
  simp [conjTranspose_apply]

/-- The sum over choice functions `j` of the product operators `⨂ i, F i (j i)` is the product
operator of the sums `∑ j, F i j`. -/
theorem piKron_sum [DecidableEq ι] {J : ι → Type*} [∀ i, Fintype (J i)]
    (F : ∀ i, J i → Matrix (X i) (Y i) ℂ) :
    ∑ j : (∀ i, J i), piKron (fun i ↦ F i (j i)) = piKron fun i ↦ ∑ j, F i j := by
  ext x y
  simp only [Matrix.sum_apply, piKron_apply]
  exact (Fintype.prod_sum fun i j ↦ F i j (x i) (y i)).symm

/-- An entry of a product operator whose factor at site `i` is replaced by `M`. -/
theorem piKron_update_apply [DecidableEq ι] (K : ∀ i, Matrix (X i) (Y i) ℂ) (i : ι)
    (M : Matrix (X i) (Y i) ℂ) (x : ∀ i, X i) (y : ∀ i, Y i) :
    piKron (Function.update K i M) x y = M (x i) (y i) * ∏ j ∈ {i}ᶜ, K j (x j) (y j) := by
  rw [piKron_apply, Fintype.prod_eq_mul_prod_compl i, Function.update_self]
  congr 1
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  rw [Function.update_of_ne (by simpa using hj)]

/-- The product operator is additive in each factor. -/
theorem piKron_update_add [DecidableEq ι] (K : ∀ i, Matrix (X i) (Y i) ℂ) (i : ι)
    (M N : Matrix (X i) (Y i) ℂ) :
    piKron (Function.update K i (M + N)) =
      piKron (Function.update K i M) + piKron (Function.update K i N) := by
  ext x y
  simp only [Matrix.add_apply, piKron_update_apply, add_mul]

/-- The product operator is homogeneous in each factor. -/
theorem piKron_update_smul [DecidableEq ι] (K : ∀ i, Matrix (X i) (Y i) ℂ) (i : ι) (c : ℂ)
    (M : Matrix (X i) (Y i) ℂ) :
    piKron (Function.update K i (c • M)) = c • piKron (Function.update K i M) := by
  ext x y
  simp only [Matrix.smul_apply, piKron_update_apply, smul_eq_mul, mul_assoc]

/-- The trace of a product operator is the product of the traces of its factors. -/
theorem trace_piKron [DecidableEq ι] [∀ i, Fintype (X i)] (K : ∀ i, Matrix (X i) (X i) ℂ) :
    (piKron K).trace = ∏ i, (K i).trace := by
  simp only [trace, diag_apply, piKron_apply]
  exact (Fintype.prod_sum fun i a ↦ K i a a).symm

/-- Expansion of a product of single-site operators around the identity:
`⨂ i, (1 + B i) = ∑_S ⨂ i, (B i if i ∈ S, else 1)`, a sum over the sets `S` of sites. -/
theorem piKron_one_add [DecidableEq ι] [∀ i, DecidableEq (X i)]
    (B : ∀ i, Matrix (X i) (X i) ℂ) :
    piKron (fun i ↦ 1 + B i) = ∑ S : Finset ι, piKron fun i ↦ if i ∈ S then B i else 1 := by
  ext x y
  simp only [piKron_apply, Matrix.add_apply, Matrix.sum_apply, add_comm (1 : Matrix _ _ ℂ) _]
  rw [Finset.prod_add (fun i ↦ B i (x i) (y i)) fun i ↦ (1 : Matrix (X i) (X i) ℂ) (x i) (y i),
    Finset.powerset_univ]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [← Finset.prod_mul_prod_compl S, Finset.compl_eq_univ_sdiff]
  congr 1 <;> refine Finset.prod_congr rfl fun i hi ↦ ?_
  · rw [ite_eq_left hi]
  · rw [ite_eq_right (Finset.mem_sdiff.1 hi).2]

end PiKron

section Sum

variable {Z W V : ι ⊕ κ → Type*}

/-- The tensor product `A ⊗ B` of a matrix on the sites `ι` and a matrix on the sites `κ`, as a
matrix on the sum register `ι ⊕ κ`. For registers `X` on `ι` and `Y` on `κ` take
`Z = Sum.elim X Y`; for a common basis type `α` take `Z = fun _ ↦ α`, so that the result is a
matrix on `ι ⊕ κ → α`. The factors may be rectangular. -/
def sumKron (A : Matrix (∀ i, Z (.inl i)) (∀ i, W (.inl i)) ℂ)
    (B : Matrix (∀ j, Z (.inr j)) (∀ j, W (.inr j)) ℂ) : Matrix (∀ s, Z s) (∀ s, W s) ℂ :=
  (A ⊗ₖ B).submatrix (Equiv.sumPiEquivProdPi Z) (Equiv.sumPiEquivProdPi W)

theorem sumKron_apply (A : Matrix (∀ i, Z (.inl i)) (∀ i, W (.inl i)) ℂ)
    (B : Matrix (∀ j, Z (.inr j)) (∀ j, W (.inr j)) ℂ) (x : ∀ s, Z s) (y : ∀ s, W s) :
    sumKron A B x y = A (fun i ↦ x (.inl i)) (fun i ↦ y (.inl i)) *
      B (fun j ↦ x (.inr j)) (fun j ↦ y (.inr j)) :=
  rfl

theorem sumKron_mul [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    [∀ s, Fintype (W s)]
    (A : Matrix (∀ i, Z (.inl i)) (∀ i, W (.inl i)) ℂ)
    (B : Matrix (∀ j, Z (.inr j)) (∀ j, W (.inr j)) ℂ)
    (A' : Matrix (∀ i, W (.inl i)) (∀ i, V (.inl i)) ℂ)
    (B' : Matrix (∀ j, W (.inr j)) (∀ j, V (.inr j)) ℂ) :
    sumKron A B * sumKron A' B' = sumKron (A * A') (B * B') := by
  simp only [sumKron, submatrix_mul_equiv, ← mul_kronecker_mul]

theorem sumKron_conjTranspose (A : Matrix (∀ i, Z (.inl i)) (∀ i, W (.inl i)) ℂ)
    (B : Matrix (∀ j, Z (.inr j)) (∀ j, W (.inr j)) ℂ) :
    (sumKron A B)ᴴ = sumKron Aᴴ Bᴴ := by
  simp [sumKron, conjTranspose_kronecker]

@[simp]
theorem sumKron_one [Fintype ι] [Fintype κ] [∀ s, DecidableEq (Z s)] :
    sumKron (Z := Z) (W := Z) 1 1 = 1 := by
  simp [sumKron]

end Sum

section Blocks

variable {X : κ × ι → Type*}

/-- An operator on the register of sites `κ × ι`, read as an operator on the register whose
sites are the blocks `k : κ`, each with basis type the configurations of the block. -/
def onBlocks (A : Matrix (∀ p, X p) (∀ p, X p) ℂ) :
    Matrix (∀ k, ∀ i, X (k, i)) (∀ k, ∀ i, X (k, i)) ℂ :=
  A.submatrix (Register.blocks X).symm (Register.blocks X).symm

@[simp]
theorem onBlocks_apply (A : Matrix (∀ p, X p) (∀ p, X p) ℂ) (x y : ∀ k, ∀ i, X (k, i)) :
    onBlocks A x y = A (fun p ↦ x p.1 p.2) (fun p ↦ y p.1 p.2) :=
  rfl

end Blocks

end Matrix
