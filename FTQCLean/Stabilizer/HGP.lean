/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CSS
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Hypergraph product CSS codes, LDPC sparsity, surface code, and toric code

Given two binary parity-check matrices `H₁ : Matrix r₁ n₁ F2` and `H₂ : Matrix r₂ n₂ F2`, the
Tillich–Zémor hypergraph product (HGP) constructs a CSS code on `(n₁ × n₂) ⊕ (r₁ × r₂)` qubits
with parity-check matrices
* `HX = [ H₁ ⊗ I_{n₂}  |  I_{r₁} ⊗ H₂ᵀ ]` (`r₁ × n₂` `X`-checks),
* `HZ = [ I_{n₁} ⊗ H₂  |  H₁ᵀ ⊗ I_{r₂} ]` (`n₁ × r₂` `Z`-checks).

The CSS orthogonality `HX * HZᵀ = 0` holds unconditionally over `F2`. The number of encoded
logical qubits satisfies the exact Tillich–Zémor / Künneth formula
`k = k₁ k₂ + k₁ᵀ k₂ᵀ`, where `kᵢ = dim (ker Hᵢ)` and `kᵢᵀ = dim (ker Hᵢᵀ)`. Moreover, bounded
row and column weights of `H₁` and `H₂` imply bounded check weights and qubit degrees for `HX`
and `HZ` (LDPC sparsity preservation), and the quantum distance is bounded below by the minimum
of the classical distances of `ker H₁`, `ker H₂`, `ker H₁ᵀ`, and `ker H₂ᵀ` (with matching upper
bounds whenever the corresponding logical sectors are nontrivial).

Specializing to the open-boundary and cyclic repetition check matrices yields the unrotated
surface code `[[(m + 1)^2 + m^2, 1, m + 1]]` and the toric code `[[2 L^2, 2, L]]` (`L ≥ 2`),
each with check weights at most `4`.

Source: J.-P. Tillich and G. Zémor, *Quantum LDPC codes with positive rate and minimum distance
proportional to the square root of the blocklength*, arXiv:0903.0566v2 (Definition 3,
Propositions 4 and 14, Theorem 15); D. Gottesman, *Surviving as a Quantum Computer in a Classical
World* (draft of 7 May 2024), Chapter 20.

## Main definitions

* `Matrix.RowWeightLe`, `Matrix.ColWeightLe`: row-weight and column-weight LDPC bounds.
* `hgpHX`, `hgpHZ`: the `X`- and `Z`-parity-check matrices of the hypergraph product.
* `CSSCode.hgp`: the Tillich–Zémor hypergraph product CSS code.
* `openRepCheck`, `surfaceCode`: the open repetition check matrix and unrotated surface code.
* `ringRepCheck`, `toricCode`: the cyclic repetition check matrix and toric code.

## Main statements

* `hgpHX_mul_hgpHZ_transpose`: unconditional CSS orthogonality `HX * HZᵀ = 0` (Proposition 4).
* `CSSCode.numLogical_hgp`: exact logical-qubit count `k₁ * k₂ + k₁ᵀ * k₂ᵀ` (Proposition 14).
* `rowWeightLe_hgpHX`, `colWeightLe_hgpHX`, `rowWeightLe_hgpHZ`, `colWeightLe_hgpHZ`:
  LDPC sparsity preservation.
* `CSSCode.min_minDist_le_xDistance_hgp`, `CSSCode.min_minDist_le_zDistance_hgp`,
  `CSSCode.min_minDist_le_distance_hgp`: Tillich–Zémor distance lower bounds (Theorem 15).
* `CSSCode.xDistance_hgp_le_right`, `CSSCode.xDistance_hgp_le_leftTranspose`,
  `CSSCode.zDistance_hgp_le_left`, `CSSCode.zDistance_hgp_le_rightTranspose`:
  distance upper bounds for nontrivial logical sectors.
* `numLogical_surfaceCode`, `card_qubits_surfaceCode`, `distance_surfaceCode`,
  `rowWeightLe_hgpHX_openRepCheck`, `rowWeightLe_hgpHZ_openRepCheck`:
  exact `[[(m + 1)^2 + m^2, 1, m + 1]]` parameters and weight-`≤ 4` checks for `surfaceCode m`.
* `numLogical_toricCode`, `card_qubits_toricCode`, `distance_toricCode`,
  `rowWeightLe_hgpHX_ringRepCheck`, `rowWeightLe_hgpHZ_ringRepCheck`:
  exact `[[2 L^2, 2, L]]` parameters and weight-`≤ 4` checks for `toricCode L hL`.
-/

open Finset Matrix Module
open scoped Kronecker

/-! ### Row-weight and column-weight sparsity predicates -/

namespace Matrix

/-- Every row of `H` has Hamming weight at most `w`. -/
def RowWeightLe {m n α : Type*} [Fintype n] [Zero α] [DecidableEq α]
    (H : Matrix m n α) (w : ℕ) : Prop :=
  ∀ i, hammingNorm (H.row i) ≤ w

/-- Every column of `H` has Hamming weight at most `w`. -/
def ColWeightLe {m n α : Type*} [Fintype m] [Zero α] [DecidableEq α]
    (H : Matrix m n α) (w : ℕ) : Prop :=
  ∀ j, hammingNorm (H.col j) ≤ w

@[simp] theorem rowWeightLe_transpose {m n α : Type*} [Fintype m] [Zero α] [DecidableEq α]
    (H : Matrix m n α) (w : ℕ) : Hᵀ.RowWeightLe w ↔ H.ColWeightLe w :=
  Iff.rfl

@[simp] theorem colWeightLe_transpose {m n α : Type*} [Fintype n] [Zero α] [DecidableEq α]
    (H : Matrix m n α) (w : ℕ) : Hᵀ.ColWeightLe w ↔ H.RowWeightLe w :=
  Iff.rfl

theorem RowWeightLe.mono {m n α : Type*} [Fintype n] [Zero α] [DecidableEq α]
    {H : Matrix m n α} {w w' : ℕ} (h : H.RowWeightLe w) (hww' : w ≤ w') : H.RowWeightLe w' :=
  fun i => (h i).trans hww'

theorem ColWeightLe.mono {m n α : Type*} [Fintype m] [Zero α] [DecidableEq α]
    {H : Matrix m n α} {w w' : ℕ} (h : H.ColWeightLe w) (hww' : w ≤ w') : H.ColWeightLe w' :=
  fun j => (h j).trans hww'

end Matrix

/-! ### Helper lemmas for `F2` and Hamming weights -/

private theorem hammingNorm_prod_ite_left {α β γ : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [Zero γ] [DecidableEq γ] (a₀ : α) (g : β → γ) :
    hammingNorm (fun p : α × β => if a₀ = p.1 then g p.2 else 0) = hammingNorm g := by
  simp only [hammingNorm, Finset.card_filter, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single a₀]
  · simp
  · intro a _ ha
    simp [Ne.symm ha]
  · intro h; exact absurd (Finset.mem_univ a₀) h

private theorem hammingNorm_prod_ite_right {α β γ : Type*} [Fintype α] [Fintype β]
    [DecidableEq β] [Zero γ] [DecidableEq γ] (b₀ : β) (f : α → γ) :
    hammingNorm (fun p : α × β => if b₀ = p.2 then f p.1 else 0) = hammingNorm f := by
  simp only [hammingNorm, Finset.card_filter, Fintype.sum_prod_type_right]
  rw [Finset.sum_eq_single b₀]
  · simp
  · intro b _ hb
    simp [Ne.symm hb]
  · intro h; exact absurd (Finset.mem_univ b₀) h

/-! ### Hypergraph product check matrices and CSS orthogonality -/

/-- The `X`-check matrix `[ H₁ ⊗ I_{n₂} | I_{r₁} ⊗ H₂ᵀ ]` of the hypergraph product of `H₁` and
`H₂` (Tillich–Zémor, Definition 3). -/
def hgpHX {r₁ n₁ r₂ n₂ : Type*} [DecidableEq r₁] [DecidableEq n₂]
    (H₁ : Matrix r₁ n₁ F2) (H₂ : Matrix r₂ n₂ F2) :
    Matrix (r₁ × n₂) ((n₁ × n₂) ⊕ (r₁ × r₂)) F2 :=
  Matrix.of fun i =>
    Sum.elim ((H₁ ⊗ₖ (1 : Matrix n₂ n₂ F2)) i) (((1 : Matrix r₁ r₁ F2) ⊗ₖ H₂ᵀ) i)

/-- The `Z`-check matrix `[ I_{n₁} ⊗ H₂ | H₁ᵀ ⊗ I_{r₂} ]` of the hypergraph product of `H₁` and
`H₂` (Tillich–Zémor, Definition 3). -/
def hgpHZ {r₁ n₁ r₂ n₂ : Type*} [DecidableEq n₁] [DecidableEq r₂]
    (H₁ : Matrix r₁ n₁ F2) (H₂ : Matrix r₂ n₂ F2) :
    Matrix (n₁ × r₂) ((n₁ × n₂) ⊕ (r₁ × r₂)) F2 :=
  Matrix.of fun i =>
    Sum.elim (((1 : Matrix n₁ n₁ F2) ⊗ₖ H₂) i) ((H₁ᵀ ⊗ₖ (1 : Matrix r₂ r₂ F2)) i)

@[simp] theorem hgpHX_apply_inl {r₁ n₁ r₂ n₂ : Type*} [DecidableEq r₁] [DecidableEq n₂]
    (H₁ : Matrix r₁ n₁ F2) (H₂ : Matrix r₂ n₂ F2) (i₁ : r₁) (j₂ : n₂) (j₁ : n₁) (j₂' : n₂) :
    hgpHX H₁ H₂ (i₁, j₂) (Sum.inl (j₁, j₂')) = if j₂ = j₂' then H₁ i₁ j₁ else 0 := by
  simp [hgpHX, Matrix.kroneckerMap_apply, Matrix.one_apply]

@[simp] theorem hgpHX_apply_inr {r₁ n₁ r₂ n₂ : Type*} [DecidableEq r₁] [DecidableEq n₂]
    (H₁ : Matrix r₁ n₁ F2) (H₂ : Matrix r₂ n₂ F2) (i₁ : r₁) (j₂ : n₂) (i₁' : r₁) (i₂ : r₂) :
    hgpHX H₁ H₂ (i₁, j₂) (Sum.inr (i₁', i₂)) = if i₁ = i₁' then H₂ i₂ j₂ else 0 := by
  simp [hgpHX, Matrix.kroneckerMap_apply, Matrix.one_apply]

@[simp] theorem hgpHZ_apply_inl {r₁ n₁ r₂ n₂ : Type*} [DecidableEq n₁] [DecidableEq r₂]
    (H₁ : Matrix r₁ n₁ F2) (H₂ : Matrix r₂ n₂ F2) (j₁ : n₁) (i₂ : r₂) (j₁' : n₁) (j₂ : n₂) :
    hgpHZ H₁ H₂ (j₁, i₂) (Sum.inl (j₁', j₂)) = if j₁ = j₁' then H₂ i₂ j₂ else 0 := by
  simp [hgpHZ, Matrix.kroneckerMap_apply, Matrix.one_apply]

@[simp] theorem hgpHZ_apply_inr {r₁ n₁ r₂ n₂ : Type*} [DecidableEq n₁] [DecidableEq r₂]
    (H₁ : Matrix r₁ n₁ F2) (H₂ : Matrix r₂ n₂ F2) (j₁ : n₁) (i₂ : r₂) (i₁ : r₁) (i₂' : r₂) :
    hgpHZ H₁ H₂ (j₁, i₂) (Sum.inr (i₁, i₂')) = if i₂ = i₂' then H₁ i₁ j₁ else 0 := by
  simp [hgpHZ, Matrix.kroneckerMap_apply, Matrix.one_apply]

/-- Unconditional CSS orthogonality for the hypergraph product: `hgpHX H₁ H₂ * (hgpHZ H₁ H₂)ᵀ = 0`
for all binary matrices `H₁` and `H₂` (Tillich–Zémor, Proposition 4). -/
theorem hgpHX_mul_hgpHZ_transpose {r₁ n₁ r₂ n₂ : Type*}
    [Fintype r₁] [Fintype n₁] [Fintype r₂] [Fintype n₂]
    [DecidableEq r₁] [DecidableEq n₁] [DecidableEq r₂] [DecidableEq n₂]
    (H₁ : Matrix r₁ n₁ F2) (H₂ : Matrix r₂ n₂ F2) :
    hgpHX H₁ H₂ * (hgpHZ H₁ H₂)ᵀ = 0 := by
  ext ⟨i₁, j₂⟩ ⟨j₁, i₂⟩
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply, Fintype.sum_sum_type,
    hgpHX_apply_inl, hgpHX_apply_inr, hgpHZ_apply_inl, hgpHZ_apply_inr,
    Fintype.sum_prod_type]
  have hL : ∑ j₁' : n₁, ∑ j₂' : n₂,
      (if j₂ = j₂' then H₁ i₁ j₁' else 0) * (if j₁ = j₁' then H₂ i₂ j₂' else 0) =
      H₁ i₁ j₁ * H₂ i₂ j₂ := by
    rw [Finset.sum_eq_single j₁]
    · rw [Finset.sum_eq_single j₂]
      · simp
      · intro j₂' _ hj₂'; simp [Ne.symm hj₂']
      · intro h; exact absurd (Finset.mem_univ j₂) h
    · intro j₁' _ hj₁'
      exact Finset.sum_eq_zero fun j₂' _ => by simp [Ne.symm hj₁']
    · intro h; exact absurd (Finset.mem_univ j₁) h
  have hR : ∑ i₁' : r₁, ∑ i₂' : r₂,
      (if i₁ = i₁' then H₂ i₂' j₂ else 0) * (if i₂ = i₂' then H₁ i₁' j₁ else 0) =
      H₁ i₁ j₁ * H₂ i₂ j₂ := by
    rw [Finset.sum_eq_single i₁]
    · rw [Finset.sum_eq_single i₂]
      · simp [mul_comm]
      · intro i₂' _ hi₂'; simp [Ne.symm hi₂']
      · intro h; exact absurd (Finset.mem_univ i₂) h
    · intro i₁' _ hi₁'
      exact Finset.sum_eq_zero fun i₂' _ => by simp [Ne.symm hi₁']
    · intro h; exact absurd (Finset.mem_univ i₁) h
  rw [hL, hR, F2.add_self]

/-- The qubit-index equivalence swapping the two factors of both blocks of a hypergraph product. -/
def hgpSwapEquiv (r₁ n₁ r₂ n₂ : Type*) :
    ((n₁ × n₂) ⊕ (r₁ × r₂)) ≃ ((n₂ × n₁) ⊕ (r₂ × r₁)) :=
  Equiv.sumCongr (Equiv.prodComm n₁ n₂) (Equiv.prodComm r₁ r₂)

/-- Swapping the two input matrices turns `hgpHX` into `hgpHZ` up to coordinate relabeling. -/
theorem hgpHZ_eq_submatrix_hgpHX {r₁ n₁ r₂ n₂ : Type*}
    [DecidableEq n₁] [DecidableEq r₂]
    (H₁ : Matrix r₁ n₁ F2) (H₂ : Matrix r₂ n₂ F2) :
    hgpHZ H₁ H₂ = (hgpHX H₂ H₁).submatrix Prod.swap (hgpSwapEquiv r₁ n₁ r₂ n₂) := by
  ext ⟨j₁, i₂⟩ q
  cases q with
  | inl p =>
    obtain ⟨j₁', j₂⟩ := p
    simp [hgpSwapEquiv]
  | inr p =>
    obtain ⟨i₁, i₂'⟩ := p
    simp [hgpSwapEquiv]

/-- Swapping the two input matrices turns `hgpHZ` into `hgpHX` up to coordinate relabeling. -/
theorem hgpHX_eq_submatrix_hgpHZ {r₁ n₁ r₂ n₂ : Type*}
    [DecidableEq r₁] [DecidableEq n₂]
    (H₁ : Matrix r₁ n₁ F2) (H₂ : Matrix r₂ n₂ F2) :
    hgpHX H₁ H₂ = (hgpHZ H₂ H₁).submatrix Prod.swap (hgpSwapEquiv r₁ n₁ r₂ n₂) := by
  ext ⟨i₁, j₂⟩ q
  cases q with
  | inl p =>
    obtain ⟨j₁, j₂'⟩ := p
    simp [hgpSwapEquiv]
  | inr p =>
    obtain ⟨i₁', i₂⟩ := p
    simp [hgpSwapEquiv]

/-- The Tillich–Zémor hypergraph product CSS code built from two binary parity-check matrices
`H₁` and `H₂` (Tillich–Zémor, Definition 3; Gottesman, Chapter 20). -/
def CSSCode.hgp {r₁ n₁ r₂ n₂ : Type*}
    [Fintype r₁] [Fintype n₁] [Fintype r₂] [Fintype n₂]
    [DecidableEq r₁] [DecidableEq n₁] [DecidableEq r₂] [DecidableEq n₂]
    (H₁ : Matrix r₁ n₁ F2) (H₂ : Matrix r₂ n₂ F2) :
    CSSCode ((n₁ × n₂) ⊕ (r₁ × r₂)) :=
  CSSCode.ofCheck (hgpHX H₁ H₂) (hgpHZ H₁ H₂) (hgpHX_mul_hgpHZ_transpose H₁ H₂)

/-! ### Exact logical dimension formula (Tillich–Zémor Proposition 14) -/

/-- A vector `u : r₁ × n₂ → F2` lies in `ker (hgpHX H₁ H₂)ᵀ` if and only if, viewed as a
`r₁ × n₂` matrix, every column lies in `ker H₁ᵀ` and every row lies in `ker H₂`. -/
theorem mem_ofCheck_hgpHX_transpose_iff {r₁ n₁ r₂ n₂ : Type*}
    [Fintype r₁] [Fintype n₂] [DecidableEq r₁] [DecidableEq n₂]
    (H₁ : Matrix r₁ n₁ F2) (H₂ : Matrix r₂ n₂ F2) (u : r₁ × n₂ → F2) :
    u ∈ LinearCode.ofCheck (hgpHX H₁ H₂)ᵀ ↔
      (∀ j₂ : n₂, (fun i₁ => u (i₁, j₂)) ∈ LinearCode.ofCheck H₁ᵀ) ∧
      (∀ i₁ : r₁, (fun j₂ => u (i₁, j₂)) ∈ LinearCode.ofCheck H₂) := by
  simp only [LinearCode.mem_ofCheck]
  have hInl : ∀ (j₁ : n₁) (j₂ : n₂),
      ((hgpHX H₁ H₂)ᵀ *ᵥ u) (Sum.inl (j₁, j₂)) = (H₁ᵀ *ᵥ fun i₁ => u (i₁, j₂)) j₁ := by
    intro j₁ j₂
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fintype.sum_prod_type,
      hgpHX_apply_inl]
    refine Finset.sum_congr rfl fun i₁ _ => ?_
    rw [Finset.sum_eq_single j₂]
    · simp
    · intro j₂' _ hj₂'; simp [hj₂']
    · intro hmem; exact absurd (Finset.mem_univ j₂) hmem
  have hInr : ∀ (i₁ : r₁) (i₂ : r₂),
      ((hgpHX H₁ H₂)ᵀ *ᵥ u) (Sum.inr (i₁, i₂)) = (H₂ *ᵥ fun j₂ => u (i₁, j₂)) i₂ := by
    intro i₁ i₂
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fintype.sum_prod_type,
      hgpHX_apply_inr]
    rw [Finset.sum_eq_single i₁]
    · simp
    · intro i₁' _ hi₁'
      exact Finset.sum_eq_zero fun j₂ _ => by simp [hi₁']
    · intro hmem; exact absurd (Finset.mem_univ i₁) hmem
  constructor
  · intro hu
    refine ⟨fun j₂ => funext fun j₁ => ?_, fun i₁ => funext fun i₂ => ?_⟩
    · rw [← hInl j₁ j₂, hu]; rfl
    · rw [← hInr i₁ i₂, hu]; rfl
  · rintro ⟨h1, h2⟩
    funext q
    cases q with
    | inl p =>
      rw [hInl p.1 p.2, h1 p.2]; rfl
    | inr p =>
      rw [hInr p.1 p.2, h2 p.1]; rfl

/-- The dimension of `ker (hgpHX H₁ H₂)ᵀ` is `finrank (ker H₁ᵀ) * finrank (ker H₂)`. -/
theorem finrank_ofCheck_hgpHX_transpose {r₁ n₁ r₂ n₂ : Type*}
    [Fintype r₁] [Fintype n₂] [DecidableEq r₁] [DecidableEq n₂]
    (H₁ : Matrix r₁ n₁ F2) (H₂ : Matrix r₂ n₂ F2) :
    Module.finrank F2 (LinearCode.ofCheck (hgpHX H₁ H₂)ᵀ) =
      Module.finrank F2 (LinearCode.ofCheck H₁ᵀ) * Module.finrank F2 (LinearCode.ofCheck H₂) := by
  -- expand the rows of a matrix in the kernel in a basis `b` of `ker H₂`: the coefficients of each
  -- basis vector form an element of `ker H₁ᵀ`
  let b := Module.finBasis F2 (LinearCode.ofCheck H₂)
  let φ : (Fin (Module.finrank F2 (LinearCode.ofCheck H₂)) → LinearCode.ofCheck H₁ᵀ) →ₗ[F2]
      (r₁ × n₂ → F2) :=
    { toFun := fun c p => (∑ k, (c k : r₁ → F2) p.1 • b k : LinearCode.ofCheck H₂).val p.2
      map_add' := fun c c' => by funext p; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun a c => by funext p; simp [Finset.mul_sum, mul_assoc] }
  have hφ : Function.Injective φ := by
    intro c c' h
    funext k
    refine Subtype.ext (funext fun i₁ => ?_)
    refine congrFun (b.equivFun.symm.injective (a₁ := fun k => (c k : r₁ → F2) i₁)
      (a₂ := fun k => (c' k : r₁ → F2) i₁) ?_) k
    rw [b.equivFun_symm_apply, b.equivFun_symm_apply]
    exact Subtype.ext (funext fun j₂ => congrFun h (i₁, j₂))
  have hrange : LinearMap.range φ = LinearCode.ofCheck (hgpHX H₁ H₂)ᵀ := by
    refine le_antisymm ?_ fun u hu => ?_
    · rintro _ ⟨c, rfl⟩
      refine (mem_ofCheck_hgpHX_transpose_iff H₁ H₂ _).2 ⟨fun j₂ => ?_, fun i₁ =>
        (∑ k, (c k : r₁ → F2) i₁ • b k : LinearCode.ofCheck H₂).property⟩
      convert Submodule.sum_mem _ fun k (_ : k ∈ Finset.univ) =>
        Submodule.smul_mem _ ((b k : n₂ → F2) j₂) (c k).property using 1
      funext i₁
      simp [φ, mul_comm]
    · obtain ⟨hcol, hrow⟩ := (mem_ofCheck_hgpHX_transpose_iff H₁ H₂ u).1 hu
      refine ⟨fun k => ⟨fun i₁ => b.equivFun ⟨_, hrow i₁⟩ k, funext fun j₁ => ?_⟩, ?_⟩
      · have h0 : ∑ i₁, H₁ i₁ j₁ • (⟨_, hrow i₁⟩ : LinearCode.ofCheck H₂) = 0 :=
          Subtype.ext (funext fun j₂ => by
            simpa using (show ∑ i₁, H₁ i₁ j₁ * u (i₁, j₂) = 0 from congrFun (hcol j₂) j₁))
        change ∑ i₁, H₁ i₁ j₁ * b.equivFun ⟨_, hrow i₁⟩ k = 0
        simpa only [map_sum, map_smul, map_zero, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          Pi.zero_apply] using congrFun (congrArg b.equivFun h0) k
      · funext p
        exact congrFun (congrArg Subtype.val (b.sum_equivFun ⟨_, hrow p.1⟩)) p.2
  rw [← hrange, LinearMap.finrank_range_of_inj hφ, Module.finrank_pi_fintype, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]

/-- Exact rank relation for `hgpHX H₁ H₂`:
`finrank (ker H₁ᵀ) * finrank (ker H₂) + rank (hgpHX H₁ H₂) = |r₁| * |n₂|`. -/
theorem finrank_mul_add_rank_hgpHX {r₁ n₁ r₂ n₂ : Type*}
    [Fintype r₁] [Finite n₁] [Finite r₂] [Fintype n₂]
    [DecidableEq r₁] [DecidableEq n₂]
    (H₁ : Matrix r₁ n₁ F2) (H₂ : Matrix r₂ n₂ F2) :
    Module.finrank F2 (LinearCode.ofCheck H₁ᵀ) * Module.finrank F2 (LinearCode.ofCheck H₂) +
      (hgpHX H₁ H₂).rank = Fintype.card r₁ * Fintype.card n₂ := by
  have := Fintype.ofFinite n₁
  have := Fintype.ofFinite r₂
  have h := LinearCode.finrank_ofCheck_add_rank (hgpHX H₁ H₂)ᵀ
  rw [finrank_ofCheck_hgpHX_transpose, Matrix.rank_transpose, Fintype.card_prod] at h
  exact h

/-- Exact rank relation for `hgpHZ H₁ H₂`:
`finrank (ker H₁) * finrank (ker H₂ᵀ) + rank (hgpHZ H₁ H₂) = |n₁| * |r₂|`. -/
theorem finrank_mul_add_rank_hgpHZ {r₁ n₁ r₂ n₂ : Type*}
    [Finite r₁] [Fintype n₁] [Fintype r₂] [Finite n₂]
    [DecidableEq n₁] [DecidableEq r₂]
    (H₁ : Matrix r₁ n₁ F2) (H₂ : Matrix r₂ n₂ F2) :
    Module.finrank F2 (LinearCode.ofCheck H₁) * Module.finrank F2 (LinearCode.ofCheck H₂ᵀ) +
      (hgpHZ H₁ H₂).rank = Fintype.card n₁ * Fintype.card r₂ := by
  have := Fintype.ofFinite r₁
  have := Fintype.ofFinite n₂
  have hrank : (hgpHZ H₁ H₂).rank = (hgpHX H₂ H₁).rank := by
    rw [hgpHZ_eq_submatrix_hgpHX]
    exact Matrix.rank_submatrix (hgpHX H₂ H₁) (Equiv.prodComm n₁ r₂) (hgpSwapEquiv r₁ n₁ r₂ n₂)
  rw [hrank]
  have h := finrank_mul_add_rank_hgpHX H₂ H₁
  rw [mul_comm (Module.finrank F2 (LinearCode.ofCheck H₂ᵀ)), mul_comm (Fintype.card r₂)] at h
  exact h

/-- **Tillich–Zémor Proposition 14:** the number of logical qubits encoded by the hypergraph
product CSS code `CSSCode.hgp H₁ H₂` is `k₁ * k₂ + k₁ᵀ * k₂ᵀ`, where
`kᵢ = finrank F2 (LinearCode.ofCheck Hᵢ)` and `kᵢᵀ = finrank F2 (LinearCode.ofCheck Hᵢᵀ)`. -/
theorem CSSCode.numLogical_hgp {r₁ n₁ r₂ n₂ : Type*}
    [Fintype r₁] [Fintype n₁] [Fintype r₂] [Fintype n₂]
    [DecidableEq r₁] [DecidableEq n₁] [DecidableEq r₂] [DecidableEq n₂]
    (H₁ : Matrix r₁ n₁ F2) (H₂ : Matrix r₂ n₂ F2) :
    (CSSCode.hgp H₁ H₂).toStabCode.numLogical =
      Module.finrank F2 (LinearCode.ofCheck H₁) * Module.finrank F2 (LinearCode.ofCheck H₂) +
      Module.finrank F2 (LinearCode.ofCheck H₁ᵀ) * Module.finrank F2 (LinearCode.ofCheck H₂ᵀ) := by
  have hnum : (CSSCode.hgp H₁ H₂).toStabCode.numLogical +
      (hgpHX H₁ H₂).rank + (hgpHZ H₁ H₂).rank =
      Fintype.card n₁ * Fintype.card n₂ + Fintype.card r₁ * Fintype.card r₂ := by
    have h := CSSCode.numLogical_ofCheck_add (hgpHX H₁ H₂) (hgpHZ H₁ H₂)
      (hgpHX_mul_hgpHZ_transpose H₁ H₂)
    rwa [Fintype.card_sum, Fintype.card_prod, Fintype.card_prod] at h
  have hX := finrank_mul_add_rank_hgpHX H₁ H₂
  have hZ := finrank_mul_add_rank_hgpHZ H₁ H₂
  have hn1 := LinearCode.finrank_ofCheck_add_rank H₁
  have hr1 := LinearCode.finrank_ofCheck_add_rank H₁ᵀ
  rw [Matrix.rank_transpose] at hr1
  have hn2 := LinearCode.finrank_ofCheck_add_rank H₂
  have hr2 := LinearCode.finrank_ofCheck_add_rank H₂ᵀ
  rw [Matrix.rank_transpose] at hr2
  set k₁ := Module.finrank F2 (LinearCode.ofCheck H₁)
  set k₁t := Module.finrank F2 (LinearCode.ofCheck H₁ᵀ)
  set k₂ := Module.finrank F2 (LinearCode.ofCheck H₂)
  set k₂t := Module.finrank F2 (LinearCode.ofCheck H₂ᵀ)
  set s₁ := H₁.rank
  set s₂ := H₂.rank
  rw [← hn1, ← hr1, ← hn2, ← hr2] at hnum
  rw [← hr1, ← hn2] at hX
  rw [← hn1, ← hr2] at hZ
  have hpoly : (k₁ + s₁) * (k₂ + s₂) + (k₁t + s₁) * (k₂t + s₂) + (k₁t * k₂ + k₁ * k₂t) =
      (k₁ * k₂ + k₁t * k₂t) + ((k₁t + s₁) * (k₂ + s₂) + (k₁ + s₁) * (k₂t + s₂)) := by
    ring
  change (CSSCode.hgp H₁ H₂).toStabCode.numLogical = k₁ * k₂ + k₁t * k₂t
  omega

/-! ### LDPC sparsity preservation -/

/-- Exact Hamming weight of each row of `hgpHX H₁ H₂`. -/
theorem hammingNorm_row_hgpHX {r₁ n₁ r₂ n₂ : Type*}
    [Fintype r₁] [Fintype n₁] [Fintype r₂] [Fintype n₂]
    [DecidableEq r₁] [DecidableEq n₂]
    (H₁ : Matrix r₁ n₁ F2) (H₂ : Matrix r₂ n₂ F2) (i₁ : r₁) (j₂ : n₂) :
    hammingNorm ((hgpHX H₁ H₂).row (i₁, j₂)) =
      hammingNorm (H₁.row i₁) + hammingNorm (H₂.col j₂) := by
  have hrow : (hgpHX H₁ H₂).row (i₁, j₂) =
      Sum.elim (fun p : n₁ × n₂ => if j₂ = p.2 then H₁.row i₁ p.1 else 0)
        (fun p : r₁ × r₂ => if i₁ = p.1 then H₂.col j₂ p.2 else 0) := by
    funext q
    cases q with
    | inl p => obtain ⟨j₁, j₂'⟩ := p; simp [Matrix.row]
    | inr p => obtain ⟨i₁', i₂⟩ := p; simp [Matrix.row, Matrix.col]
  rw [hrow, hammingNorm_sum_elim, hammingNorm_prod_ite_right j₂ (H₁.row i₁),
    hammingNorm_prod_ite_left i₁ (H₂.col j₂)]

/-- Exact Hamming weight of each left-block column of `hgpHX H₁ H₂`. -/
theorem hammingNorm_col_hgpHX_inl {r₁ n₁ r₂ n₂ : Type*}
    [Fintype r₁] [Fintype n₂] [DecidableEq r₁] [DecidableEq n₂]
    (H₁ : Matrix r₁ n₁ F2) (H₂ : Matrix r₂ n₂ F2) (j₁ : n₁) (j₂ : n₂) :
    hammingNorm ((hgpHX H₁ H₂).col (Sum.inl (j₁, j₂))) = hammingNorm (H₁.col j₁) := by
  have hcol : (hgpHX H₁ H₂).col (Sum.inl (j₁, j₂)) =
      fun p : r₁ × n₂ => if j₂ = p.2 then H₁.col j₁ p.1 else 0 := by
    funext ⟨i₁, j₂'⟩
    simp [Matrix.col, eq_comm]
  rw [hcol, hammingNorm_prod_ite_right j₂ (H₁.col j₁)]

/-- Exact Hamming weight of each right-block column of `hgpHX H₁ H₂`. -/
theorem hammingNorm_col_hgpHX_inr {r₁ n₁ r₂ n₂ : Type*}
    [Fintype r₁] [Fintype n₂] [DecidableEq r₁] [DecidableEq n₂]
    (H₁ : Matrix r₁ n₁ F2) (H₂ : Matrix r₂ n₂ F2) (i₁ : r₁) (i₂ : r₂) :
    hammingNorm ((hgpHX H₁ H₂).col (Sum.inr (i₁, i₂))) = hammingNorm (H₂.row i₂) := by
  have hcol : (hgpHX H₁ H₂).col (Sum.inr (i₁, i₂)) =
      fun p : r₁ × n₂ => if i₁ = p.1 then H₂.row i₂ p.2 else 0 := by
    funext ⟨i₁', j₂⟩
    simp [Matrix.col, Matrix.row, eq_comm]
  rw [hcol, hammingNorm_prod_ite_left i₁ (H₂.row i₂)]

/-- Exact Hamming weight of each row of `hgpHZ H₁ H₂`. -/
theorem hammingNorm_row_hgpHZ {r₁ n₁ r₂ n₂ : Type*}
    [Fintype r₁] [Fintype n₁] [Fintype r₂] [Fintype n₂]
    [DecidableEq n₁] [DecidableEq r₂]
    (H₁ : Matrix r₁ n₁ F2) (H₂ : Matrix r₂ n₂ F2) (j₁ : n₁) (i₂ : r₂) :
    hammingNorm ((hgpHZ H₁ H₂).row (j₁, i₂)) =
      hammingNorm (H₂.row i₂) + hammingNorm (H₁.col j₁) := by
  have hrow : (hgpHZ H₁ H₂).row (j₁, i₂) =
      ((hgpHX H₂ H₁).row (i₂, j₁)) ∘ (hgpSwapEquiv r₁ n₁ r₂ n₂) := by
    funext q
    rw [Matrix.row_apply, hgpHZ_eq_submatrix_hgpHX]
    rfl
  rw [hrow, hammingNorm_comp_equiv, hammingNorm_row_hgpHX]

/-- Exact Hamming weight of each left-block column of `hgpHZ H₁ H₂`. -/
theorem hammingNorm_col_hgpHZ_inl {r₁ n₁ r₂ n₂ : Type*}
    [Fintype n₁] [Fintype r₂] [DecidableEq n₁] [DecidableEq r₂]
    (H₁ : Matrix r₁ n₁ F2) (H₂ : Matrix r₂ n₂ F2) (j₁ : n₁) (j₂ : n₂) :
    hammingNorm ((hgpHZ H₁ H₂).col (Sum.inl (j₁, j₂))) = hammingNorm (H₂.col j₂) := by
  have hcol : (hgpHZ H₁ H₂).col (Sum.inl (j₁, j₂)) =
      ((hgpHX H₂ H₁).col (Sum.inl (j₂, j₁))) ∘ (Equiv.prodComm n₁ r₂) := by
    funext ⟨j₁', i₂⟩
    rw [Matrix.col_apply, hgpHZ_eq_submatrix_hgpHX]
    rfl
  rw [hcol, hammingNorm_comp_equiv, hammingNorm_col_hgpHX_inl]

/-- Exact Hamming weight of each right-block column of `hgpHZ H₁ H₂`. -/
theorem hammingNorm_col_hgpHZ_inr {r₁ n₁ r₂ n₂ : Type*}
    [Fintype n₁] [Fintype r₂] [DecidableEq n₁] [DecidableEq r₂]
    (H₁ : Matrix r₁ n₁ F2) (H₂ : Matrix r₂ n₂ F2) (i₁ : r₁) (i₂ : r₂) :
    hammingNorm ((hgpHZ H₁ H₂).col (Sum.inr (i₁, i₂))) = hammingNorm (H₁.row i₁) := by
  have hcol : (hgpHZ H₁ H₂).col (Sum.inr (i₁, i₂)) =
      ((hgpHX H₂ H₁).col (Sum.inr (i₂, i₁))) ∘ (Equiv.prodComm n₁ r₂) := by
    funext ⟨j₁, i₂'⟩
    rw [Matrix.col_apply, hgpHZ_eq_submatrix_hgpHX]
    rfl
  rw [hcol, hammingNorm_comp_equiv, hammingNorm_col_hgpHX_inr]

/-- LDPC row-weight preservation for `hgpHX`. -/
theorem rowWeightLe_hgpHX {r₁ n₁ r₂ n₂ : Type*}
    [Fintype r₁] [Fintype n₁] [Fintype r₂] [Fintype n₂]
    [DecidableEq r₁] [DecidableEq n₂]
    {H₁ : Matrix r₁ n₁ F2} {H₂ : Matrix r₂ n₂ F2} {r₁w c₂w : ℕ}
    (h₁ : H₁.RowWeightLe r₁w) (h₂ : H₂.ColWeightLe c₂w) :
    (hgpHX H₁ H₂).RowWeightLe (r₁w + c₂w) := by
  rintro ⟨i₁, j₂⟩
  rw [hammingNorm_row_hgpHX]
  exact Nat.add_le_add (h₁ i₁) (h₂ j₂)

/-- LDPC column-weight preservation for `hgpHX`. -/
theorem colWeightLe_hgpHX {r₁ n₁ r₂ n₂ : Type*}
    [Fintype r₁] [Fintype n₂] [DecidableEq r₁] [DecidableEq n₂]
    {H₁ : Matrix r₁ n₁ F2} {H₂ : Matrix r₂ n₂ F2} {c₁w r₂w : ℕ}
    (h₁ : H₁.ColWeightLe c₁w) (h₂ : H₂.RowWeightLe r₂w) :
    (hgpHX H₁ H₂).ColWeightLe (max c₁w r₂w) := by
  rintro (⟨j₁, j₂⟩ | ⟨i₁, i₂⟩)
  · rw [hammingNorm_col_hgpHX_inl]
    exact (h₁ j₁).trans (le_max_left _ _)
  · rw [hammingNorm_col_hgpHX_inr]
    exact (h₂ i₂).trans (le_max_right _ _)

/-- LDPC row-weight preservation for `hgpHZ`. -/
theorem rowWeightLe_hgpHZ {r₁ n₁ r₂ n₂ : Type*}
    [Fintype r₁] [Fintype n₁] [Fintype r₂] [Fintype n₂]
    [DecidableEq n₁] [DecidableEq r₂]
    {H₁ : Matrix r₁ n₁ F2} {H₂ : Matrix r₂ n₂ F2} {c₁w r₂w : ℕ}
    (h₁ : H₁.ColWeightLe c₁w) (h₂ : H₂.RowWeightLe r₂w) :
    (hgpHZ H₁ H₂).RowWeightLe (r₂w + c₁w) := by
  rintro ⟨j₁, i₂⟩
  rw [hammingNorm_row_hgpHZ]
  exact Nat.add_le_add (h₂ i₂) (h₁ j₁)

/-- LDPC column-weight preservation for `hgpHZ`. -/
theorem colWeightLe_hgpHZ {r₁ n₁ r₂ n₂ : Type*}
    [Fintype n₁] [Fintype r₂] [DecidableEq n₁] [DecidableEq r₂]
    {H₁ : Matrix r₁ n₁ F2} {H₂ : Matrix r₂ n₂ F2} {r₁w c₂w : ℕ}
    (h₁ : H₁.RowWeightLe r₁w) (h₂ : H₂.ColWeightLe c₂w) :
    (hgpHZ H₁ H₂).ColWeightLe (max c₂w r₁w) := by
  rintro (⟨j₁, j₂⟩ | ⟨i₁, i₂⟩)
  · rw [hammingNorm_col_hgpHZ_inl]
    exact (h₂ j₂).trans (le_max_left _ _)
  · rw [hammingNorm_col_hgpHZ_inr]
    exact (h₁ i₁).trans (le_max_right _ _)

/-! ### Distance bounds for hypergraph product codes (Tillich–Zémor Theorem 15) -/

private theorem hgpHZ_mulVec_apply {r₁ n₁ r₂ n₂ : Type*}
    [Fintype r₁] [Fintype n₁] [Fintype r₂] [Fintype n₂]
    [DecidableEq n₁] [DecidableEq r₂]
    (H₁ : Matrix r₁ n₁ F2) (H₂ : Matrix r₂ n₂ F2)
    (v : (n₁ × n₂) ⊕ (r₁ × r₂) → F2) (j₁ : n₁) (i₂ : r₂) :
    (hgpHZ H₁ H₂ *ᵥ v) (j₁, i₂) =
      (Matrix.of (fun j₁ j₂ => v (Sum.inl (j₁, j₂))) * H₂ᵀ) j₁ i₂ +
        (H₁ᵀ * Matrix.of (fun i₁ i₂ => v (Sum.inr (i₁, i₂)))) j₁ i₂ := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
    hgpHZ_apply_inl, hgpHZ_apply_inr, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
  congr 1
  · rw [Finset.sum_eq_single j₁]
    · simp [mul_comm]
    · exact fun j₁' _ hj₁' => Finset.sum_eq_zero fun j₂ _ => by simp [Ne.symm hj₁']
    · exact fun hm => absurd (Finset.mem_univ j₁) hm
  · refine Finset.sum_congr rfl fun i₁ _ => ?_
    rw [Finset.sum_eq_single i₂]
    · simp
    · exact fun i₂' _ hi₂' => by simp [Ne.symm hi₂']
    · exact fun hm => absurd (Finset.mem_univ i₂) hm

private theorem hgpHZ_mulVec_eq_zero_iff {r₁ n₁ r₂ n₂ : Type*}
    [Fintype r₁] [Fintype n₁] [Fintype r₂] [Fintype n₂]
    [DecidableEq n₁] [DecidableEq r₂]
    (H₁ : Matrix r₁ n₁ F2) (H₂ : Matrix r₂ n₂ F2)
    (v : (n₁ × n₂) ⊕ (r₁ × r₂) → F2) :
    hgpHZ H₁ H₂ *ᵥ v = 0 ↔
      Matrix.of (fun j₁ j₂ => v (Sum.inl (j₁, j₂))) * H₂ᵀ =
        H₁ᵀ * Matrix.of (fun i₁ i₂ => v (Sum.inr (i₁, i₂))) := by
  simp only [funext_iff, Prod.forall, hgpHZ_mulVec_apply, Pi.zero_apply, CharTwo.add_eq_zero,
    ← Matrix.ext_iff]

private theorem vecMul_hgpHX_eq_iff {r₁ n₁ r₂ n₂ : Type*}
    [Fintype r₁] [Fintype n₂] [DecidableEq r₁] [DecidableEq n₂]
    (H₁ : Matrix r₁ n₁ F2) (H₂ : Matrix r₂ n₂ F2)
    (W : Matrix r₁ n₂ F2) (v : (n₁ × n₂) ⊕ (r₁ × r₂) → F2) :
    (fun q : r₁ × n₂ => W q.1 q.2) ᵥ* hgpHX H₁ H₂ = v ↔
      H₁ᵀ * W = Matrix.of (fun j₁ j₂ => v (Sum.inl (j₁, j₂))) ∧
        W * H₂ᵀ = Matrix.of (fun i₁ i₂ => v (Sum.inr (i₁, i₂))) := by
  have hL : ∀ j₁ j₂, ((fun q : r₁ × n₂ => W q.1 q.2) ᵥ* hgpHX H₁ H₂) (Sum.inl (j₁, j₂)) =
      (H₁ᵀ * W) j₁ j₂ := by
    intro j₁ j₂
    simp only [Matrix.vecMul, dotProduct, Fintype.sum_prod_type, hgpHX_apply_inl,
      Matrix.mul_apply, Matrix.transpose_apply]
    refine Finset.sum_congr rfl fun i₁ _ => ?_
    rw [Finset.sum_eq_single j₂]
    · simp [mul_comm]
    · intro j₂' _ hj₂'; simp [hj₂']
    · intro hm; exact absurd (Finset.mem_univ j₂) hm
  have hR : ∀ i₁ i₂, ((fun q : r₁ × n₂ => W q.1 q.2) ᵥ* hgpHX H₁ H₂) (Sum.inr (i₁, i₂)) =
      (W * H₂ᵀ) i₁ i₂ := by
    intro i₁ i₂
    simp only [Matrix.vecMul, dotProduct, Fintype.sum_prod_type, hgpHX_apply_inr,
      Matrix.mul_apply, Matrix.transpose_apply]
    rw [Finset.sum_eq_single i₁]
    · simp
    · intro i₁' _ hi₁'
      exact Finset.sum_eq_zero fun j₂ _ => by simp [hi₁']
    · intro hm; exact absurd (Finset.mem_univ i₁) hm
  constructor
  · intro hv
    constructor
    · ext j₁ j₂
      rw [← hL, hv]; rfl
    · ext i₁ i₂
      rw [← hR, hv]; rfl
  · rintro ⟨h1, h2⟩
    funext q
    cases q with
    | inl p =>
      rw [hL, h1]; rfl
    | inr p =>
      rw [hR, h2]; rfl

/-- Symmetry between `Z`-distance of `hgp H₁ H₂` and `X`-distance of `hgp H₂ H₁`. -/
theorem CSSCode.zDistGE_hgp_iff {r₁ n₁ r₂ n₂ : Type*}
    [Fintype r₁] [Fintype n₁] [Fintype r₂] [Fintype n₂]
    [DecidableEq r₁] [DecidableEq n₁] [DecidableEq r₂] [DecidableEq n₂]
    (H₁ : Matrix r₁ n₁ F2) (H₂ : Matrix r₂ n₂ F2) (d : ℕ) :
    (CSSCode.hgp H₁ H₂).ZDistGE d ↔ (CSSCode.hgp H₂ H₁).XDistGE d := by
  let e := hgpSwapEquiv r₁ n₁ r₂ n₂
  have hmul : ∀ z : (n₁ × n₂) ⊕ (r₁ × r₂) → F2,
      hgpHX H₁ H₂ *ᵥ z = 0 ↔ hgpHZ H₂ H₁ *ᵥ (z ∘ e.symm) = 0 := by
    intro z
    have hcomp : ∀ p : r₁ × n₂, (hgpHX H₁ H₂ *ᵥ z) p = (hgpHZ H₂ H₁ *ᵥ (z ∘ e.symm)) p.swap := by
      intro p
      simp only [Matrix.mulVec, dotProduct, hgpHX_eq_submatrix_hgpHZ, Matrix.submatrix_apply]
      exact Fintype.sum_equiv e _ _ fun q => by simp [e]
    constructor
    · intro hz
      funext ⟨j₂, i₁⟩
      simpa using (hcomp (i₁, j₂)).symm.trans (congrFun hz (i₁, j₂))
    · intro hz
      funext p
      exact (hcomp p).trans (congrFun hz p.swap)
  have hgen : ∀ z : (n₁ × n₂) ⊕ (r₁ × r₂) → F2,
      z ∈ LinearCode.ofGenerator (hgpHZ H₁ H₂) ↔
        z ∘ e.symm ∈ LinearCode.ofGenerator (hgpHX H₂ H₁) := by
    intro z
    simp only [LinearCode.mem_ofGenerator]
    constructor
    · rintro ⟨c, hc⟩
      refine ⟨c ∘ Prod.swap, ?_⟩
      funext q'
      have h := congrFun hc (e.symm q')
      simp only [Matrix.vecMul, dotProduct, hgpHZ_eq_submatrix_hgpHX, Matrix.submatrix_apply,
        Function.comp_apply] at h ⊢
      rw [← h]
      exact (Fintype.sum_equiv (Equiv.prodComm n₁ r₂)
        (fun p => c p * hgpHX H₂ H₁ p.swap (e (e.symm q')))
        (fun p => c p.swap * hgpHX H₂ H₁ p q')
        (fun p => by simp)).symm
    · rintro ⟨c, hc⟩
      refine ⟨c ∘ Prod.swap, ?_⟩
      funext q
      have h := congrFun hc (e q)
      simp only [Matrix.vecMul, dotProduct, hgpHZ_eq_submatrix_hgpHX, Matrix.submatrix_apply,
        Function.comp_apply] at h ⊢
      rw [e.symm_apply_apply] at h
      rw [← h]
      exact Fintype.sum_equiv (Equiv.prodComm n₁ r₂)
        (fun p => c p.swap * hgpHX H₂ H₁ p.swap (e q))
        (fun p => c p * hgpHX H₂ H₁ p (e q))
        (fun p => by simp)
  simp only [CSSCode.hgp, CSSCode.zDistGE_ofCheck_iff, CSSCode.xDistGE_ofCheck_iff]
  constructor
  · intro h z hz hw
    have hz' : hgpHX H₁ H₂ *ᵥ (z ∘ e) = 0 :=
      (hmul (z ∘ e)).2 (by simpa [Function.comp_assoc] using hz)
    have hw' : hammingNorm (z ∘ e) < d := by rwa [hammingNorm_comp_equiv]
    have hmem := (hgen (z ∘ e)).1 (h (z ∘ e) hz' hw')
    simpa [Function.comp_assoc] using hmem
  · intro h z hz hw
    have hw' : hammingNorm (z ∘ e.symm) < d := by rwa [hammingNorm_comp_equiv]
    exact (hgen z).2 (h (z ∘ e.symm) ((hmul z).1 hz) hw')

/-- The `Z`-distance of `CSSCode.hgp H₁ H₂` equals the `X`-distance of `CSSCode.hgp H₂ H₁`. -/
theorem CSSCode.zDistance_hgp_eq_xDistance_swap {r₁ n₁ r₂ n₂ : Type*}
    [Fintype r₁] [Fintype n₁] [Fintype r₂] [Fintype n₂]
    [DecidableEq r₁] [DecidableEq n₁] [DecidableEq r₂] [DecidableEq n₂]
    (H₁ : Matrix r₁ n₁ F2) (H₂ : Matrix r₂ n₂ F2) :
    (CSSCode.hgp H₁ H₂).zDistance = (CSSCode.hgp H₂ H₁).xDistance := by
  refine ENat.eq_of_forall_natCast_le_iff fun d => ?_
  rw [CSSCode.le_zDistance_iff, CSSCode.le_xDistance_iff, CSSCode.zDistGE_hgp_iff]

/-- If the columns of `A` lie in the range of `M`, the rows of `B` in the row space of `N`, and
`A * N = M * B`, then one matrix `W` has `M * W = A` and `W * N = B`. -/
private theorem exists_mul_eq_and_mul_eq {K l m n o : Type*} [Field K] [Finite l] [Fintype m]
    [Fintype n] {M : Matrix l m K} {N : Matrix n o K}
    (U V : Matrix m n K) (h : M * U * N = M * (V * N)) :
    ∃ W, M * W = M * U ∧ W * N = V * N := by
  classical
  have := Fintype.ofFinite l
  -- `G` is a generalized inverse of `M`
  obtain ⟨G, hG⟩ : ∃ G : Matrix m l K, M * G * M = M := by
    obtain ⟨g, hg⟩ := M.mulVecLin.rangeRestrict.exists_rightInverse_of_surjective
      (LinearMap.range_rangeRestrict _)
    obtain ⟨g', hg'⟩ := g.exists_extend
    refine ⟨LinearMap.toMatrix' g', Matrix.mulVecLin_injective (LinearMap.ext fun x => ?_)⟩
    have h1 := congrArg Subtype.val (LinearMap.congr_fun hg (M.mulVecLin.rangeRestrict x))
    have h2 := LinearMap.congr_fun hg' (M.mulVecLin.rangeRestrict x)
    simp only [mulVecLin_mul, LinearMap.mulVecLin_toMatrix', LinearMap.comp_apply] at h1 h2 ⊢
    exact (congrArg M.mulVecLin h2).trans h1
  refine ⟨U + (1 - G * M) * (V - U), ?_, ?_⟩
  · have h0 : M * (1 - G * M) = 0 := by
      rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hG, sub_self]
    rw [Matrix.mul_add, ← Matrix.mul_assoc, h0, Matrix.zero_mul, add_zero]
  · have h0 : M * ((V - U) * N) = 0 := by
      rw [Matrix.sub_mul, Matrix.mul_sub, ← h, Matrix.mul_assoc, sub_self]
    rw [Matrix.add_mul, Matrix.mul_assoc, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc G, h0,
      Matrix.mul_zero, sub_zero, Matrix.sub_mul, add_sub_cancel]

/-- Let `A * H₂ᵀ = H₁ᵀ * B`. If `A` has fewer nonzero entries than the minimum distance of
`ker H₂`, then the columns of `A` lie in the row space of `H₁`: a combination `x ᵥ* A` with
`H₁ᵀ`-syndrome zero is a codeword of `ker H₂` of too small weight. -/
private theorem exists_transpose_mul_eq {r₁ n₁ r₂ n₂ : Type*}
    [Fintype r₁] [Fintype n₁] [Fintype n₂] [Finite r₂]
    {H₁ : Matrix r₁ n₁ F2} {H₂ : Matrix r₂ n₂ F2} {A : Matrix n₁ n₂ F2}
    {B : Matrix r₁ r₂ F2} (hAB : A * H₂ᵀ = H₁ᵀ * B) {d : ℕ}
    (hd : (d : ℕ∞) ≤ ClassicalCode.minDist (LinearCode.ofCheck H₂ : Set (n₂ → F2)))
    (hA : hammingNorm (fun p : n₁ × n₂ => A p.1 p.2) < d) :
    ∃ U : Matrix r₁ n₂ F2, H₁ᵀ * U = A := by
  classical
  have := Fintype.ofFinite r₂
  have hcol : ∀ j₂, ∃ u : r₁ → F2, u ᵥ* H₁ = A.col j₂ := by
    intro j₂
    rw [← LinearCode.mem_ofGenerator, ← LinearCode.dual_ofCheck, LinearCode.mem_dual]
    intro x hx
    have hker : x ᵥ* A ∈ LinearCode.ofCheck H₂ := by
      rw [LinearCode.mem_ofCheck, ← vecMul_transpose, vecMul_vecMul, hAB, ← vecMul_vecMul,
        vecMul_transpose, LinearCode.mem_ofCheck.1 hx, zero_vecMul]
    have hlt : hammingNorm (x ᵥ* A) < d := by
      refine lt_of_le_of_lt (le_trans (hammingNorm_le_card_of_forall_notMem
        (S := {p : n₁ × n₂ | A p.1 p.2 ≠ 0}.toFinset.image Prod.snd) fun j hj => ?_)
        Finset.card_image_le) (by simpa [hammingNorm] using hA)
      refine Finset.sum_eq_zero fun i _ => ?_
      have h0 : A i j = 0 := by
        by_contra hne
        exact hj (Finset.mem_image.2 ⟨(i, j), by simpa using hne, rfl⟩)
      exact mul_eq_zero_of_right _ h0
    by_contra hne
    exact absurd ((LinearCode.natCast_le_minDist_iff _).1 hd _ hker
      fun h => hne (congrFun h j₂)) (not_le.2 hlt)
  choose u hu using hcol
  refine ⟨Matrix.of fun i₁ j₂ => u j₂ i₁, ?_⟩
  ext j₁ j₂
  simpa [Matrix.mul_apply, Matrix.vecMul, dotProduct, mul_comm] using congrFun (hu j₂) j₁

/-- **Tillich–Zémor `X`-distance lower bound:** `min (d(ker H₂), d(ker H₁ᵀ)) ≤ xDistance`. -/
theorem CSSCode.min_minDist_le_xDistance_hgp {r₁ n₁ r₂ n₂ : Type*}
    [Fintype r₁] [Fintype n₁] [Fintype r₂] [Fintype n₂]
    [DecidableEq r₁] [DecidableEq n₁] [DecidableEq r₂] [DecidableEq n₂]
    (H₁ : Matrix r₁ n₁ F2) (H₂ : Matrix r₂ n₂ F2) :
    min (ClassicalCode.minDist (LinearCode.ofCheck H₂ : Set (n₂ → F2)))
      (ClassicalCode.minDist (LinearCode.ofCheck H₁ᵀ : Set (r₁ → F2))) ≤
      (CSSCode.hgp H₁ H₂).xDistance := by
  refine ENat.forall_natCast_le_iff_le.1 fun d hd => ?_
  obtain ⟨hd₂, hd₁t⟩ := le_min_iff.1 hd
  rw [CSSCode.le_xDistance_iff, CSSCode.hgp, CSSCode.xDistGE_ofCheck_iff]
  intro v hv hw
  set A : Matrix n₁ n₂ F2 := Matrix.of fun j₁ j₂ => v (Sum.inl (j₁, j₂))
  set B : Matrix r₁ r₂ F2 := Matrix.of fun i₁ i₂ => v (Sum.inr (i₁, i₂))
  have hAB : A * H₂ᵀ = H₁ᵀ * B := (hgpHZ_mulVec_eq_zero_iff H₁ H₂ v).1 hv
  have hv' : v = Sum.elim (fun p : n₁ × n₂ => A p.1 p.2) (fun p : r₁ × r₂ => B p.1 p.2) := by
    funext q; cases q <;> rfl
  rw [hv', hammingNorm_sum_elim] at hw
  obtain ⟨U, hU⟩ := exists_transpose_mul_eq hAB hd₂ (by omega)
  -- the same statement for the transposed matrices
  obtain ⟨V, hV⟩ := exists_transpose_mul_eq (H₁ := H₂ᵀ) (H₂ := H₁ᵀ) (A := Bᵀ) (B := Aᵀ)
    (by simpa only [transpose_mul, transpose_transpose] using (congrArg transpose hAB).symm) hd₁t
    (lt_of_eq_of_lt (hammingNorm_comp_equiv (Equiv.prodComm r₂ r₁) fun p => B p.1 p.2)
      (lt_of_le_of_lt (Nat.le_add_left _ _) hw))
  have hV' : Vᵀ * H₂ᵀ = B := by
    simpa only [transpose_mul, transpose_transpose] using congrArg transpose hV
  obtain ⟨W, hW₁, hW₂⟩ := exists_mul_eq_and_mul_eq U Vᵀ (by rw [hU, hV', hAB])
  rw [LinearCode.mem_ofGenerator]
  exact ⟨fun q : r₁ × n₂ => W q.1 q.2,
    (vecMul_hgpHX_eq_iff H₁ H₂ W v).2 ⟨hW₁.trans hU, hW₂.trans hV'⟩⟩

/-- **Tillich–Zémor `Z`-distance lower bound:** `min (d(ker H₁), d(ker H₂ᵀ)) ≤ zDistance`. -/
theorem CSSCode.min_minDist_le_zDistance_hgp {r₁ n₁ r₂ n₂ : Type*}
    [Fintype r₁] [Fintype n₁] [Fintype r₂] [Fintype n₂]
    [DecidableEq r₁] [DecidableEq n₁] [DecidableEq r₂] [DecidableEq n₂]
    (H₁ : Matrix r₁ n₁ F2) (H₂ : Matrix r₂ n₂ F2) :
    min (ClassicalCode.minDist (LinearCode.ofCheck H₁ : Set (n₁ → F2)))
      (ClassicalCode.minDist (LinearCode.ofCheck H₂ᵀ : Set (r₂ → F2))) ≤
      (CSSCode.hgp H₁ H₂).zDistance := by
  rw [CSSCode.zDistance_hgp_eq_xDistance_swap]
  exact CSSCode.min_minDist_le_xDistance_hgp H₂ H₁

/-- **Tillich–Zémor distance lower bound (Theorem 15):** the stabilizer distance of
`CSSCode.hgp H₁ H₂` is at least the minimum of the four classical distances of `ker H₁`, `ker H₂`,
`ker H₁ᵀ`, and `ker H₂ᵀ`. -/
theorem CSSCode.min_minDist_le_distance_hgp {r₁ n₁ r₂ n₂ : Type*}
    [Fintype r₁] [Fintype n₁] [Fintype r₂] [Fintype n₂]
    [DecidableEq r₁] [DecidableEq n₁] [DecidableEq r₂] [DecidableEq n₂]
    (H₁ : Matrix r₁ n₁ F2) (H₂ : Matrix r₂ n₂ F2) :
    min (min (ClassicalCode.minDist (LinearCode.ofCheck H₁ : Set (n₁ → F2)))
          (ClassicalCode.minDist (LinearCode.ofCheck H₂ : Set (n₂ → F2))))
      (min (ClassicalCode.minDist (LinearCode.ofCheck H₁ᵀ : Set (r₁ → F2)))
        (ClassicalCode.minDist (LinearCode.ofCheck H₂ᵀ : Set (r₂ → F2)))) ≤
      (CSSCode.hgp H₁ H₂).toStabCode.distance := by
  rw [CSSCode.distance_toStabCode, le_min_iff]
  refine ⟨?_, ?_⟩
  · exact (le_min (le_trans (min_le_left _ _) (min_le_right _ _))
      (le_trans (min_le_right _ _) (min_le_left _ _))).trans
      (CSSCode.min_minDist_le_xDistance_hgp H₁ H₂)
  · exact (le_min (le_trans (min_le_left _ _) (min_le_left _ _))
      (le_trans (min_le_right _ _) (min_le_right _ _))).trans
      (CSSCode.min_minDist_le_zDistance_hgp H₁ H₂)

private theorem exists_single_notMem_ofGenerator {m n : Type*} [Fintype n]
    [DecidableEq n] {H : Matrix m n F2} (hH : LinearCode.ofCheck H ≠ ⊥) :
    ∃ j : n, Pi.single j (1 : F2) ∉ LinearCode.ofGenerator H := by
  by_contra hall
  push Not at hall
  have htop : LinearCode.ofGenerator H = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : x = ∑ j : n, x j • Pi.single j (1 : F2) := by
      funext j'
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hx]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hall j)
  apply hH
  rw [← LinearCode.dual_ofGenerator, htop]
  ext x
  simp only [LinearCode.mem_dual, Submodule.mem_top, forall_true_left, Submodule.mem_bot]
  exact ⟨fun hx => dotProduct_eq_zero_iff.1 fun w => (dotProduct_comm x w).trans (hx w),
    fun hx y => by rw [hx, dotProduct_zero]⟩

/-- Upper bound on the `X`-distance of `CSSCode.hgp H₁ H₂`: whenever `ker H₁ ≠ ⊥`,
`xDistance ≤ minDist (ker H₂)`. -/
theorem CSSCode.xDistance_hgp_le_right {r₁ n₁ r₂ n₂ : Type*}
    [Fintype r₁] [Fintype n₁] [Fintype r₂] [Fintype n₂]
    [DecidableEq r₁] [DecidableEq n₁] [DecidableEq r₂] [DecidableEq n₂]
    (H₁ : Matrix r₁ n₁ F2) (H₂ : Matrix r₂ n₂ F2) (h₁ : LinearCode.ofCheck H₁ ≠ ⊥) :
    (CSSCode.hgp H₁ H₂).xDistance ≤
      ClassicalCode.minDist (LinearCode.ofCheck H₂ : Set (n₂ → F2)) := by
  by_cases h₂ : LinearCode.ofCheck H₂ = ⊥
  · rw [h₂, LinearCode.minDist_bot]; exact le_top
  obtain ⟨c₂, hc₂, hc₂0, hdist⟩ := LinearCode.exists_hammingNorm_eq_minDist _ h₂
  obtain ⟨j₁, hj₁⟩ := exists_single_notMem_ofGenerator h₁
  let v : (n₁ × n₂) ⊕ (r₁ × r₂) → F2 :=
    Sum.elim (fun p : n₁ × n₂ => if j₁ = p.1 then c₂ p.2 else 0) (0 : r₁ × r₂ → F2)
  have hv_ker : v ∈ (CSSCode.hgp H₁ H₂).C_Z.dual := by
    rw [CSSCode.hgp, CSSCode.ofCheck_C_Z, LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck,
      hgpHZ_mulVec_eq_zero_iff]
    ext j₁' i₂
    simp only [v, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Sum.elim_inl,
      Sum.elim_inr, Pi.zero_apply, mul_zero, Finset.sum_const_zero]
    by_cases h : j₁ = j₁'
    · subst h
      have hc := congrFun (LinearCode.mem_ofCheck.1 hc₂) i₂
      simpa [Matrix.mulVec, dotProduct, mul_comm] using hc
    · simp [h]
  have hv_not : v ∉ (CSSCode.hgp H₁ H₂).C_X := by
    rw [CSSCode.hgp, CSSCode.ofCheck_C_X, LinearCode.mem_ofGenerator]
    rintro ⟨u, hu⟩
    let W : Matrix r₁ n₂ F2 := Matrix.of fun i₁ j₂ => u (i₁, j₂)
    have hHW := ((vecMul_hgpHX_eq_iff H₁ H₂ W v).1 hu).1
    obtain ⟨j₂, hj₂⟩ := Function.ne_iff.1 hc₂0
    have hc₂1 : c₂ j₂ = 1 := F2.eq_one_of_ne_zero hj₂
    apply hj₁
    rw [LinearCode.mem_ofGenerator]
    refine ⟨W.col j₂, ?_⟩
    funext j₁'
    have h := congrFun (congrFun hHW j₁') j₂
    simp only [v, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Sum.elim_inl,
      hc₂1] at h
    have hvec : (W.col j₂ ᵥ* H₁) j₁' = ∑ i₁, H₁ i₁ j₁' * W i₁ j₂ := by
      simp [Matrix.vecMul, dotProduct, Matrix.col, mul_comm]
    rw [hvec, h]
    by_cases heq : j₁' = j₁
    · subst heq; simp
    · simp [heq, Ne.symm heq]
  have hv_wt : hammingNorm v = hammingNorm c₂ := by
    simp only [v, hammingNorm_sum_elim, hammingNorm_prod_ite_left, hammingNorm_zero, add_zero]
  rw [hdist, ← hv_wt]
  exact iInf_le (fun x : {x // x ∈ (CSSCode.hgp H₁ H₂).C_Z.dual ∧ x ∉ (CSSCode.hgp H₁ H₂).C_X} =>
    (hammingNorm x.val : ℕ∞)) ⟨v, hv_ker, hv_not⟩

/-- Upper bound on the `X`-distance of `CSSCode.hgp H₁ H₂`: whenever `ker H₂ᵀ ≠ ⊥`,
`xDistance ≤ minDist (ker H₁ᵀ)`. -/
theorem CSSCode.xDistance_hgp_le_leftTranspose {r₁ n₁ r₂ n₂ : Type*}
    [Fintype r₁] [Fintype n₁] [Fintype r₂] [Fintype n₂]
    [DecidableEq r₁] [DecidableEq n₁] [DecidableEq r₂] [DecidableEq n₂]
    (H₁ : Matrix r₁ n₁ F2) (H₂ : Matrix r₂ n₂ F2) (h₂t : LinearCode.ofCheck H₂ᵀ ≠ ⊥) :
    (CSSCode.hgp H₁ H₂).xDistance ≤
      ClassicalCode.minDist (LinearCode.ofCheck H₁ᵀ : Set (r₁ → F2)) := by
  by_cases h₁t : LinearCode.ofCheck H₁ᵀ = ⊥
  · rw [h₁t, LinearCode.minDist_bot]; exact le_top
  obtain ⟨c₁, hc₁, hc₁0, hdist⟩ := LinearCode.exists_hammingNorm_eq_minDist _ h₁t
  obtain ⟨i₂, hi₂⟩ := exists_single_notMem_ofGenerator h₂t
  let v : (n₁ × n₂) ⊕ (r₁ × r₂) → F2 :=
    Sum.elim (0 : n₁ × n₂ → F2) (fun p : r₁ × r₂ => if i₂ = p.2 then c₁ p.1 else 0)
  have hv_ker : v ∈ (CSSCode.hgp H₁ H₂).C_Z.dual := by
    rw [CSSCode.hgp, CSSCode.ofCheck_C_Z, LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck,
      hgpHZ_mulVec_eq_zero_iff]
    ext j₁ i₂'
    simp only [v, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Sum.elim_inl,
      Sum.elim_inr, Pi.zero_apply, zero_mul, Finset.sum_const_zero]
    by_cases h : i₂ = i₂'
    · subst h
      have hc := congrFun (LinearCode.mem_ofCheck.1 hc₁) j₁
      simpa [Matrix.mulVec, dotProduct] using hc.symm
    · simp [h]
  have hv_not : v ∉ (CSSCode.hgp H₁ H₂).C_X := by
    rw [CSSCode.hgp, CSSCode.ofCheck_C_X, LinearCode.mem_ofGenerator]
    rintro ⟨u, hu⟩
    let W : Matrix r₁ n₂ F2 := Matrix.of fun i₁ j₂ => u (i₁, j₂)
    have hWH := ((vecMul_hgpHX_eq_iff H₁ H₂ W v).1 hu).2
    obtain ⟨i₁, hi₁⟩ := Function.ne_iff.1 hc₁0
    have hc₁1 : c₁ i₁ = 1 := F2.eq_one_of_ne_zero hi₁
    apply hi₂
    rw [LinearCode.mem_ofGenerator]
    refine ⟨W.row i₁, ?_⟩
    funext i₂'
    have h := congrFun (congrFun hWH i₁) i₂'
    simp only [v, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Sum.elim_inr,
      hc₁1] at h
    have hvec : (W.row i₁ ᵥ* H₂ᵀ) i₂' = ∑ j₂, W i₁ j₂ * H₂ i₂' j₂ := by
      simp [Matrix.vecMul, dotProduct, Matrix.row]
    rw [hvec, h]
    by_cases heq : i₂' = i₂
    · subst heq; simp
    · simp [heq, Ne.symm heq]
  have hv_wt : hammingNorm v = hammingNorm c₁ := by
    simp only [v, hammingNorm_sum_elim, hammingNorm_prod_ite_right, hammingNorm_zero, zero_add]
  rw [hdist, ← hv_wt]
  exact iInf_le (fun x : {x // x ∈ (CSSCode.hgp H₁ H₂).C_Z.dual ∧ x ∉ (CSSCode.hgp H₁ H₂).C_X} =>
    (hammingNorm x.val : ℕ∞)) ⟨v, hv_ker, hv_not⟩

/-- Upper bound on the `Z`-distance of `CSSCode.hgp H₁ H₂`: whenever `ker H₂ ≠ ⊥`,
`zDistance ≤ minDist (ker H₁)`. -/
theorem CSSCode.zDistance_hgp_le_left {r₁ n₁ r₂ n₂ : Type*}
    [Fintype r₁] [Fintype n₁] [Fintype r₂] [Fintype n₂]
    [DecidableEq r₁] [DecidableEq n₁] [DecidableEq r₂] [DecidableEq n₂]
    (H₁ : Matrix r₁ n₁ F2) (H₂ : Matrix r₂ n₂ F2) (h₂ : LinearCode.ofCheck H₂ ≠ ⊥) :
    (CSSCode.hgp H₁ H₂).zDistance ≤
      ClassicalCode.minDist (LinearCode.ofCheck H₁ : Set (n₁ → F2)) := by
  rw [CSSCode.zDistance_hgp_eq_xDistance_swap]
  exact CSSCode.xDistance_hgp_le_right H₂ H₁ h₂

/-- Upper bound on the `Z`-distance of `CSSCode.hgp H₁ H₂`: whenever `ker H₁ᵀ ≠ ⊥`,
`zDistance ≤ minDist (ker H₂ᵀ)`. -/
theorem CSSCode.zDistance_hgp_le_rightTranspose {r₁ n₁ r₂ n₂ : Type*}
    [Fintype r₁] [Fintype n₁] [Fintype r₂] [Fintype n₂]
    [DecidableEq r₁] [DecidableEq n₁] [DecidableEq r₂] [DecidableEq n₂]
    (H₁ : Matrix r₁ n₁ F2) (H₂ : Matrix r₂ n₂ F2) (h₁t : LinearCode.ofCheck H₁ᵀ ≠ ⊥) :
    (CSSCode.hgp H₁ H₂).zDistance ≤
      ClassicalCode.minDist (LinearCode.ofCheck H₂ᵀ : Set (r₂ → F2)) := by
  rw [CSSCode.zDistance_hgp_eq_xDistance_swap]
  exact CSSCode.xDistance_hgp_le_leftTranspose H₂ H₁ h₁t

/-! ### Open repetition code and the unrotated surface code `[[(m + 1)^2 + m^2, 1, m + 1]]` -/

/-- The `m × (m + 1)` parity-check matrix of the `(m + 1)`-bit open-boundary repetition code:
row `i` checks the adjacent pair of bits `(i, i + 1)`. -/
def openRepCheck (m : ℕ) : Matrix (Fin m) (Fin (m + 1)) F2 :=
  Matrix.of fun i j => if j.val = i.val ∨ j.val = i.val + 1 then 1 else 0

theorem openRepCheck_mulVec_apply (m : ℕ) (x : Fin (m + 1) → F2) (i : Fin m) :
    (openRepCheck m *ᵥ x) i = x i.castSucc + x i.succ := by
  simp only [Matrix.mulVec, dotProduct, openRepCheck, Matrix.of_apply]
  have hne : i.castSucc ≠ i.succ := by
    intro h
    have := congrArg Fin.val h
    simp at this
  have hsupp : ∀ j : Fin (m + 1), j ∉ ({i.castSucc, i.succ} : Finset (Fin (m + 1))) →
      (if j.val = i.val ∨ j.val = i.val + 1 then (1 : F2) else 0) * x j = 0 := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    have h1 : j.val ≠ i.val := fun h => hj.1 (Fin.ext h)
    have h2 : j.val ≠ i.val + 1 := fun h => hj.2 (Fin.ext h)
    simp [h1, h2]
  rw [← Finset.sum_subset (Finset.subset_univ {i.castSucc, i.succ}) (fun j _ hj => hsupp j hj),
    Finset.sum_pair hne]
  simp

/-- The kernel of `openRepCheck m` is the 1-dimensional repetition code spanned by the all-ones
vector. -/
theorem ofCheck_openRepCheck_eq_span (m : ℕ) :
    LinearCode.ofCheck (openRepCheck m) =
      Submodule.span F2 {fun _ : Fin (m + 1) => (1 : F2)} := by
  ext x
  rw [LinearCode.mem_ofCheck, Submodule.mem_span_singleton]
  constructor
  · intro hx
    have hconst : ∀ k : ℕ, (hk : k < m + 1) → x ⟨k, hk⟩ = x 0 := by
      intro k
      induction k with
      | zero => intro _; rfl
      | succ k ih =>
        intro hk
        have hstep := congrFun hx ⟨k, by omega⟩
        rw [openRepCheck_mulVec_apply, Pi.zero_apply, CharTwo.add_eq_zero] at hstep
        exact hstep.symm.trans (ih (by omega))
    refine ⟨x 0, funext fun j => ?_⟩
    simpa [smul_eq_mul] using (hconst j.val j.isLt).symm
  · rintro ⟨a, rfl⟩
    funext i
    rw [openRepCheck_mulVec_apply, Pi.zero_apply]
    simp [F2.add_self]

/-- The open repetition code has dimension `1`. -/
theorem finrank_ofCheck_openRepCheck (m : ℕ) :
    Module.finrank F2 (LinearCode.ofCheck (openRepCheck m)) = 1 := by
  rw [ofCheck_openRepCheck_eq_span]
  have hne : (fun _ : Fin (m + 1) => (1 : F2)) ≠ 0 := fun h =>
    one_ne_zero (congrFun h 0)
  exact finrank_span_singleton hne

/-- The open repetition code has minimum distance `m + 1`. -/
theorem minDist_ofCheck_openRepCheck (m : ℕ) :
    ClassicalCode.minDist (LinearCode.ofCheck (openRepCheck m) : Set (Fin (m + 1) → F2)) =
      (m + 1 : ℕ) := by
  have h1mem : (fun _ : Fin (m + 1) => (1 : F2)) ∈ LinearCode.ofCheck (openRepCheck m) := by
    rw [ofCheck_openRepCheck_eq_span]
    exact Submodule.subset_span (Set.mem_singleton _)
  have h1ne : (fun _ : Fin (m + 1) => (1 : F2)) ≠ 0 := fun h =>
    one_ne_zero (congrFun h 0)
  have h1wt : hammingNorm (fun _ : Fin (m + 1) => (1 : F2)) = m + 1 := by
    simp [hammingNorm]
  refine le_antisymm ?_ ?_
  · exact (LinearCode.minDist_le_hammingNorm _ h1mem h1ne).trans (by rw [h1wt])
  · rw [LinearCode.natCast_le_minDist_iff]
    intro x hx hx0
    rw [ofCheck_openRepCheck_eq_span, Submodule.mem_span_singleton] at hx
    obtain ⟨a, rfl⟩ := hx
    have ha : a = 1 := F2.eq_one_of_ne_zero fun h0 => hx0 (by simp [h0])
    subst ha
    simpa using h1wt.ge

/-- The transpose of `openRepCheck m` has trivial kernel. -/
theorem ofCheck_openRepCheck_transpose_eq_bot (m : ℕ) :
    LinearCode.ofCheck (openRepCheck m)ᵀ = ⊥ := by
  ext y
  rw [LinearCode.mem_ofCheck, Submodule.mem_bot]
  constructor
  · intro hy
    have hzero : ∀ k : ℕ, (hk : k < m) → y ⟨k, hk⟩ = 0 := by
      intro k
      induction k with
      | zero =>
        intro h0
        have h := congrFun hy ⟨0, by omega⟩
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, openRepCheck,
          Matrix.of_apply, Pi.zero_apply] at h
        rw [Finset.sum_eq_single ⟨0, h0⟩] at h
        · simpa using h
        · intro i _ hi
          have hi0 : 0 ≠ i.val := fun hv => hi (Fin.ext hv.symm)
          simp [hi0]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      | succ k ih =>
        intro hk
        have h := congrFun hy ⟨k + 1, by omega⟩
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, openRepCheck,
          Matrix.of_apply, Pi.zero_apply] at h
        have hne : (⟨k, by omega⟩ : Fin m) ≠ ⟨k + 1, hk⟩ := by
          intro heq
          have := congrArg Fin.val heq
          simp at this
        have hsupp : ∀ i : Fin m, i ∉ ({⟨k, by omega⟩, ⟨k + 1, hk⟩} : Finset (Fin m)) →
            (if k + 1 = i.val ∨ k + 1 = i.val + 1 then (1 : F2) else 0) * y i = 0 := by
          intro i hi
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
          have h1 : k + 1 ≠ i.val := fun hv => hi.2 (Fin.ext hv.symm)
          have h2 : k ≠ i.val := fun hv => hi.1 (Fin.ext hv.symm)
          simp [h1, h2]
        rw [← Finset.sum_subset (Finset.subset_univ {⟨k, by omega⟩, ⟨k + 1, hk⟩})
          (fun i _ hi => hsupp i hi), Finset.sum_pair hne] at h
        have hk0 := ih (by omega)
        simpa [hk0] using h
    funext i
    exact hzero i.val i.isLt
  · rintro rfl
    exact Matrix.mulVec_zero _

/-- The transposed open repetition check matrix has kernel dimension `0`. -/
theorem finrank_ofCheck_openRepCheck_transpose (m : ℕ) :
    Module.finrank F2 (LinearCode.ofCheck (openRepCheck m)ᵀ) = 0 := by
  rw [ofCheck_openRepCheck_transpose_eq_bot, finrank_bot]

/-- Every row of `openRepCheck m` has Hamming weight at most `2` (in fact exactly `2`). -/
theorem rowWeightLe_openRepCheck (m : ℕ) : (openRepCheck m).RowWeightLe 2 := by
  intro i
  refine (hammingNorm_le_card_of_forall_notMem (S := {i.castSucc, i.succ}) fun j hj => ?_).trans
    Finset.card_le_two
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
  have h1 : j.val ≠ i.val := fun h => hj.1 (Fin.ext h)
  have h2 : j.val ≠ i.val + 1 := fun h => hj.2 (Fin.ext h)
  simp [Matrix.row, openRepCheck, h1, h2]

/-- Every column of `openRepCheck m` has Hamming weight at most `2`. -/
theorem colWeightLe_openRepCheck (m : ℕ) : (openRepCheck m).ColWeightLe 2 := by
  intro j
  let S₁ : Finset (Fin m) := if h : j.val < m then {⟨j.val, h⟩} else ∅
  let S₂ : Finset (Fin m) := if h : 0 < j.val then {⟨j.val - 1, by omega⟩} else ∅
  have hcard : (S₁ ∪ S₂).card ≤ 2 := by
    refine (Finset.card_union_le S₁ S₂).trans ?_
    have hc1 : S₁.card ≤ 1 := by dsimp [S₁]; split_ifs <;> simp
    have hc2 : S₂.card ≤ 1 := by dsimp [S₂]; split_ifs <;> simp
    omega
  refine (hammingNorm_le_card_of_forall_notMem (S := S₁ ∪ S₂) fun i hi => ?_).trans hcard
  simp only [Finset.mem_union, not_or] at hi
  have h1 : j.val ≠ i.val := by
    intro h
    apply hi.1
    dsimp [S₁]
    rw [dite_eq_left (h ▸ i.isLt)]
    simp [h]
  have h2 : j.val ≠ i.val + 1 := by
    intro h
    apply hi.2
    dsimp [S₂]
    rw [dite_eq_left (by omega)]
    simp [Fin.ext_iff]
    omega
  simp [Matrix.col, openRepCheck, h1, h2]

/-- The unrotated surface code of distance `L = m + 1`, constructed as the hypergraph product
`CSSCode.hgp (openRepCheck m) (openRepCheck m)` on `(m + 1)^2 + m^2` qubits. -/
def surfaceCode (m : ℕ) : CSSCode ((Fin (m + 1) × Fin (m + 1)) ⊕ (Fin m × Fin m)) :=
  CSSCode.hgp (openRepCheck m) (openRepCheck m)

/-- The unrotated surface code `surfaceCode m` has `(m + 1)^2 + m^2` physical qubits. -/
theorem card_qubits_surfaceCode (m : ℕ) :
    Fintype.card ((Fin (m + 1) × Fin (m + 1)) ⊕ (Fin m × Fin m)) = (m + 1) ^ 2 + m ^ 2 := by
  simp [sq]

/-- The unrotated surface code `surfaceCode m` encodes `1` logical qubit. -/
theorem numLogical_surfaceCode (m : ℕ) : (surfaceCode m).toStabCode.numLogical = 1 := by
  rw [surfaceCode, CSSCode.numLogical_hgp, finrank_ofCheck_openRepCheck,
    finrank_ofCheck_openRepCheck_transpose]

/-- Every `X`-check of the unrotated surface code has weight at most `4`. -/
theorem rowWeightLe_hgpHX_openRepCheck (m : ℕ) :
    (hgpHX (openRepCheck m) (openRepCheck m)).RowWeightLe 4 :=
  rowWeightLe_hgpHX (rowWeightLe_openRepCheck m) (colWeightLe_openRepCheck m)

/-- Every qubit participates in at most `2` `X`-checks of the unrotated surface code. -/
theorem colWeightLe_hgpHX_openRepCheck (m : ℕ) :
    (hgpHX (openRepCheck m) (openRepCheck m)).ColWeightLe 2 :=
  colWeightLe_hgpHX (colWeightLe_openRepCheck m) (rowWeightLe_openRepCheck m)

/-- Every `Z`-check of the unrotated surface code has weight at most `4`. -/
theorem rowWeightLe_hgpHZ_openRepCheck (m : ℕ) :
    (hgpHZ (openRepCheck m) (openRepCheck m)).RowWeightLe 4 :=
  rowWeightLe_hgpHZ (colWeightLe_openRepCheck m) (rowWeightLe_openRepCheck m)

/-- Every qubit participates in at most `2` `Z`-checks of the unrotated surface code. -/
theorem colWeightLe_hgpHZ_openRepCheck (m : ℕ) :
    (hgpHZ (openRepCheck m) (openRepCheck m)).ColWeightLe 2 :=
  colWeightLe_hgpHZ (rowWeightLe_openRepCheck m) (colWeightLe_openRepCheck m)

/-- The `X`-distance of the unrotated surface code `surfaceCode m` is `m + 1`. -/
theorem xDistance_surfaceCode (m : ℕ) : (surfaceCode m).xDistance = (m + 1 : ℕ) := by
  refine le_antisymm ?_ ?_
  · have hne : LinearCode.ofCheck (openRepCheck m) ≠ ⊥ := by
      intro h
      have hf := finrank_ofCheck_openRepCheck m
      rw [h, finrank_bot] at hf
      omega
    exact (CSSCode.xDistance_hgp_le_right _ _ hne).trans (minDist_ofCheck_openRepCheck m).le
  · have hlb := CSSCode.min_minDist_le_xDistance_hgp (openRepCheck m) (openRepCheck m)
    rw [minDist_ofCheck_openRepCheck, ofCheck_openRepCheck_transpose_eq_bot,
      LinearCode.minDist_bot, min_top_right] at hlb
    exact hlb

/-- The `Z`-distance of the unrotated surface code `surfaceCode m` is `m + 1`. -/
theorem zDistance_surfaceCode (m : ℕ) : (surfaceCode m).zDistance = (m + 1 : ℕ) := by
  rw [surfaceCode, CSSCode.zDistance_hgp_eq_xDistance_swap]
  exact xDistance_surfaceCode m

/-- The unrotated surface code `surfaceCode m` has exact stabilizer distance `m + 1`. -/
theorem distance_surfaceCode (m : ℕ) : (surfaceCode m).toStabCode.distance = (m + 1 : ℕ) := by
  rw [CSSCode.distance_toStabCode, xDistance_surfaceCode, zDistance_surfaceCode, min_self]

/-! ### Cyclic repetition code and the toric code `[[2 L^2, 2, L]]` -/

private def cycNext (L : ℕ) (hL : 2 ≤ L) (i : Fin L) : Fin L :=
  ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩

private def cycPrev (L : ℕ) (hL : 2 ≤ L) (i : Fin L) : Fin L :=
  ⟨(i.val + (L - 1)) % L, Nat.mod_lt _ (by omega)⟩

private theorem cycNext_ne_self (L : ℕ) (hL : 2 ≤ L) (i : Fin L) : cycNext L hL i ≠ i := by
  intro h
  have hv := congrArg Fin.val h
  dsimp [cycNext] at hv
  by_cases hi : i.val + 1 < L
  · rw [Nat.mod_eq_of_lt hi] at hv; omega
  · have hi' : i.val + 1 = L := by omega
    rw [hi', Nat.mod_self] at hv; omega

private theorem cycPrev_cycNext (L : ℕ) (hL : 2 ≤ L) (i : Fin L) :
    cycPrev L hL (cycNext L hL i) = i := by
  apply Fin.ext
  dsimp [cycPrev, cycNext]
  rw [Nat.mod_add_mod, show i.val + 1 + (L - 1) = i.val + L by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt i.isLt]

private theorem cycNext_cycPrev (L : ℕ) (hL : 2 ≤ L) (i : Fin L) :
    cycNext L hL (cycPrev L hL i) = i := by
  apply Fin.ext
  dsimp [cycPrev, cycNext]
  rw [Nat.mod_add_mod, show i.val + (L - 1) + 1 = i.val + L by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt i.isLt]

private theorem cycPrev_ne_self (L : ℕ) (hL : 2 ≤ L) (i : Fin L) : cycPrev L hL i ≠ i := by
  intro h
  have h' := congrArg (cycNext L hL) h
  rw [cycNext_cycPrev] at h'
  exact cycNext_ne_self L hL i h'.symm

private theorem cycNext_eq_iff (L : ℕ) (hL : 2 ≤ L) (i j : Fin L) :
    cycNext L hL i = j ↔ i = cycPrev L hL j := by
  constructor
  · rintro rfl; exact (cycPrev_cycNext L hL i).symm
  · rintro rfl; exact cycNext_cycPrev L hL j

/-- The `L × L` cyclic parity-check matrix of the `L`-bit repetition code (`L ≥ 2`):
row `i` checks the adjacent pair `(i, (i + 1) mod L)`. -/
def ringRepCheck (L : ℕ) (hL : 2 ≤ L) : Matrix (Fin L) (Fin L) F2 :=
  Matrix.of fun i j => if j = i ∨ j = cycNext L hL i then 1 else 0

private theorem ringRepCheck_mulVec_apply (L : ℕ) (hL : 2 ≤ L) (x : Fin L → F2) (i : Fin L) :
    (ringRepCheck L hL *ᵥ x) i = x i + x (cycNext L hL i) := by
  simp only [Matrix.mulVec, dotProduct, ringRepCheck, Matrix.of_apply]
  have hne : i ≠ cycNext L hL i := (cycNext_ne_self L hL i).symm
  have hsupp : ∀ j : Fin L, j ∉ ({i, cycNext L hL i} : Finset (Fin L)) →
      (if j = i ∨ j = cycNext L hL i then (1 : F2) else 0) * x j = 0 := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    simp [hj.1, hj.2]
  rw [← Finset.sum_subset (Finset.subset_univ {i, cycNext L hL i}) (fun j _ hj => hsupp j hj),
    Finset.sum_pair hne]
  simp

private theorem ringRepCheck_transpose_mulVec_apply (L : ℕ) (hL : 2 ≤ L) (y : Fin L → F2)
    (j : Fin L) :
    ((ringRepCheck L hL)ᵀ *ᵥ y) j = y j + y (cycPrev L hL j) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, ringRepCheck, Matrix.of_apply]
  have hne : j ≠ cycPrev L hL j := (cycPrev_ne_self L hL j).symm
  have hsupp : ∀ i : Fin L, i ∉ ({j, cycPrev L hL j} : Finset (Fin L)) →
      (if j = i ∨ j = cycNext L hL i then (1 : F2) else 0) * y i = 0 := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    have h1 : j ≠ i := Ne.symm hi.1
    have h2 : j ≠ cycNext L hL i := fun h => hi.2 ((cycNext_eq_iff L hL i j).1 h.symm)
    simp [h1, h2]
  rw [← Finset.sum_subset (Finset.subset_univ {j, cycPrev L hL j}) (fun i _ hi => hsupp i hi),
    Finset.sum_pair hne]
  simp [cycNext_cycPrev]

/-- The kernel of `ringRepCheck L hL` is the 1-dimensional repetition code spanned by the
all-ones vector. -/
theorem ofCheck_ringRepCheck_eq_span (L : ℕ) (hL : 2 ≤ L) :
    LinearCode.ofCheck (ringRepCheck L hL) = Submodule.span F2 {fun _ : Fin L => (1 : F2)} := by
  ext x
  rw [LinearCode.mem_ofCheck, Submodule.mem_span_singleton]
  have h0 : 0 < L := by omega
  constructor
  · intro hx
    have hconst : ∀ k : ℕ, (hk : k < L) → x ⟨k, hk⟩ = x ⟨0, h0⟩ := by
      intro k
      induction k with
      | zero => intro _; rfl
      | succ k ih =>
        intro hk
        have hstep := congrFun hx ⟨k, by omega⟩
        rw [ringRepCheck_mulVec_apply, Pi.zero_apply, CharTwo.add_eq_zero] at hstep
        have hnext : cycNext L hL ⟨k, by omega⟩ = ⟨k + 1, hk⟩ := by
          apply Fin.ext
          dsimp [cycNext]
          exact Nat.mod_eq_of_lt hk
        rw [hnext] at hstep
        exact hstep.symm.trans (ih (by omega))
    refine ⟨x ⟨0, h0⟩, funext fun j => ?_⟩
    simpa [smul_eq_mul] using (hconst j.val j.isLt).symm
  · rintro ⟨a, rfl⟩
    funext i
    rw [ringRepCheck_mulVec_apply, Pi.zero_apply]
    simp [F2.add_self]

/-- The transpose of `ringRepCheck L hL` has the exact same kernel as `ringRepCheck L hL`. -/
theorem ofCheck_ringRepCheck_transpose_eq (L : ℕ) (hL : 2 ≤ L) :
    LinearCode.ofCheck (ringRepCheck L hL)ᵀ = LinearCode.ofCheck (ringRepCheck L hL) := by
  ext x
  simp only [LinearCode.mem_ofCheck, funext_iff, Pi.zero_apply, ringRepCheck_mulVec_apply,
    ringRepCheck_transpose_mulVec_apply, CharTwo.add_eq_zero]
  constructor
  · intro h i
    have h1 := h (cycNext L hL i)
    rw [cycPrev_cycNext] at h1
    exact h1.symm
  · intro h j
    have h1 := h (cycPrev L hL j)
    rw [cycNext_cycPrev] at h1
    exact h1.symm

/-- The cyclic repetition code has dimension `1`. -/
theorem finrank_ofCheck_ringRepCheck (L : ℕ) (hL : 2 ≤ L) :
    Module.finrank F2 (LinearCode.ofCheck (ringRepCheck L hL)) = 1 := by
  rw [ofCheck_ringRepCheck_eq_span]
  have hne : (fun _ : Fin L => (1 : F2)) ≠ 0 := fun h =>
    one_ne_zero (congrFun h ⟨0, by omega⟩)
  exact finrank_span_singleton hne

/-- The transposed cyclic repetition code has dimension `1`. -/
theorem finrank_ofCheck_ringRepCheck_transpose (L : ℕ) (hL : 2 ≤ L) :
    Module.finrank F2 (LinearCode.ofCheck (ringRepCheck L hL)ᵀ) = 1 := by
  rw [ofCheck_ringRepCheck_transpose_eq]
  exact finrank_ofCheck_ringRepCheck L hL

/-- The cyclic repetition code has minimum distance `L`. -/
theorem minDist_ofCheck_ringRepCheck (L : ℕ) (hL : 2 ≤ L) :
    ClassicalCode.minDist (LinearCode.ofCheck (ringRepCheck L hL) : Set (Fin L → F2)) = L := by
  have h1mem : (fun _ : Fin L => (1 : F2)) ∈ LinearCode.ofCheck (ringRepCheck L hL) := by
    rw [ofCheck_ringRepCheck_eq_span]
    exact Submodule.subset_span (Set.mem_singleton _)
  have h1ne : (fun _ : Fin L => (1 : F2)) ≠ 0 := fun h =>
    one_ne_zero (congrFun h ⟨0, by omega⟩)
  have h1wt : hammingNorm (fun _ : Fin L => (1 : F2)) = L := by
    simp [hammingNorm]
  refine le_antisymm ?_ ?_
  · exact (LinearCode.minDist_le_hammingNorm _ h1mem h1ne).trans (by rw [h1wt])
  · rw [LinearCode.natCast_le_minDist_iff]
    intro x hx hx0
    rw [ofCheck_ringRepCheck_eq_span, Submodule.mem_span_singleton] at hx
    obtain ⟨a, rfl⟩ := hx
    have ha : a = 1 := F2.eq_one_of_ne_zero fun h0 => hx0 (by simp [h0])
    subst ha
    simpa using h1wt.ge

/-- Every row of `ringRepCheck L hL` has Hamming weight at most `2` (in fact exactly `2`). -/
theorem rowWeightLe_ringRepCheck (L : ℕ) (hL : 2 ≤ L) : (ringRepCheck L hL).RowWeightLe 2 := by
  intro i
  refine (hammingNorm_le_card_of_forall_notMem (S := {i, cycNext L hL i}) fun j hj => ?_).trans
    Finset.card_le_two
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
  simp [Matrix.row, ringRepCheck, hj.1, hj.2]

/-- Every column of `ringRepCheck L hL` has Hamming weight at most `2` (in fact exactly `2`). -/
theorem colWeightLe_ringRepCheck (L : ℕ) (hL : 2 ≤ L) : (ringRepCheck L hL).ColWeightLe 2 := by
  intro j
  refine (hammingNorm_le_card_of_forall_notMem (S := {j, cycPrev L hL j}) fun i hi => ?_).trans
    Finset.card_le_two
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
  have h1 : j ≠ i := Ne.symm hi.1
  have h2 : j ≠ cycNext L hL i := fun h => hi.2 ((cycNext_eq_iff L hL i j).1 h.symm)
  simp [Matrix.col, ringRepCheck, h1, h2]

/-- The Kitaev toric code of linear size `L ≥ 2`, constructed as the hypergraph product
`CSSCode.hgp (ringRepCheck L hL) (ringRepCheck L hL)` on `2 * L^2` qubits. -/
def toricCode (L : ℕ) (hL : 2 ≤ L) : CSSCode ((Fin L × Fin L) ⊕ (Fin L × Fin L)) :=
  CSSCode.hgp (ringRepCheck L hL) (ringRepCheck L hL)

/-- The toric code `toricCode L hL` has `2 * L^2` physical qubits. -/
theorem card_qubits_toricCode (L : ℕ) :
    Fintype.card ((Fin L × Fin L) ⊕ (Fin L × Fin L)) = 2 * L ^ 2 := by
  simp [sq, two_mul]

/-- The toric code `toricCode L hL` encodes `2` logical qubits. -/
theorem numLogical_toricCode (L : ℕ) (hL : 2 ≤ L) :
    (toricCode L hL).toStabCode.numLogical = 2 := by
  rw [toricCode, CSSCode.numLogical_hgp, finrank_ofCheck_ringRepCheck,
    finrank_ofCheck_ringRepCheck_transpose]

/-- Every `X`-check of the toric code has weight at most `4`. -/
theorem rowWeightLe_hgpHX_ringRepCheck (L : ℕ) (hL : 2 ≤ L) :
    (hgpHX (ringRepCheck L hL) (ringRepCheck L hL)).RowWeightLe 4 :=
  rowWeightLe_hgpHX (rowWeightLe_ringRepCheck L hL) (colWeightLe_ringRepCheck L hL)

/-- Every qubit participates in at most `2` `X`-checks of the toric code. -/
theorem colWeightLe_hgpHX_ringRepCheck (L : ℕ) (hL : 2 ≤ L) :
    (hgpHX (ringRepCheck L hL) (ringRepCheck L hL)).ColWeightLe 2 :=
  colWeightLe_hgpHX (colWeightLe_ringRepCheck L hL) (rowWeightLe_ringRepCheck L hL)

/-- Every `Z`-check of the toric code has weight at most `4`. -/
theorem rowWeightLe_hgpHZ_ringRepCheck (L : ℕ) (hL : 2 ≤ L) :
    (hgpHZ (ringRepCheck L hL) (ringRepCheck L hL)).RowWeightLe 4 :=
  rowWeightLe_hgpHZ (colWeightLe_ringRepCheck L hL) (rowWeightLe_ringRepCheck L hL)

/-- Every qubit participates in at most `2` `Z`-checks of the toric code. -/
theorem colWeightLe_hgpHZ_ringRepCheck (L : ℕ) (hL : 2 ≤ L) :
    (hgpHZ (ringRepCheck L hL) (ringRepCheck L hL)).ColWeightLe 2 :=
  colWeightLe_hgpHZ (rowWeightLe_ringRepCheck L hL) (colWeightLe_ringRepCheck L hL)

/-- The `X`-distance of the toric code `toricCode L hL` is `L`. -/
theorem xDistance_toricCode (L : ℕ) (hL : 2 ≤ L) : (toricCode L hL).xDistance = L := by
  refine le_antisymm ?_ ?_
  · have hne : LinearCode.ofCheck (ringRepCheck L hL) ≠ ⊥ := by
      intro h
      have hf := finrank_ofCheck_ringRepCheck L hL
      rw [h, finrank_bot] at hf
      omega
    exact (CSSCode.xDistance_hgp_le_right _ _ hne).trans (minDist_ofCheck_ringRepCheck L hL).le
  · have hlb := CSSCode.min_minDist_le_xDistance_hgp (ringRepCheck L hL) (ringRepCheck L hL)
    rw [ofCheck_ringRepCheck_transpose_eq, minDist_ofCheck_ringRepCheck, min_self] at hlb
    exact hlb

/-- The `Z`-distance of the toric code `toricCode L hL` is `L`. -/
theorem zDistance_toricCode (L : ℕ) (hL : 2 ≤ L) : (toricCode L hL).zDistance = L := by
  rw [toricCode, CSSCode.zDistance_hgp_eq_xDistance_swap]
  exact xDistance_toricCode L hL

/-- The toric code `toricCode L hL` has exact stabilizer distance `L`. -/
theorem distance_toricCode (L : ℕ) (hL : 2 ≤ L) :
    (toricCode L hL).toStabCode.distance = L := by
  rw [CSSCode.distance_toStabCode, xDistance_toricCode, zDistance_toricCode, min_self]
