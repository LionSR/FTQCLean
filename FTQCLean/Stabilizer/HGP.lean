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
Propositions 4 and 14, Theorem 15); for the toric and surface codes, D. Gottesman, *Surviving as
a Quantum Computer in a Classical World* (draft of 31 March 2026), Section 17.1 (the draft does
not treat hypergraph product codes).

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

private theorem f2_add_eq_zero_iff (a b : F2) : a + b = 0 ↔ a = b := by
  revert a b; decide

private theorem hammingNorm_sum_elim {α β γ : Type*} [Fintype α] [Fintype β]
    [Zero γ] [DecidableEq γ] (f : α → γ) (g : β → γ) :
    hammingNorm (Sum.elim f g) = hammingNorm f + hammingNorm g := by
  simp only [hammingNorm, Finset.card_filter, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  rfl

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

private theorem enat_le_of_forall_natCast_le {a b : ℕ∞}
    (h : ∀ d : ℕ, (d : ℕ∞) ≤ a → (d : ℕ∞) ≤ b) : a ≤ b := by
  cases b with
  | top => exact le_top
  | coe n =>
    cases a with
    | top =>
      have h1 : ((n + 1 : ℕ) : ℕ∞) ≤ (n : ℕ∞) := h (n + 1) le_top
      exact absurd (Nat.cast_le.1 h1) (by omega)
    | coe m => exact h m le_rfl

private theorem enat_eq_of_forall_natCast_le_iff {a b : ℕ∞}
    (h : ∀ d : ℕ, (d : ℕ∞) ≤ a ↔ (d : ℕ∞) ≤ b) : a = b :=
  le_antisymm (enat_le_of_forall_natCast_le fun d hd => (h d).1 hd)
    (enat_le_of_forall_natCast_le fun d hd => (h d).2 hd)

private theorem rank_submatrix_equiv {K m n m' n' : Type*} [Field K] [Finite n] [Finite n']
    (H : Matrix m n K) (e₁ : m' ≃ m) (e₂ : n' ≃ n) :
    (H.submatrix e₁ e₂).rank = H.rank := by
  refine le_antisymm (Matrix.rank_submatrix_le H e₁ e₂) ?_
  have h := Matrix.rank_submatrix_le (H.submatrix e₁ e₂) e₁.symm e₂.symm
  simp only [Matrix.submatrix_submatrix, Equiv.self_comp_symm, Matrix.submatrix_id_id] at h
  exact h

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
`H₁` and `H₂` (Tillich–Zémor, Definition 3).

Error Correction Zoo: <https://errorcorrectionzoo.org/c/hypergraph_product> -/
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
  set V₁ := LinearCode.ofCheck H₁ᵀ
  set V₂ := LinearCode.ofCheck H₂
  set W := LinearCode.ofCheck (hgpHX H₁ H₂)ᵀ
  let b₁ := Module.finBasis F2 V₁
  let b₂ := Module.finBasis F2 V₂
  have htoMem : ∀ c : Fin (Module.finrank F2 V₁) × Fin (Module.finrank F2 V₂) → F2,
      (fun p : r₁ × n₂ => ∑ q, c q * (b₁ q.1 : r₁ → F2) p.1 * (b₂ q.2 : n₂ → F2) p.2) ∈ W := by
    intro c
    rw [mem_ofCheck_hgpHX_transpose_iff]
    constructor
    · intro j₂
      have heq : (fun i₁ => ∑ q, c q * (b₁ q.1 : r₁ → F2) i₁ * (b₂ q.2 : n₂ → F2) j₂) =
          ∑ k₁, (∑ k₂, c (k₁, k₂) * (b₂ k₂ : n₂ → F2) j₂) • (b₁ k₁ : r₁ → F2) := by
        funext i₁
        simp only [Fintype.sum_prod_type, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          Finset.sum_mul]
        refine Finset.sum_congr rfl fun k₁ _ => Finset.sum_congr rfl fun k₂ _ => ?_
        ring
      rw [heq]
      exact Submodule.sum_mem _ fun k₁ _ => Submodule.smul_mem _ _ (b₁ k₁).property
    · intro i₁
      have heq : (fun j₂ => ∑ q, c q * (b₁ q.1 : r₁ → F2) i₁ * (b₂ q.2 : n₂ → F2) j₂) =
          ∑ k₂, (∑ k₁, c (k₁, k₂) * (b₁ k₁ : r₁ → F2) i₁) • (b₂ k₂ : n₂ → F2) := by
        funext j₂
        simp only [Fintype.sum_prod_type_right, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          Finset.sum_mul]
      rw [heq]
      exact Submodule.sum_mem _ fun k₂ _ => Submodule.smul_mem _ _ (b₂ k₂).property
  have hcolRowMem : ∀ (u : W) (k₁ : Fin (Module.finrank F2 V₁)),
      (fun j₂ : n₂ => b₁.equivFun ⟨fun i₁ => u.val (i₁, j₂),
        (mem_ofCheck_hgpHX_transpose_iff H₁ H₂ u.val).1 u.property |>.1 j₂⟩ k₁) ∈ V₂ := by
    intro u k₁
    rw [LinearCode.mem_ofCheck]
    ext i₂
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
    have hlin : ∑ j₂ : n₂, H₂ i₂ j₂ * b₁.equivFun ⟨fun i₁ => u.val (i₁, j₂),
        ((mem_ofCheck_hgpHX_transpose_iff H₁ H₂ u.val).1 u.property).1 j₂⟩ k₁ =
        b₁.equivFun (∑ j₂ : n₂, H₂ i₂ j₂ • (⟨fun i₁ => u.val (i₁, j₂),
          ((mem_ofCheck_hgpHX_transpose_iff H₁ H₂ u.val).1 u.property).1 j₂⟩ : V₁)) k₁ := by
      rw [map_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun j₂ _ => ?_
      rw [map_smul, Pi.smul_apply, smul_eq_mul]
    rw [hlin]
    have hzero : (∑ j₂ : n₂, H₂ i₂ j₂ • (⟨fun i₁ => u.val (i₁, j₂),
        ((mem_ofCheck_hgpHX_transpose_iff H₁ H₂ u.val).1 u.property).1 j₂⟩ : V₁)) = 0 := by
      apply Subtype.ext
      funext i₁
      have h2 := congrFun (LinearCode.mem_ofCheck.1
        (((mem_ofCheck_hgpHX_transpose_iff H₁ H₂ u.val).1 u.property).2 i₁)) i₂
      simpa [Matrix.mulVec, dotProduct, Submodule.coe_sum, Finset.sum_apply] using h2
    rw [hzero, map_zero, Pi.zero_apply]
  let e : (Fin (Module.finrank F2 V₁) × Fin (Module.finrank F2 V₂) → F2) ≃ₗ[F2] W :=
    { toFun := fun c =>
        ⟨fun p => ∑ q, c q * (b₁ q.1 : r₁ → F2) p.1 * (b₂ q.2 : n₂ → F2) p.2, htoMem c⟩
      map_add' := fun c c' => by
        apply Subtype.ext; funext p
        simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun a c => by
        apply Subtype.ext; funext p
        simp [Finset.mul_sum, mul_assoc]
      invFun := fun u q =>
        b₂.equivFun ⟨fun j₂ => b₁.equivFun ⟨fun i₁ => u.val (i₁, j₂),
          ((mem_ofCheck_hgpHX_transpose_iff H₁ H₂ u.val).1 u.property).1 j₂⟩ q.1,
          hcolRowMem u q.1⟩ q.2
      left_inv := fun c => by
        funext ⟨k₁, k₂⟩
        have hv : ∀ j₂ : n₂,
            (⟨fun i₁ => ∑ q, c q * (b₁ q.1 : r₁ → F2) i₁ * (b₂ q.2 : n₂ → F2) j₂,
              ((mem_ofCheck_hgpHX_transpose_iff H₁ H₂ _).1 (htoMem c)).1 j₂⟩ : V₁) =
            ∑ i, (∑ j, c (i, j) * (b₂ j : n₂ → F2) j₂) • b₁ i := by
          intro j₂
          apply Subtype.ext; funext i₁
          simp only [Fintype.sum_prod_type, Submodule.coe_sum, Finset.sum_apply,
            SetLike.val_smul, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          ring
        have hstep1 : ∀ j₂ : n₂,
            b₁.equivFun ⟨fun i₁ => ∑ q, c q * (b₁ q.1 : r₁ → F2) i₁ * (b₂ q.2 : n₂ → F2) j₂,
              ((mem_ofCheck_hgpHX_transpose_iff H₁ H₂ _).1 (htoMem c)).1 j₂⟩ k₁ =
            ∑ j, c (k₁, j) * (b₂ j : n₂ → F2) j₂ := by
          intro j₂
          rw [hv j₂, map_sum, Finset.sum_apply]
          rw [Finset.sum_eq_single k₁]
          · simp
          · intro i _ hi
            simp [hi]
          · intro hmem; exact absurd (Finset.mem_univ k₁) hmem
        have hv2 : (⟨fun j₂ => b₁.equivFun
              ⟨fun i₁ => ∑ q, c q * (b₁ q.1 : r₁ → F2) i₁ * (b₂ q.2 : n₂ → F2) j₂,
                ((mem_ofCheck_hgpHX_transpose_iff H₁ H₂ _).1 (htoMem c)).1 j₂⟩ k₁,
              hcolRowMem ⟨_, htoMem c⟩ k₁⟩ : V₂) =
            ∑ j, c (k₁, j) • b₂ j := by
          apply Subtype.ext; funext j₂
          dsimp only
          rw [hstep1 j₂]
          simp [Finset.sum_apply]
        dsimp only
        rw [hv2, map_sum, Finset.sum_apply]
        rw [Finset.sum_eq_single k₂]
        · simp
        · intro j _ hj
          simp [hj]
        · intro hmem; exact absurd (Finset.mem_univ k₂) hmem
      right_inv := fun u => by
        apply Subtype.ext
        funext ⟨i₁, j₂⟩
        dsimp only
        rw [Fintype.sum_prod_type]
        have hinner : ∀ k₁, ∑ k₂,
            b₂.equivFun ⟨fun j₂' => b₁.equivFun ⟨fun i₁' => u.val (i₁', j₂'),
              ((mem_ofCheck_hgpHX_transpose_iff H₁ H₂ u.val).1 u.property).1 j₂'⟩ k₁,
              hcolRowMem u k₁⟩ k₂ * (b₁ k₁ : r₁ → F2) i₁ * (b₂ k₂ : n₂ → F2) j₂ =
            (b₁ k₁ : r₁ → F2) i₁ * b₁.equivFun ⟨fun i₁' => u.val (i₁', j₂),
              ((mem_ofCheck_hgpHX_transpose_iff H₁ H₂ u.val).1 u.property).1 j₂⟩ k₁ := by
          intro k₁
          have hsum := congrFun (congrArg Subtype.val
            (b₂.sum_equivFun ⟨fun j₂' => b₁.equivFun ⟨fun i₁' => u.val (i₁', j₂'),
              ((mem_ofCheck_hgpHX_transpose_iff H₁ H₂ u.val).1 u.property).1 j₂'⟩ k₁,
              hcolRowMem u k₁⟩)) j₂
          simp only [Submodule.coe_sum, Finset.sum_apply, SetLike.val_smul, Pi.smul_apply,
            smul_eq_mul] at hsum
          rw [← hsum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k₂ _ => ?_
          ring
        simp_rw [hinner]
        have hsum1 := congrFun (congrArg Subtype.val
          (b₁.sum_equivFun ⟨fun i₁' => u.val (i₁', j₂),
            ((mem_ofCheck_hgpHX_transpose_iff H₁ H₂ u.val).1 u.property).1 j₂⟩)) i₁
        simp only [Submodule.coe_sum, Finset.sum_apply, SetLike.val_smul, Pi.smul_apply,
          smul_eq_mul] at hsum1
        rw [← hsum1]
        exact Finset.sum_congr rfl fun k₁ _ => mul_comm _ _ }
  rw [← e.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin]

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
    exact rank_submatrix_equiv (hgpHX H₂ H₁) (Equiv.prodComm n₁ r₂) (hgpSwapEquiv r₁ n₁ r₂ n₂)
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

/-- LDPC row-weight preservation for `hgpHX`: a check has weight at most the sum of a row weight
of `H₁` and a column weight of `H₂`. Trivedi's notes (NAT3045 (2026), Part 2, Theorem 6.7) print
the maximum instead of the sum; recorded in `docs/paper-gaps/trivedi_hgp_check_weight.tex`. -/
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

private theorem hgpHZ_mulVec_eq_zero_iff {r₁ n₁ r₂ n₂ : Type*}
    [Fintype r₁] [Fintype n₁] [Fintype r₂] [Fintype n₂]
    [DecidableEq n₁] [DecidableEq r₂]
    (H₁ : Matrix r₁ n₁ F2) (H₂ : Matrix r₂ n₂ F2)
    (v : (n₁ × n₂) ⊕ (r₁ × r₂) → F2) :
    hgpHZ H₁ H₂ *ᵥ v = 0 ↔
      Matrix.of (fun j₁ j₂ => v (Sum.inl (j₁, j₂))) * H₂ᵀ =
        H₁ᵀ * Matrix.of (fun i₁ i₂ => v (Sum.inr (i₁, i₂))) := by
  constructor
  · intro hv
    ext j₁ i₂
    have h := congrFun hv (j₁, i₂)
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
      hgpHZ_apply_inl, hgpHZ_apply_inr, Pi.zero_apply] at h
    have hL : ∑ j₁' : n₁, ∑ j₂ : n₂,
        (if j₁ = j₁' then H₂ i₂ j₂ else 0) * v (Sum.inl (j₁', j₂)) =
        (Matrix.of (fun j₁ j₂ => v (Sum.inl (j₁, j₂))) * H₂ᵀ) j₁ i₂ := by
      rw [Finset.sum_eq_single j₁]
      · simp [Matrix.mul_apply, mul_comm]
      · intro j₁' _ hj₁'
        exact Finset.sum_eq_zero fun j₂ _ => by simp [Ne.symm hj₁']
      · intro hm; exact absurd (Finset.mem_univ j₁) hm
    have hR : ∑ i₁ : r₁, ∑ i₂' : r₂,
        (if i₂ = i₂' then H₁ i₁ j₁ else 0) * v (Sum.inr (i₁, i₂')) =
        (H₁ᵀ * Matrix.of (fun i₁ i₂ => v (Sum.inr (i₁, i₂)))) j₁ i₂ := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
      refine Finset.sum_congr rfl fun i₁ _ => ?_
      rw [Finset.sum_eq_single i₂]
      · simp
      · intro i₂' _ hi₂'; simp [Ne.symm hi₂']
      · intro hm; exact absurd (Finset.mem_univ i₂) hm
    rw [hL, hR] at h
    exact (f2_add_eq_zero_iff _ _).1 h
  · intro heq
    funext ⟨j₁, i₂⟩
    have h := congrFun (congrFun heq j₁) i₂
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
      hgpHZ_apply_inl, hgpHZ_apply_inr, Pi.zero_apply]
    have hL : ∑ j₁' : n₁, ∑ j₂ : n₂,
        (if j₁ = j₁' then H₂ i₂ j₂ else 0) * v (Sum.inl (j₁', j₂)) =
        (Matrix.of (fun j₁ j₂ => v (Sum.inl (j₁, j₂))) * H₂ᵀ) j₁ i₂ := by
      rw [Finset.sum_eq_single j₁]
      · simp [Matrix.mul_apply, mul_comm]
      · intro j₁' _ hj₁'
        exact Finset.sum_eq_zero fun j₂ _ => by simp [Ne.symm hj₁']
      · intro hm; exact absurd (Finset.mem_univ j₁) hm
    have hR : ∑ i₁ : r₁, ∑ i₂' : r₂,
        (if i₂ = i₂' then H₁ i₁ j₁ else 0) * v (Sum.inr (i₁, i₂')) =
        (H₁ᵀ * Matrix.of (fun i₁ i₂ => v (Sum.inr (i₁, i₂)))) j₁ i₂ := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
      refine Finset.sum_congr rfl fun i₁ _ => ?_
      rw [Finset.sum_eq_single i₂]
      · simp
      · intro i₂' _ hi₂'; simp [Ne.symm hi₂']
      · intro hm; exact absurd (Finset.mem_univ i₂) hm
    rw [hL, hR, h, F2.add_self]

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
  refine enat_eq_of_forall_natCast_le_iff fun d => ?_
  rw [CSSCode.le_zDistance_iff, CSSCode.le_xDistance_iff, CSSCode.zDistGE_hgp_iff]

/-- **Tillich–Zémor `X`-distance lower bound:** `min (d(ker H₂), d(ker H₁ᵀ)) ≤ xDistance`. -/
theorem CSSCode.min_minDist_le_xDistance_hgp {r₁ n₁ r₂ n₂ : Type*}
    [Fintype r₁] [Fintype n₁] [Fintype r₂] [Fintype n₂]
    [DecidableEq r₁] [DecidableEq n₁] [DecidableEq r₂] [DecidableEq n₂]
    (H₁ : Matrix r₁ n₁ F2) (H₂ : Matrix r₂ n₂ F2) :
    min (ClassicalCode.minDist (LinearCode.ofCheck H₂ : Set (n₂ → F2)))
      (ClassicalCode.minDist (LinearCode.ofCheck H₁ᵀ : Set (r₁ → F2))) ≤
      (CSSCode.hgp H₁ H₂).xDistance := by
  refine enat_le_of_forall_natCast_le fun d hd => ?_
  obtain ⟨hd₂, hd₁t⟩ := le_min_iff.1 hd
  rw [CSSCode.le_xDistance_iff, CSSCode.hgp, CSSCode.xDistGE_ofCheck_iff]
  intro v hv hw
  set A : Matrix n₁ n₂ F2 := Matrix.of fun j₁ j₂ => v (Sum.inl (j₁, j₂))
  set B : Matrix r₁ r₂ F2 := Matrix.of fun i₁ i₂ => v (Sum.inr (i₁, i₂))
  have hAB : A * H₂ᵀ = H₁ᵀ * B := (hgpHZ_mulVec_eq_zero_iff H₁ H₂ v).1 hv
  have hwA : (Finset.univ.filter fun p : n₁ × n₂ => A p.1 p.2 ≠ 0).card < d := by
    have hle : (Finset.univ.filter fun p : n₁ × n₂ => A p.1 p.2 ≠ 0).card ≤ hammingNorm v := by
      have hv' : v = Sum.elim (fun p : n₁ × n₂ => A p.1 p.2) (fun p : r₁ × r₂ => B p.1 p.2) := by
        funext q; cases q <;> rfl
      rw [hv', hammingNorm_sum_elim]
      exact Nat.le_add_right _ _
    exact lt_of_le_of_lt hle hw
  have hwB : (Finset.univ.filter fun p : r₁ × r₂ => B p.1 p.2 ≠ 0).card < d := by
    have hle : (Finset.univ.filter fun p : r₁ × r₂ => B p.1 p.2 ≠ 0).card ≤ hammingNorm v := by
      have hv' : v = Sum.elim (fun p : n₁ × n₂ => A p.1 p.2) (fun p : r₁ × r₂ => B p.1 p.2) := by
        funext q; cases q <;> rfl
      rw [hv', hammingNorm_sum_elim]
      exact Nat.le_add_left _ _
    exact lt_of_le_of_lt hle hw
  -- Step 1: every column of `A` lies in `ofGenerator H₁`, so `A = H₁ᵀ * U`.
  have hAcol : ∀ j₂ : n₂, A.col j₂ ∈ LinearCode.ofGenerator H₁ := by
    intro j₂
    rw [← LinearCode.dual_ofCheck, LinearCode.mem_dual]
    intro x hx
    set w : n₂ → F2 := x ᵥ* A
    have hw_ker : w ∈ LinearCode.ofCheck H₂ := by
      rw [LinearCode.mem_ofCheck]
      ext i₂
      have h1 : (H₂ *ᵥ w) i₂ = (x ᵥ* (A * H₂ᵀ)) i₂ := by
        simp only [w, Matrix.mulVec, Matrix.vecMul, dotProduct, Matrix.mul_apply,
          Matrix.transpose_apply, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j₁ _ => Finset.sum_congr rfl fun j₂' _ => ?_
        ring
      rw [h1, hAB, ← Matrix.vecMul_vecMul]
      have hx' : x ᵥ* H₁ᵀ = 0 := by
        ext i₁
        have h := congrFun (LinearCode.mem_ofCheck.1 hx) i₁
        simpa [Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm] using h
      rw [hx', Matrix.zero_vecMul, Pi.zero_apply]
    have hw_lt : hammingNorm w < d := by
      set SA := Finset.univ.filter fun p : n₁ × n₂ => A p.1 p.2 ≠ 0
      have hle1 : hammingNorm w ≤ (SA.image Prod.snd).card := by
        refine hammingNorm_le_card_of_forall_notMem fun j₂' hj₂' => ?_
        simp only [w, Matrix.vecMul, dotProduct]
        refine Finset.sum_eq_zero fun j₁ _ => ?_
        have h0 : A j₁ j₂' = 0 := by
          by_contra hne
          exact hj₂' (Finset.mem_image.2 ⟨(j₁, j₂'), Finset.mem_filter.2 ⟨Finset.mem_univ _, hne⟩,
            rfl⟩)
        rw [h0, mul_zero]
      exact lt_of_le_of_lt (hle1.trans Finset.card_image_le) hwA
    have hw0 : w = 0 := by
      by_contra hne
      have := (LinearCode.natCast_le_minDist_iff _).1 hd₂ w hw_ker hne
      omega
    exact congrFun hw0 j₂
  have hU_ex : ∀ j₂ : n₂, ∃ u : r₁ → F2, u ᵥ* H₁ = A.col j₂ := fun j₂ =>
    LinearCode.mem_ofGenerator.1 (hAcol j₂)
  choose u hu using hU_ex
  let U : Matrix r₁ n₂ F2 := Matrix.of fun i₁ j₂ => u j₂ i₁
  have hHU : H₁ᵀ * U = A := by
    ext j₁ j₂
    have h := congrFun (hu j₂) j₁
    simpa [U, Matrix.mul_apply, Matrix.vecMul, dotProduct, mul_comm] using h
  -- Step 2: every row of `B` lies in `ofGenerator H₂ᵀ`, so `B = V * H₂ᵀ`.
  have hBrow : ∀ i₁ : r₁, B.row i₁ ∈ LinearCode.ofGenerator H₂ᵀ := by
    intro i₁
    rw [← LinearCode.dual_ofCheck, LinearCode.mem_dual]
    intro y hy
    set z : r₁ → F2 := B *ᵥ y
    have hz_ker : z ∈ LinearCode.ofCheck H₁ᵀ := by
      rw [LinearCode.mem_ofCheck]
      change H₁ᵀ *ᵥ (B *ᵥ y) = 0
      rw [Matrix.mulVec_mulVec, ← hAB, ← Matrix.mulVec_mulVec, LinearCode.mem_ofCheck.1 hy,
        Matrix.mulVec_zero]
    have hz_lt : hammingNorm z < d := by
      set SB := Finset.univ.filter fun p : r₁ × r₂ => B p.1 p.2 ≠ 0
      have hle1 : hammingNorm z ≤ (SB.image Prod.fst).card := by
        refine hammingNorm_le_card_of_forall_notMem fun i₁' hi₁' => ?_
        simp only [z, Matrix.mulVec, dotProduct]
        refine Finset.sum_eq_zero fun i₂ _ => ?_
        have h0 : B i₁' i₂ = 0 := by
          by_contra hne
          exact hi₁' (Finset.mem_image.2 ⟨(i₁', i₂), Finset.mem_filter.2 ⟨Finset.mem_univ _, hne⟩,
            rfl⟩)
        rw [h0, zero_mul]
      exact lt_of_le_of_lt (hle1.trans Finset.card_image_le) hwB
    have hz0 : z = 0 := by
      by_contra hne
      have := (LinearCode.natCast_le_minDist_iff _).1 hd₁t z hz_ker hne
      omega
    rw [dotProduct_comm]
    exact congrFun hz0 i₁
  have hV_ex : ∀ i₁ : r₁, ∃ v' : n₂ → F2, v' ᵥ* H₂ᵀ = B.row i₁ := fun i₁ =>
    LinearCode.mem_ofGenerator.1 (hBrow i₁)
  choose v' hv' using hV_ex
  let V : Matrix r₁ n₂ F2 := Matrix.of fun i₁ j₂ => v' i₁ j₂
  have hVH : V * H₂ᵀ = B := by
    ext i₁ i₂
    have h := congrFun (hv' i₁) i₂
    simpa [V, Matrix.mul_apply, Matrix.vecMul, dotProduct] using h
  -- Step 3: reconcile `U` and `V` via a linear projection onto `ker H₁ᵀ`.
  set K := LinearCode.ofCheck H₁ᵀ
  obtain ⟨L, hKL⟩ := K.exists_isCompl
  let proj : (r₁ → F2) →ₗ[F2] (r₁ → F2) := K.projection L hKL
  let P : Matrix r₁ r₁ F2 := LinearMap.toMatrix' proj
  have hP_apply : ∀ x : r₁ → F2, P *ᵥ x = proj x := fun x =>
    congrFun (congrArg DFunLike.coe (LinearMap.mulVecLin_toMatrix' proj)) x
  have hHP : H₁ᵀ * P = 0 := by
    apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro x
    rw [map_zero, LinearMap.zero_apply]
    change (H₁ᵀ * P) *ᵥ x = 0
    rw [← Matrix.mulVec_mulVec, hP_apply]
    exact LinearCode.mem_ofCheck.1 (Submodule.projection_apply_mem hKL x)
  have hM0 : H₁ᵀ * ((U - V) * H₂ᵀ) = 0 := by
    rw [← Matrix.mul_assoc, Matrix.mul_sub, Matrix.sub_mul, hHU, Matrix.mul_assoc, hVH, hAB,
      sub_self]
  have h1PM : (1 - P) * (U - V) * H₂ᵀ = 0 := by
    rw [Matrix.mul_assoc]
    ext i₁ i₂
    have hcol : ((U - V) * H₂ᵀ).col i₂ ∈ K := by
      rw [LinearCode.mem_ofCheck]
      ext j₁
      have h := congrFun (congrFun hM0 j₁) i₂
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using h
    have hfix : P *ᵥ ((U - V) * H₂ᵀ).col i₂ = ((U - V) * H₂ᵀ).col i₂ := by
      rw [hP_apply]
      exact Submodule.projection_apply_left hKL ⟨_, hcol⟩
    have hdiff : ((1 - P) *ᵥ ((U - V) * H₂ᵀ).col i₂) i₁ = 0 := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, hfix, sub_self, Pi.zero_apply]
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using hdiff
  let W : Matrix r₁ n₂ F2 := U - P * (U - V)
  have hHW : H₁ᵀ * W = A := by
    simp only [W, Matrix.mul_sub, ← Matrix.mul_assoc, hHP, Matrix.zero_mul, sub_zero, hHU]
  have hWH : W * H₂ᵀ = B := by
    have hW_eq : W = V + (1 - P) * (U - V) := by
      simp only [W, Matrix.sub_mul, Matrix.one_mul]
      abel
    rw [hW_eq, Matrix.add_mul, h1PM, add_zero, hVH]
  rw [LinearCode.mem_ofGenerator]
  exact ⟨fun q : r₁ × n₂ => W q.1 q.2, (vecMul_hgpHX_eq_iff H₁ H₂ W v).2 ⟨hHW, hWH⟩⟩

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
        rw [openRepCheck_mulVec_apply, Pi.zero_apply, f2_add_eq_zero_iff] at hstep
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
`CSSCode.hgp (openRepCheck m) (openRepCheck m)` on `(m + 1)^2 + m^2` qubits.

Error Correction Zoo: <https://errorcorrectionzoo.org/c/surface> -/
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
        rw [ringRepCheck_mulVec_apply, Pi.zero_apply, f2_add_eq_zero_iff] at hstep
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
    ringRepCheck_transpose_mulVec_apply, f2_add_eq_zero_iff]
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
`CSSCode.hgp (ringRepCheck L hL) (ringRepCheck L hL)` on `2 * L^2` qubits.

Error Correction Zoo: <https://errorcorrectionzoo.org/c/toric> -/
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
