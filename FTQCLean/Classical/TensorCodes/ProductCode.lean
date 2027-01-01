/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.ProductCodes.HGP
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic

/-!
# Product codes

For binary vectors `a : ι → F2` and `b : κ → F2`, the tensor product `a ⊗ b` is the vector
`(i, j) ↦ a i * b j` on `ι × κ`; listing it in lexicographic order gives the vector
`[a₁ b, a₂ b, …, aₙ b]` of the notes. The product code `C₁ ⊗ C₂` of two binary linear codes is
spanned by the vectors `x₁ ⊗ x₂` with `xᵢ ∈ Cᵢ`. Viewing a word on `ι × κ` as an `ι × κ` array,
the product code of `ker H₁` and `ker H₂` is the code of arrays whose columns lie in `ker H₁` and
whose rows lie in `ker H₂`, with parity-check matrix `[H₁ ⊗ I; I ⊗ H₂]`.

Source: R. Trivedi, NAT7038 (Winter 2026), *Hypergraph product codes*, Section 2.1, item (2) of
the remark after Lemma 2.2 (equations (2.6)–(2.8)).

## Main definitions

* `vecTensor`: the tensor product `a ⊗ b` of two binary vectors.
* `vecTensorBilin`, `tensorEmb`: the same as a bilinear map and as a linear map on the tensor
  product of the two spaces.
* `LinearCode.productCodeSpan`: the product code `C₁ ⊗ C₂`, equation (2.6).
* `productCheck`: the parity-check matrix `[H₁ ⊗ I; I ⊗ H₂]`, equation (2.7).

## Main statements

* `tensorEmb_injective`: `(ι → F2) ⊗ (κ → F2) ≅ (ι × κ → F2)` through `a ⊗ b ↦ a ⊗ b`.
* `LinearCode.finrank_productCodeSpan`: `dim (C₁ ⊗ C₂) = k₁ k₂`.
* `LinearCode.productCodeSpan_ofCheck`: `ker H₁ ⊗ ker H₂ = ker [H₁ ⊗ I; I ⊗ H₂]`, equation (2.7).
* `LinearCode.mem_ofCheck_productCheck_iff`: the code of (2.7) is the code of arrays with columns
  in `ker H₁` and rows in `ker H₂`.
* `hgpHX_eq_transpose_productCheck`, `hgpHZ_eq_transpose_productCheck`: equation (2.8),
  `C_X = (C₁ᵀ ⊗ C₂)ᵀ` and `C_Z = (C₁ ⊗ C₂ᵀ)ᵀ`, as identities of parity-check matrices.
-/

open Matrix Module TensorProduct
open scoped Kronecker

variable {ι κ : Type*}

/-- The tensor product `a ⊗ b` of two binary vectors, the vector `(i, j) ↦ a i * b j`
(Trivedi, NAT7038 (2026), *Hypergraph product codes*, after equation (2.6)). -/
def vecTensor (a : ι → F2) (b : κ → F2) : ι × κ → F2 :=
  fun p ↦ a p.1 * b p.2

@[simp] theorem vecTensor_apply (a : ι → F2) (b : κ → F2) (i : ι) (j : κ) :
    vecTensor a b (i, j) = a i * b j :=
  rfl

/-- The tensor product of binary vectors as a bilinear map
(Trivedi, NAT7038 (2026), *Hypergraph product codes*, after equation (2.6)). -/
def vecTensorBilin : (ι → F2) →ₗ[F2] (κ → F2) →ₗ[F2] (ι × κ → F2) :=
  LinearMap.mk₂ F2 vecTensor
    (fun _ _ _ ↦ funext fun _ ↦ add_mul _ _ _)
    (fun _ _ _ ↦ funext fun _ ↦ mul_assoc _ _ _)
    (fun _ _ _ ↦ funext fun _ ↦ mul_add _ _ _)
    (fun _ _ _ ↦ funext fun _ ↦ mul_left_comm _ _ _)

@[simp] theorem vecTensorBilin_apply (a : ι → F2) (b : κ → F2) :
    vecTensorBilin a b = vecTensor a b :=
  rfl

/-- The linear map `(ι → F2) ⊗ (κ → F2) → (ι × κ → F2)` sending `a ⊗ b` to `vecTensor a b`
(Trivedi, NAT7038 (2026), *Hypergraph product codes*, equation (2.6)). -/
noncomputable def tensorEmb : (ι → F2) ⊗[F2] (κ → F2) →ₗ[F2] (ι × κ → F2) :=
  TensorProduct.lift vecTensorBilin

@[simp] theorem tensorEmb_tmul (a : ι → F2) (b : κ → F2) :
    tensorEmb (a ⊗ₜ b) = vecTensor a b :=
  rfl

/-- The map `a ⊗ b ↦ vecTensor a b` is injective, so `(ι → F2) ⊗ (κ → F2)` is identified with
the words on `ι × κ` (Trivedi, NAT7038 (2026), *Hypergraph product codes*, equation (2.6)). -/
theorem tensorEmb_injective [Finite κ] :
    Function.Injective (tensorEmb : (ι → F2) ⊗[F2] (κ → F2) →ₗ[F2] (ι × κ → F2)) := by
  cases nonempty_fintype κ
  classical
  let e : (ι → F2) ⊗[F2] (κ → F2) ≃ₗ[F2] (ι × κ → F2) :=
    (TensorProduct.piScalarRight F2 F2 (ι → F2) κ).trans
      ((LinearEquiv.curry F2 F2 κ ι).symm.trans
        (LinearEquiv.funCongrLeft F2 F2 (Equiv.prodComm ι κ)))
  have h : tensorEmb = e.toLinearMap := by
    refine TensorProduct.ext' fun a b ↦ funext fun ⟨i, j⟩ ↦ ?_
    simp [e, mul_comm, TensorProduct.piScalarRightHom_tmul]
  rw [h]
  exact e.injective

/-- Every row `j ↦ t (i, j)` of an element `t` of the image of `P ⊗ Q` lies in `Q`. -/
theorem tensorEmb_mapIncl_row_mem (P : Submodule F2 (ι → F2)) (Q : Submodule F2 (κ → F2))
    (t : P ⊗[F2] Q) (i : ι) : (fun j ↦ tensorEmb (mapIncl P Q t) (i, j)) ∈ Q := by
  induction t using TensorProduct.inductionOn with
  | tmul x y =>
    have : (fun j ↦ tensorEmb (mapIncl P Q (x ⊗ₜ y)) (i, j)) = (x : ι → F2) i • (y : κ → F2) := by
      funext j; simp
    rw [this]
    exact Q.smul_mem _ y.property
  | add a b ha hb =>
    simp only [map_add, Pi.add_apply]
    exact Q.add_mem ha hb

/-- Every column `i ↦ t (i, j)` of an element `t` of the image of `P ⊗ Q` lies in `P`. -/
theorem tensorEmb_mapIncl_col_mem (P : Submodule F2 (ι → F2)) (Q : Submodule F2 (κ → F2))
    (t : P ⊗[F2] Q) (j : κ) : (fun i ↦ tensorEmb (mapIncl P Q t) (i, j)) ∈ P := by
  induction t using TensorProduct.inductionOn with
  | tmul x y =>
    have : (fun i ↦ tensorEmb (mapIncl P Q (x ⊗ₜ y)) (i, j)) = (y : κ → F2) j • (x : ι → F2) := by
      funext i; simp [mul_comm]
    rw [this]
    exact P.smul_mem _ x.property
  | add a b ha hb =>
    simp only [map_add, Pi.add_apply]
    exact P.add_mem ha hb

/-- The inclusion of `P ⊗ Q` into the words on `ι × κ` is injective. -/
theorem tensorEmb_mapIncl_injective [Finite κ] (P : Submodule F2 (ι → F2))
    (Q : Submodule F2 (κ → F2)) : Function.Injective (tensorEmb ∘ₗ mapIncl P Q) :=
  tensorEmb_injective.comp
    (TensorProduct.map_injective_of_flat_flat _ _ P.subtype_injective Q.subtype_injective)

/-! ### Kronecker products with an identity acting on arrays -/

/-- `(H ⊗ I) x` acts on each column of the array `x`. -/
theorem kronecker_one_mulVec_apply {r n : Type*} [Fintype n] [Fintype κ] [DecidableEq κ]
    (H : Matrix r n F2) (x : n × κ → F2) (i : r) (j : κ) :
    ((H ⊗ₖ (1 : Matrix κ κ F2)) *ᵥ x) (i, j) = (H *ᵥ fun a ↦ x (a, j)) i := by
  simp only [Matrix.mulVec, dotProduct, Matrix.kronecker_apply, Matrix.one_apply,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_eq_single j]
  · simp
  · intro b _ hb; simp [Ne.symm hb]
  · intro h; exact absurd (Finset.mem_univ j) h

/-- `(I ⊗ H) x` acts on each row of the array `x`. -/
theorem one_kronecker_mulVec_apply {r n : Type*} [Fintype n] [Fintype ι] [DecidableEq ι]
    (H : Matrix r n F2) (x : ι × n → F2) (i : ι) (j : r) :
    (((1 : Matrix ι ι F2) ⊗ₖ H) *ᵥ x) (i, j) = (H *ᵥ fun b ↦ x (i, b)) j := by
  simp only [Matrix.mulVec, dotProduct, Matrix.kronecker_apply, Matrix.one_apply,
    Fintype.sum_prod_type]
  rw [Finset.sum_eq_single i]
  · simp
  · intro a _ ha; simp [Ne.symm ha]
  · intro h; exact absurd (Finset.mem_univ i) h

namespace LinearCode

/-- The product code `C₁ ⊗ C₂`, spanned by the words `x₁ ⊗ x₂` with `x₁ ∈ C₁` and `x₂ ∈ C₂`
(Trivedi, NAT7038 (2026), *Hypergraph product codes*, equation (2.6)).

**Local fix (span):** equation (2.6) prints `C₁ ⊗ C₂` as the set of the words `x₁ ⊗ x₂`, which
is not closed under addition; the notes then call it a linear code, so the intended code is the
span of that set, which is what is defined here (`productCodeSpan_eq_span`). Recorded in
`docs/paper-gaps/trivedi_product_code_span.tex`.

Error Correction Zoo: <https://errorcorrectionzoo.org/c/tensor> -/
def productCodeSpan (C₁ : LinearCode F2 ι) (C₂ : LinearCode F2 κ) : LinearCode F2 (ι × κ) :=
  Submodule.map₂ vecTensorBilin C₁ C₂

/-- The product code is the span of the words `x₁ ⊗ x₂`
(Trivedi, NAT7038 (2026), *Hypergraph product codes*, equation (2.6)). -/
theorem productCodeSpan_eq_span (C₁ : LinearCode F2 ι) (C₂ : LinearCode F2 κ) :
    productCodeSpan C₁ C₂ =
      Submodule.span F2 (Set.image2 vecTensor (C₁ : Set (ι → F2)) (C₂ : Set (κ → F2))) :=
  Submodule.map₂_eq_span_image2 _ _ _

theorem vecTensor_mem_productCodeSpan {C₁ : LinearCode F2 ι} {C₂ : LinearCode F2 κ} {x : ι → F2}
    {y : κ → F2} (hx : x ∈ C₁) (hy : y ∈ C₂) : vecTensor x y ∈ productCodeSpan C₁ C₂ :=
  Submodule.apply_mem_map₂ _ hx hy

/-- The product code is the image of `C₁ ⊗ C₂` in the words on `ι × κ`. -/
theorem productCodeSpan_eq_range (C₁ : LinearCode F2 ι) (C₂ : LinearCode F2 κ) :
    productCodeSpan C₁ C₂ = LinearMap.range (tensorEmb ∘ₗ mapIncl C₁ C₂) :=
  TensorProduct.map₂_eq_range_lift_comp_mapIncl _ _ _

/-- The product of codes with `k₁` and `k₂` encoded bits encodes `k₁ k₂` bits
(Trivedi, NAT7038 (2026), *Hypergraph product codes*, remark after equation (2.7)). -/
theorem finrank_productCodeSpan [Finite κ] (C₁ : LinearCode F2 ι) (C₂ : LinearCode F2 κ) :
    finrank F2 (productCodeSpan C₁ C₂) = finrank F2 C₁ * finrank F2 C₂ := by
  rw [productCodeSpan_eq_range, LinearMap.finrank_range_of_inj (tensorEmb_mapIncl_injective C₁ C₂),
    Module.finrank_tensorProduct]

end LinearCode

/-- The parity-check matrix `[H₁ ⊗ I_{n₂}; I_{n₁} ⊗ H₂]` of the product code
(Trivedi, NAT7038 (2026), *Hypergraph product codes*, equation (2.7)). -/
def productCheck {r₁ n₁ r₂ n₂ : Type*} [DecidableEq n₁] [DecidableEq n₂]
    (H₁ : Matrix r₁ n₁ F2) (H₂ : Matrix r₂ n₂ F2) :
    Matrix ((r₁ × n₂) ⊕ (n₁ × r₂)) (n₁ × n₂) F2 :=
  Matrix.fromRows (H₁ ⊗ₖ (1 : Matrix n₂ n₂ F2)) ((1 : Matrix n₁ n₁ F2) ⊗ₖ H₂)

namespace LinearCode

variable {r₁ n₁ r₂ n₂ : Type*} [Fintype n₁] [Fintype n₂] [DecidableEq n₁] [DecidableEq n₂]

/-- A word on `n₁ × n₂` passes the checks (2.7) exactly when, as an array, its columns lie in
`ker H₁` and its rows lie in `ker H₂` (Trivedi, NAT7038 (2026), *Hypergraph product codes*,
equation (2.7)). -/
theorem mem_ofCheck_productCheck_iff (H₁ : Matrix r₁ n₁ F2) (H₂ : Matrix r₂ n₂ F2)
    (x : n₁ × n₂ → F2) :
    x ∈ ofCheck (productCheck H₁ H₂) ↔
      (∀ j, (fun i ↦ x (i, j)) ∈ ofCheck H₁) ∧ (∀ i, (fun j ↦ x (i, j)) ∈ ofCheck H₂) := by
  simp only [mem_ofCheck, productCheck, fromRows_mulVec, funext_iff, Sum.forall, Sum.elim_inl,
    Sum.elim_inr, Pi.zero_apply, Prod.forall, _root_.kronecker_one_mulVec_apply,
    one_kronecker_mulVec_apply]
  exact and_congr forall_comm Iff.rfl

/-- The product of the codes checked by `H₁` and `H₂` is the code checked by
`[H₁ ⊗ I; I ⊗ H₂]` (Trivedi, NAT7038 (2026), *Hypergraph product codes*, equation (2.7)). -/
theorem productCodeSpan_ofCheck [Finite r₁] (H₁ : Matrix r₁ n₁ F2) (H₂ : Matrix r₂ n₂ F2) :
    productCodeSpan (ofCheck H₁) (ofCheck H₂) = ofCheck (productCheck H₁ H₂) := by
  cases nonempty_fintype r₁
  classical
  have hle : productCodeSpan (ofCheck H₁) (ofCheck H₂) ≤ ofCheck (productCheck H₁ H₂) := by
    rw [productCodeSpan_eq_span, Submodule.span_le]
    rintro _ ⟨x, hx, y, hy, rfl⟩
    rw [SetLike.mem_coe, mem_ofCheck_productCheck_iff]
    refine ⟨fun j ↦ ?_, fun i ↦ ?_⟩
    · have : (fun i ↦ vecTensor x y (i, j)) = y j • x := by funext i; simp [mul_comm]
      rw [this]; exact Submodule.smul_mem _ _ hx
    · have : (fun j ↦ vecTensor x y (i, j)) = x i • y := by funext j; simp
      rw [this]; exact Submodule.smul_mem _ _ hy
  have heq : ofCheck (productCheck H₁ H₂) = ofCheck (hgpHX H₁ᵀ H₂)ᵀ := by
    ext x
    rw [mem_ofCheck_productCheck_iff, mem_ofCheck_hgpHX_transpose_iff]
    rfl
  refine Submodule.eq_of_le_of_finrank_eq hle ?_
  rw [finrank_productCodeSpan, heq, finrank_ofCheck_hgpHX_transpose]
  rfl

end LinearCode

/-- Equation (2.8), `X` half: the `X`-check matrix of the hypergraph product is the transpose of
the parity-check matrix (2.7) of `C₁ᵀ ⊗ C₂`, so that `C_X = (C₁ᵀ ⊗ C₂)ᵀ`, where `Cᵀ` is the code
checked by the transpose of the chosen check matrix (Trivedi, NAT7038 (2026), *Hypergraph
product codes*, equations (2.5) and (2.8)). -/
theorem hgpHX_eq_transpose_productCheck {r₁ n₁ r₂ n₂ : Type*} [DecidableEq r₁]
    [DecidableEq n₂] (H₁ : Matrix r₁ n₁ F2) (H₂ : Matrix r₂ n₂ F2) :
    hgpHX H₁ H₂ = (productCheck H₁ᵀ H₂)ᵀ := by
  ext ⟨i₁, j₂⟩ (⟨j₁, j₂'⟩ | ⟨i₁', i₂⟩)
  · simp [productCheck, Matrix.one_apply, eq_comm]
  · simp [productCheck, Matrix.one_apply, eq_comm]

/-- Equation (2.8), `Z` half: the `Z`-check matrix of the hypergraph product is the transpose of
the parity-check matrix (2.7) of `C₁ ⊗ C₂ᵀ`, so that `C_Z = (C₁ ⊗ C₂ᵀ)ᵀ`; the two blocks of
qubits appear in the other order in (2.7) (Trivedi, NAT7038 (2026), *Hypergraph product codes*,
equations (2.5) and (2.8)). -/
theorem hgpHZ_eq_transpose_productCheck {r₁ n₁ r₂ n₂ : Type*} [DecidableEq n₁]
    [DecidableEq r₂] (H₁ : Matrix r₁ n₁ F2) (H₂ : Matrix r₂ n₂ F2) :
    hgpHZ H₁ H₂ = (productCheck H₁ H₂ᵀ)ᵀ.submatrix id (Equiv.sumComm _ _) := by
  ext ⟨j₁, i₂⟩ (⟨j₁', j₂⟩ | ⟨i₁, i₂'⟩)
  · simp [productCheck, Matrix.one_apply, eq_comm]
  · simp [productCheck, Matrix.one_apply, eq_comm]
