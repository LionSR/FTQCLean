/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Fintype.Perm

/-!
# The Cauchy–Binet formula

For `A : Matrix ι n R` and `B : Matrix n ι R`,

`det (A * B) = ∑_{S ⊆ n, |S| = |ι|} det (A_{·, S}) det (B_{S, ·})`.

The submatrices are indexed by `ι` through a fixed bijection `ι ≃ S`
(`CauchyBinet.emb`); the product of the two determinants does not depend on that choice.

**Proof.** Expanding `det (A B)` by the Leibniz formula and multiplying out gives
`∑_{p : ι → n} (∏ᵢ B_{p i, i}) det (A_{·, p})`. A non-injective `p` repeats a column of `A`, so its
term vanishes. Grouping the injective `p` by their image `S` and writing `p = emb_S ∘ τ` with a
permutation `τ`, the inner sum is `det (A_{·,S}) ∑_τ sign τ ∏ᵢ B_{emb_S (τ i), i}`, which is
`det (A_{·,S}) det (B_{S,·})`.

## Main results

* `CauchyBinet.det_mul_eq_sum`: the expansion over all maps `ι → n`.
* `CauchyBinet.det_mul`: the Cauchy–Binet formula.
* `CauchyBinet.det_mul_transpose`: `det (A Aᵀ) = ∑_S det (A_{·,S})²`.
-/

open Finset Matrix Equiv

namespace CauchyBinet

variable {ι n R : Type*} [Fintype ι] [CommRing R]

/-- The `|ι|`-element subsets of `n`. -/
abbrev Subsets (ι n : Type*) [Fintype ι] := {S : Finset n // #S = Fintype.card ι}

theorem card_eq (S : Subsets ι n) : Fintype.card ι = Fintype.card S.val := by
  rw [Fintype.card_coe, S.property]

/-- A fixed bijection between `ι` and an `|ι|`-element subset. -/
noncomputable def equiv (S : Subsets ι n) : ι ≃ S.val := Fintype.equivOfCardEq (card_eq S)

/-- The fixed enumeration `ι → n` of an `|ι|`-element subset. -/
noncomputable def emb (S : Subsets ι n) (i : ι) : n := (equiv S i : n)

theorem emb_injective (S : Subsets ι n) : Function.Injective (emb S) :=
  Subtype.val_injective.comp (equiv S).injective

theorem emb_mem (S : Subsets ι n) (i : ι) : emb S i ∈ S.val := (equiv S i).property

theorem image_emb [DecidableEq n] (S : Subsets ι n) : univ.image (emb S) = S.val := by
  refine eq_of_subset_of_card_le (fun a ha => ?_) ?_
  · obtain ⟨i, -, rfl⟩ := mem_image.1 ha
    exact emb_mem S i
  · rw [card_image_of_injective _ (emb_injective S), card_univ, S.property]

/-- The expansion of `det (A B)` over all maps `p : ι → n`. -/
theorem det_mul_eq_sum [DecidableEq ι] [Fintype n] (A : Matrix ι n R) (B : Matrix n ι R) :
    det (A * B) = ∑ p : ι → n, (∏ i, B (p i) i) * det (A.submatrix id p) := by
  have h : det (A * B) =
      ∑ p : ι → n, ∑ σ : Perm ι, ((Perm.sign σ : ℤ) : R) * ∏ i, A (σ i) (p i) * B (p i) i := by
    simp only [det_apply', Matrix.mul_apply, prod_univ_sum, mul_sum, Fintype.piFinset_univ]
    rw [Finset.sum_comm]
  rw [h]
  refine sum_congr rfl fun p _ => ?_
  rw [det_apply', mul_sum]
  refine sum_congr rfl fun σ _ => ?_
  simp only [submatrix_apply, id, prod_mul_distrib]
  ring

theorem det_submatrix_eq_zero [DecidableEq ι] {A : Matrix ι n R} {p : ι → n}
    (hp : ¬Function.Injective p) :
    det (A.submatrix id p) = 0 := by
  obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.1 hp
  exact det_zero_of_column_eq hne fun k => by simp [hij]

/-- The injective maps `ι → n` with image `S` are `emb S ∘ τ` for permutations `τ`. -/
theorem bijective_comp [DecidableEq n] (S : Subsets ι n) :
    Function.Bijective fun τ : Perm ι =>
      (⟨⟨emb S ∘ τ, (emb_injective S).comp τ.injective⟩, by
        classical
        apply Subtype.ext
        change univ.image (emb S ∘ τ) = S.val
        rw [← image_image, image_univ_equiv, image_emb]⟩ :
        {p : {p : ι → n // Function.Injective p} //
          (⟨univ.image p.val, by rw [card_image_of_injective _ p.property,
            card_univ]⟩ : Subsets ι n) =
            S}) := by
  refine ⟨fun τ₁ τ₂ h => ?_, fun ⟨⟨p, hp⟩, hS⟩ => ?_⟩
  · have h' := congrArg (fun q => q.val.val) h
    exact Equiv.ext fun i => (emb_injective S) (congrFun h' i)
  · have hmem : ∀ i, p i ∈ S.val := fun i => by
      rw [← congrArg Subtype.val hS]
      exact mem_image_of_mem _ (mem_univ i)
    let f : ι → ι := fun i => (equiv S).symm ⟨p i, hmem i⟩
    have hf : Function.Injective f := by
      intro i j hij
      have := congrArg (fun x => ((equiv S x : S.val) : n)) hij
      simp only [f, Equiv.apply_symm_apply] at this
      exact hp this
    refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 hf), ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    funext i
    simp [f, emb]

/-- **The Cauchy–Binet formula.** -/
theorem det_mul [DecidableEq ι] [Fintype n] (A : Matrix ι n R) (B : Matrix n ι R) :
    det (A * B) = ∑ S : Subsets ι n,
      det (A.submatrix id (emb S)) * det (B.submatrix (emb S) id) := by
  classical
  set G : (ι → n) → R := fun p => (∏ i, B (p i) i) * det (A.submatrix id p)
  have hzero : ∑ p : {p : ι → n // ¬Function.Injective p}, G p = 0 :=
    sum_eq_zero fun p _ => by simp only [G, det_submatrix_eq_zero p.property, mul_zero]
  rw [det_mul_eq_sum, ← Fintype.sum_subtype_add_sum_subtype (fun p => Function.Injective p),
    hzero, add_zero]
  let img : {p : ι → n // Function.Injective p} → Subsets ι n :=
    fun p => ⟨univ.image p.val, by rw [card_image_of_injective _ p.property, card_univ]⟩
  rw [← Fintype.sum_fiberwise img]
  refine sum_congr rfl fun S _ => ?_
  rw [← Fintype.sum_bijective _ (bijective_comp S) (fun τ => G (emb S ∘ τ)) (fun p => G p.val.val)
    fun τ => rfl]
  have hA : ∀ τ : Perm ι, det (A.submatrix id (emb S ∘ τ)) =
      ((Perm.sign τ : ℤ) : R) * det (A.submatrix id (emb S)) := fun τ => by
    rw [← det_permute', submatrix_submatrix]
    rfl
  simp only [G, hA]
  rw [det_apply' (B.submatrix (emb S) id), mul_sum]
  refine sum_congr rfl fun τ _ => ?_
  simp only [submatrix_apply, id, Function.comp_apply]
  ring

/-- `det (A Aᵀ) = ∑_S det (A_{·,S})²`. -/
theorem det_mul_transpose [DecidableEq ι] [Fintype n] (A : Matrix ι n R) :
    det (A * Aᵀ) = ∑ S : Subsets ι n, det (A.submatrix id (emb S)) ^ 2 := by
  rw [det_mul]
  refine sum_congr rfl fun S _ => ?_
  rw [sq, ← transpose_submatrix, det_transpose]

end CauchyBinet
