/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.ProductExpansionRank
import FTQCLean.Classical.ProductExpansionRobust

/-!
# Product expansion from sparse genericity

This file proves the deterministic part of the Kalachev–Panteleev theorem: two-sided product
expansion for random codes.

A code `U` is **sparse-generic** with parameters `a, t` if every nonzero space `V` of dimension
at most `t`, spanned by words of weight at most `a`, meets `U` in less than half its dimension.
Random codes have this property, which is proved elsewhere.

Let both codes be sparse-generic. Let every light word of `C₁ ⊞ C₂` have column and row spaces of
dimension at most `t`. Then every light word vanishes on the rectangle `A × B` of its light rows
and light columns (Kalachev–Panteleev, Lemma 10). Here a row is light if it has at most `a / 2`
nonzero entries, and similarly for columns. The proof:

* Lift `x` on `A × B` to a word `x'` of `C₁ ⊞ C₂` (Lemma 9). Its columns are the lifts
  `L₁ (x_{·, b})` (`b ∈ B`) and its rows are `L₂ (x_{a, ·})` (`a ∈ A`). These have weight at most
  `a / 2 + |Aᶜ|` and `a / 2 + |Bᶜ|`.
* If `x'` were nonzero, its column and row spaces would be sparse. Then genericity together with
  `LinearCode.not_generic` gives a contradiction.

The splitting along the zero rectangle (`LinearCode.exists_split_of_vanish`) gives a decomposition
using at most `|Aᶜ| + |Bᶜ| ≤ 2 |x| / (a / 2 + 1)` lines. Heavy words are handled trivially.

## Main results

* `LinearCode.exists_restrictLift`: the lifts `L` of Lemma 9.
* `LinearCode.extend`: the extension `x' = (L₁ ⊗ L₂) x` and its properties.
* `LinearCode.IsSparseGeneric`, `LinearCode.IsSparseGeneric.dist`.
* `LinearCode.vanish_of_sparseGeneric`: the zero rectangle (Lemma 10).
* `LinearCode.isProductExpanding_of_sparseGeneric`: product expansion (Theorem 1, deterministic
  part).

## References

* G. Kalachev and P. Panteleev, *Two-sided robustly testable codes*, arXiv:2206.09973, §2.3.
-/

open Finset Module
open scoped Matrix

namespace LinearCode

variable {K ι ι₁ ι₂ : Type*} [Field K]

/-! ### Lifts -/

section Lift

variable [Fintype ι] [DecidableEq ι]

/-- **Lifts** (Kalachev–Panteleev, proof of Lemma 9). If `T` carries an information set of `C`,
some linear map keeps the values on `T`, depends only on them, and fixes `C`. -/
theorem exists_restrictLift {C : LinearCode K ι} {T : Finset ι}
    (hT : C ⊓ supp ((Tᶜ : Finset ι) : Set ι) = ⊥) :
    ∃ L : (ι → K) →ₗ[K] (ι → K), (∀ y, ∀ i ∈ T, L y i = y i) ∧ (∀ c ∈ C, L c = c) ∧
      ∀ y, L (mask T y) = L y := by
  obtain ⟨lam, -, hlam⟩ := exists_lift hT
  refine ⟨mask T + mask Tᶜ ∘ₗ lam ∘ₗ mask T, fun y i hi => ?_, fun c hc => ?_, fun y => ?_⟩
  · simp [mask, hi]
  · have h := hlam c hc (mask T c) fun i hi => by simp [mask, hi]
    funext i
    simp only [LinearMap.add_apply, LinearMap.coe_comp, Function.comp_apply, h]
    by_cases hi : i ∈ T <;> simp [mask, hi]
  · have : mask T (mask T y) = mask T y := by
      funext i
      by_cases hi : i ∈ T <;> simp [mask, hi]
    simp only [LinearMap.add_apply, LinearMap.coe_comp, Function.comp_apply, this]

/-- A lift adds at most `|Tᶜ|` to the weight on `T`. -/
theorem hammingNorm_lift_le [DecidableEq K] {L : (ι → K) →ₗ[K] (ι → K)} {T : Finset ι}
    (hL : ∀ y, ∀ i ∈ T, L y i = y i) (y : ι → K) :
    hammingNorm (L y) ≤ #{i ∈ T | y i ≠ 0} + Tᶜ.card := by
  unfold hammingNorm
  calc #{i | L y i ≠ 0} ≤ #({i ∈ T | y i ≠ 0} ∪ Tᶜ) := by
        refine card_le_card fun i hi => ?_
        simp only [mem_filter, mem_univ, true_and] at hi
        by_cases hiT : i ∈ T
        · rw [hL y i hiT] at hi
          exact mem_union_left _ (mem_filter.2 ⟨hiT, hi⟩)
        · exact mem_union_right _ (mem_compl.2 hiT)
    _ ≤ _ := card_union_le _ _

/-- The value of a lift through the values on `T`. -/
theorem lift_apply_eq_sum {L : (ι → K) →ₗ[K] (ι → K)} {T : Finset ι}
    (hL : ∀ y, L (mask T y) = L y) (y : ι → K) (i : ι) :
    L y i = ∑ i', (if i' ∈ T then y i' else 0) * L (Pi.single i' 1) i := by
  rw [← hL y, linearMap_apply_eq_sum]
  rfl

end Lift

/-! ### The extension of Lemma 9 -/

section Extend

/-- The extension `x' = (L₁ ⊗ L₂) x`: apply `L₂` to every row and then `L₁` to every column. -/
def extend (L₁ : (ι₁ → K) →ₗ[K] (ι₁ → K)) (L₂ : (ι₂ → K) →ₗ[K] (ι₂ → K))
    (x : ι₁ × ι₂ → K) : ι₁ × ι₂ → K :=
  fun p => L₁ (fun i => L₂ (row x i) p.2) p.1

theorem extend_add (L₁ : (ι₁ → K) →ₗ[K] (ι₁ → K)) (L₂ : (ι₂ → K) →ₗ[K] (ι₂ → K))
    (x y : ι₁ × ι₂ → K) : extend L₁ L₂ (x + y) = extend L₁ L₂ x + extend L₁ L₂ y := by
  funext ⟨i, j⟩
  have h : (fun i' => L₂ (row (x + y) i') j) =
      (fun i' => L₂ (row x i') j) + fun i' => L₂ (row y i') j := by
    funext i'
    have : row (x + y) i' = row x i' + row y i' := rfl
    simp only [this, map_add, Pi.add_apply]
  simp only [extend, h, map_add, Pi.add_apply]

/-- The columns of the extension of a `C₁`-column word lie in `C₁`. -/
theorem extend_mem_productCode_left [Finite ι₂] {C₁ : LinearCode K ι₁}
    {L₁ : (ι₁ → K) →ₗ[K] (ι₁ → K)} (hL₁ : ∀ c ∈ C₁, L₁ c = c) (L₂ : (ι₂ → K) →ₗ[K] (ι₂ → K))
    {c : ι₁ × ι₂ → K} (hc : c ∈ productCode C₁ ⊤) : extend L₁ L₂ c ∈ productCode C₁ ⊤ := by
  classical
  cases nonempty_fintype ι₂
  refine ⟨fun _ => Submodule.mem_top, fun j => ?_⟩
  have hz : (fun i => L₂ (row c i) j) = ∑ j', L₂ (Pi.single j' 1) j • col c j' := by
    funext i
    rw [linearMap_apply_eq_sum, Finset.sum_apply]
    refine sum_congr rfl fun j' _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul, row, col, mul_comm]
  have hmem : (fun i => L₂ (row c i) j) ∈ C₁ := by
    rw [hz]
    exact C₁.sum_mem fun j' _ => C₁.smul_mem _ (hc.2 j')
  have : col (extend L₁ L₂ c) j = L₁ (fun i => L₂ (row c i) j) := rfl
  rw [this, hL₁ _ hmem]
  exact hmem

/-- The rows of the extension of a `C₂`-row word lie in `C₂`. -/
theorem extend_mem_productCode_right [Finite ι₁] {C₂ : LinearCode K ι₂}
    (L₁ : (ι₁ → K) →ₗ[K] (ι₁ → K)) {L₂ : (ι₂ → K) →ₗ[K] (ι₂ → K)} (hL₂ : ∀ c ∈ C₂, L₂ c = c)
    {r : ι₁ × ι₂ → K} (hr : r ∈ productCode ⊤ C₂) : extend L₁ L₂ r ∈ productCode ⊤ C₂ := by
  classical
  cases nonempty_fintype ι₁
  refine ⟨fun i => ?_, fun _ => Submodule.mem_top⟩
  have hrow : row (extend L₁ L₂ r) i = ∑ i', L₁ (Pi.single i' 1) i • row r i' := by
    funext j
    have h1 : (fun i' => L₂ (row r i') j) = col r j := by
      funext i'
      rw [hL₂ _ (hr.1 i')]
      rfl
    have : row (extend L₁ L₂ r) i j = L₁ (fun i' => L₂ (row r i') j) i := rfl
    rw [this, h1, linearMap_apply_eq_sum, Finset.sum_apply]
    refine sum_congr rfl fun i' _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul, row, col, mul_comm]
  rw [hrow]
  exact C₂.sum_mem fun i' _ => C₂.smul_mem _ (hr.1 i')

/-- **The extension stays in the dual tensor code** (Kalachev–Panteleev, Lemma 9). -/
theorem extend_mem_dualTensor [Finite ι₁] [Finite ι₂] {C₁ : LinearCode K ι₁} {C₂ : LinearCode K ι₂}
    {L₁ : (ι₁ → K) →ₗ[K] (ι₁ → K)} {L₂ : (ι₂ → K) →ₗ[K] (ι₂ → K)}
    (hL₁ : ∀ c ∈ C₁, L₁ c = c) (hL₂ : ∀ c ∈ C₂, L₂ c = c) {x : ι₁ × ι₂ → K}
    (hx : x ∈ dualTensor C₁ C₂) : extend L₁ L₂ x ∈ dualTensor C₁ C₂ := by
  obtain ⟨c, hc, r, hr, rfl⟩ := Submodule.mem_sup.1 hx
  rw [extend_add]
  exact Submodule.add_mem_sup (extend_mem_productCode_left hL₁ L₂ hc)
    (extend_mem_productCode_right L₁ hL₂ hr)

variable {A : Finset ι₁} {B : Finset ι₂} {L₁ : (ι₁ → K) →ₗ[K] (ι₁ → K)}
  {L₂ : (ι₂ → K) →ₗ[K] (ι₂ → K)}

theorem row_extend_of_mem (hL₁ : ∀ y, ∀ i ∈ A, L₁ y i = y i) (x : ι₁ × ι₂ → K) {a : ι₁}
    (ha : a ∈ A) : row (extend L₁ L₂ x) a = L₂ (row x a) := by
  funext j
  exact hL₁ _ a ha

theorem col_extend_of_mem (hL₂ : ∀ y, ∀ j ∈ B, L₂ y j = y j) (x : ι₁ × ι₂ → K) {b : ι₂}
    (hb : b ∈ B) : col (extend L₁ L₂ x) b = L₁ (col x b) := by
  have : (fun i => L₂ (row x i) b) = col x b := by
    funext i
    exact hL₂ _ b hb
  funext i
  change L₁ (fun i' => L₂ (row x i') b) i = L₁ (col x b) i
  rw [this]

theorem extend_apply_of_mem (hL₁ : ∀ y, ∀ i ∈ A, L₁ y i = y i)
    (hL₂ : ∀ y, ∀ j ∈ B, L₂ y j = y j) (x : ι₁ × ι₂ → K) {a : ι₁} {b : ι₂} (ha : a ∈ A)
    (hb : b ∈ B) : extend L₁ L₂ x (a, b) = x (a, b) := by
  have := congrFun (row_extend_of_mem (L₂ := L₂) hL₁ x ha) b
  simp only [row] at this
  rw [this]
  exact hL₂ _ b hb

/-- The column space of the extension is spanned by the lifted columns in `B`. -/
theorem colSpace_extend [DecidableEq K] [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₂]
    (hL₂ : ∀ y, ∀ j ∈ B, L₂ y j = y j) (hL₂' : ∀ y, L₂ (mask B y) = L₂ y)
    (x : ι₁ × ι₂ → K) :
    colSpace (extend L₁ L₂ x) = Submodule.span K ((B.image fun b => L₁ (col x b) : Finset _) :
      Set (ι₁ → K)) := by
  refine le_antisymm ?_ ?_
  · rw [colSpace_eq_span, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    have h : col (extend L₁ L₂ x) j =
        ∑ j', L₂ (Pi.single j' 1) j • (if j' ∈ B then L₁ (col x j') else 0) := by
      have hz : (fun i => L₂ (row x i) j) =
          ∑ j', L₂ (Pi.single j' 1) j • (if j' ∈ B then col x j' else 0) := by
        funext i
        rw [lift_apply_eq_sum hL₂', Finset.sum_apply]
        refine sum_congr rfl fun j' _ => ?_
        by_cases hj : j' ∈ B <;> simp [hj, row, col, mul_comm]
      have : col (extend L₁ L₂ x) j = L₁ (fun i => L₂ (row x i) j) := rfl
      rw [this, hz, map_sum]
      refine sum_congr rfl fun j' _ => ?_
      by_cases hj : j' ∈ B <;> simp [hj]
    rw [SetLike.mem_coe, h]
    refine Submodule.sum_mem _ fun j' _ => Submodule.smul_mem _ _ ?_
    split_ifs with hj
    · exact Submodule.subset_span (by simp only [coe_image]; exact ⟨j', hj, rfl⟩)
    · exact Submodule.zero_mem _
  · rw [Submodule.span_le]
    intro y hy
    simp only [coe_image, Set.mem_image, mem_coe] at hy
    obtain ⟨b, hb, rfl⟩ := hy
    rw [← col_extend_of_mem hL₂ x hb]
    exact col_mem_colSpace _ _

/-- The row space of the extension is spanned by the lifted rows in `A`. -/
theorem rowSpace_extend [DecidableEq K] [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁]
    (hL₁ : ∀ y, ∀ i ∈ A, L₁ y i = y i) (hL₁' : ∀ y, L₁ (mask A y) = L₁ y)
    (x : ι₁ × ι₂ → K) :
    rowSpace (extend L₁ L₂ x) = Submodule.span K ((A.image fun a => L₂ (row x a) : Finset _) :
      Set (ι₂ → K)) := by
  refine le_antisymm ?_ ?_
  · rw [rowSpace_eq_span, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have h : row (extend L₁ L₂ x) i =
        ∑ i', L₁ (Pi.single i' 1) i • (if i' ∈ A then L₂ (row x i') else 0) := by
      funext j
      have : row (extend L₁ L₂ x) i j = L₁ (fun i' => L₂ (row x i') j) i := rfl
      rw [this, lift_apply_eq_sum hL₁', Finset.sum_apply]
      refine sum_congr rfl fun i' _ => ?_
      by_cases hi : i' ∈ A <;> simp [hi, mul_comm]
    rw [SetLike.mem_coe, h]
    refine Submodule.sum_mem _ fun i' _ => Submodule.smul_mem _ _ ?_
    split_ifs with hi
    · exact Submodule.subset_span (by simp only [coe_image]; exact ⟨i', hi, rfl⟩)
    · exact Submodule.zero_mem _
  · rw [Submodule.span_le]
    intro y hy
    simp only [coe_image, Set.mem_image, mem_coe] at hy
    obtain ⟨a, ha, rfl⟩ := hy
    rw [← row_extend_of_mem hL₁ x ha]
    exact row_mem_rowSpace _ _

theorem finrank_colSpace_extend_le [Finite ι₁] [Fintype ι₂] [DecidableEq ι₂]
    (hL₂ : ∀ y, ∀ j ∈ B, L₂ y j = y j)
    (hL₂' : ∀ y, L₂ (mask B y) = L₂ y) (x : ι₁ × ι₂ → K) :
    finrank K (colSpace (extend L₁ L₂ x)) ≤ finrank K (colSpace x) := by
  classical
  cases nonempty_fintype ι₁
  rw [colSpace_extend hL₂ hL₂']
  have hle : Submodule.span K ((B.image fun b => L₁ (col x b) : Finset _) : Set (ι₁ → K)) ≤
      (colSpace x).map L₁ := by
    rw [Submodule.span_le]
    intro y hy
    simp only [coe_image, Set.mem_image, mem_coe] at hy
    obtain ⟨b, -, rfl⟩ := hy
    exact ⟨col x b, col_mem_colSpace x b, rfl⟩
  exact (Submodule.finrank_mono hle).trans (Submodule.finrank_map_le _ _)

theorem finrank_rowSpace_extend_le [Fintype ι₁] [DecidableEq ι₁] [Finite ι₂]
    (hL₁ : ∀ y, ∀ i ∈ A, L₁ y i = y i)
    (hL₁' : ∀ y, L₁ (mask A y) = L₁ y) (x : ι₁ × ι₂ → K) :
    finrank K (rowSpace (extend L₁ L₂ x)) ≤ finrank K (rowSpace x) := by
  classical
  cases nonempty_fintype ι₂
  rw [rowSpace_extend hL₁ hL₁']
  have hle : Submodule.span K ((A.image fun a => L₂ (row x a) : Finset _) : Set (ι₂ → K)) ≤
      (rowSpace x).map L₂ := by
    rw [Submodule.span_le]
    intro y hy
    simp only [coe_image, Set.mem_image, mem_coe] at hy
    obtain ⟨a, -, rfl⟩ := hy
    exact ⟨row x a, row_mem_rowSpace x a, rfl⟩
  exact (Submodule.finrank_mono hle).trans (Submodule.finrank_map_le _ _)

end Extend

variable [DecidableEq K]

/-! ### Sparse genericity and the zero rectangle -/

/-- **Sparse genericity** (Kalachev–Panteleev, property `(∗)`). Every nonzero space of dimension
at most `t` spanned by words of weight at most `a` meets `U` in less than half its dimension. -/
def IsSparseGeneric [Fintype ι] (U : LinearCode K ι) (a t : ℕ) : Prop :=
  ∀ S : Finset (ι → K), (∀ v ∈ S, hammingNorm v ≤ a) →
    Submodule.span K (S : Set (ι → K)) ≠ ⊥ → finrank K (Submodule.span K (S : Set (ι → K))) ≤ t →
      2 * finrank K (Submodule.span K (S : Set (ι → K)) ⊓ U : LinearCode K ι) <
        finrank K (Submodule.span K (S : Set (ι → K)))

/-- A sparse-generic code has distance above `a`. -/
theorem IsSparseGeneric.dist [Fintype ι] {U : LinearCode K ι} {a t : ℕ}
    (h : IsSparseGeneric U a t) (ht : 1 ≤ t) : ∀ v ∈ U, v ≠ 0 → a < hammingNorm v := by
  intro v hv hv0
  by_contra hle
  have hspan : Submodule.span K (({v} : Finset (ι → K)) : Set (ι → K)) = K ∙ v := by simp
  have h1 : finrank K (K ∙ v) = 1 := finrank_span_singleton hv0
  have hne : (K ∙ v) ≠ ⊥ := by simpa using hv0
  have hinf : ((K ∙ v) ⊓ U : LinearCode K ι) = K ∙ v :=
    inf_eq_left.2 ((Submodule.span_singleton_le_iff_mem _ _).2 hv)
  have := h {v} (by simp only [mem_singleton, forall_eq]; omega) (by rwa [hspan])
    (by rw [hspan, h1]; exact ht)
  rw [hspan, hinf, h1] at this
  omega

variable [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂]

/-- **Zero rectangle** (Kalachev–Panteleev, Lemma 10). Let `C₁, C₂` be `(a, t)`-sparse-generic
and let `x ∈ C₁ ⊞ C₂` have column and row spaces of dimension at most `t`. Let `A`, `B` carry
information sets of `C₁`, `C₂`, with the columns of `x` in `B` having at most `a - |Aᶜ|` nonzero
entries in `A`, and the rows in `A` at most `a - |Bᶜ|` nonzero entries in `B`. Then `x` vanishes
on `A × B`. -/
theorem vanish_of_sparseGeneric {C₁ : LinearCode K ι₁} {C₂ : LinearCode K ι₂} {a t : ℕ}
    (h₁ : IsSparseGeneric C₁ a t) (h₂ : IsSparseGeneric C₂ a t) {x : ι₁ × ι₂ → K}
    (hx : x ∈ dualTensor C₁ C₂) (hX : finrank K (colSpace x) ≤ t)
    (hY : finrank K (rowSpace x) ≤ t) {A : Finset ι₁} {B : Finset ι₂}
    (hA : C₁ ⊓ supp ((Aᶜ : Finset ι₁) : Set ι₁) = ⊥)
    (hB : C₂ ⊓ supp ((Bᶜ : Finset ι₂) : Set ι₂) = ⊥)
    (hcol : ∀ j ∈ B, #{i ∈ A | x (i, j) ≠ 0} + Aᶜ.card ≤ a)
    (hrow : ∀ i ∈ A, #{j ∈ B | x (i, j) ≠ 0} + Bᶜ.card ≤ a) :
    ∀ i ∈ A, ∀ j ∈ B, x (i, j) = 0 := by
  obtain ⟨L₁, hL₁, hC₁, hL₁'⟩ := exists_restrictLift hA
  obtain ⟨L₂, hL₂, hC₂, hL₂'⟩ := exists_restrictLift hB
  by_contra hne
  simp only [not_forall] at hne
  obtain ⟨i₀, hi₀, j₀, hj₀, hx₀⟩ := hne
  set x' := extend L₁ L₂ x
  have hx' : x' ∈ dualTensor C₁ C₂ := extend_mem_dualTensor hC₁ hC₂ hx
  have hx'0 : x' ≠ 0 := by
    intro h
    apply hx₀
    rw [← extend_apply_of_mem hL₁ hL₂ x hi₀ hj₀]
    exact congrFun h (i₀, j₀)
  have hXne : colSpace x' ≠ ⊥ := fun h => hx'0 ((colSpace_eq_bot_iff x').1 h)
  have hYne : rowSpace x' ≠ ⊥ := fun h => hx'0 ((rowSpace_eq_bot_iff x').1 h)
  have hcolS := colSpace_extend (L₁ := L₁) hL₂ hL₂' x
  have hrowS := rowSpace_extend (L₂ := L₂) hL₁ hL₁' x
  have g₁ := h₁ (B.image fun b => L₁ (col x b))
    (by
      intro v hv
      simp only [mem_image] at hv
      obtain ⟨b, hb, rfl⟩ := hv
      exact (hammingNorm_lift_le hL₁ _).trans (hcol b hb))
    (by rw [← hcolS]; exact hXne)
    (by rw [← hcolS]; exact (finrank_colSpace_extend_le hL₂ hL₂' x).trans hX)
  have g₂ := h₂ (A.image fun a => L₂ (row x a))
    (by
      intro v hv
      simp only [mem_image] at hv
      obtain ⟨i, hi, rfl⟩ := hv
      exact (hammingNorm_lift_le hL₂ _).trans (hrow i hi))
    (by rw [← hrowS]; exact hYne)
    (by rw [← hrowS]; exact (finrank_rowSpace_extend_le hL₁ hL₁' x).trans hY)
  rw [← hcolS] at g₁
  rw [← hrowS] at g₂
  exact not_generic hx' g₁ g₂

omit [DecidableEq K] [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂] in
/-- At most `(∑ f) / (b + 1)` indices have `f i > b`. -/
theorem card_lt_mul_le {α : Type*} [Fintype α] (f : α → ℕ) (b : ℕ) :
    #{i | b < f i} * (b + 1) ≤ ∑ i, f i := by
  calc #{i | b < f i} * (b + 1) = ∑ _i ∈ ({i | b < f i} : Finset α), (b + 1) := by
        rw [sum_const, smul_eq_mul]
    _ ≤ ∑ i ∈ ({i | b < f i} : Finset α), f i := by
        refine sum_le_sum fun i hi => ?_
        simp only [mem_filter, mem_univ, true_and] at hi
        exact hi
    _ ≤ ∑ i, f i := sum_le_sum_of_subset (subset_univ _)

omit [DecidableEq ι₁] [DecidableEq ι₂] in
/-- **Product expansion from sparse genericity** (Kalachev–Panteleev, Theorem 1, deterministic
part). Let `C₁, C₂` be `(a, t)`-sparse-generic and let every word of `C₁ ⊞ C₂` of weight at most
`w ≤ b (b + 1)` have column and row spaces of dimension at most `t`, where `2 b ≤ a`. Then the
pair is `ρ`-product-expanding whenever `ρ (n₁ + n₂) ≤ b + 1` and `ρ · 2 n₁ n₂ ≤ w + 1`. -/
theorem isProductExpanding_of_sparseGeneric {C₁ : LinearCode K ι₁} {C₂ : LinearCode K ι₂}
    {a b t w : ℕ} (h₁ : IsSparseGeneric C₁ a t) (h₂ : IsSparseGeneric C₂ a t) (ht : 1 ≤ t)
    (hb : 2 * b ≤ a) (hw : w ≤ b * (b + 1))
    (hrank : ∀ x ∈ dualTensor C₁ C₂, hammingNorm x ≤ w →
      finrank K (colSpace x) ≤ t ∧ finrank K (rowSpace x) ≤ t)
    {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hρ₁ : ρ * (Fintype.card ι₁ + Fintype.card ι₂) ≤ b + 1)
    (hρ₂ : ρ * (2 * Fintype.card ι₁ * Fintype.card ι₂) ≤ w + 1) :
    IsProductExpanding C₁ C₂ ρ := by
  classical
  intro x hx
  set n₁ := Fintype.card ι₁
  set n₂ := Fintype.card ι₂
  by_cases hxw : hammingNorm x ≤ w
  · obtain ⟨hX, hY⟩ := hrank x hx hxw
    set A : Finset ι₁ := {i | hammingNorm (row x i) ≤ b}
    set B : Finset ι₂ := {j | hammingNorm (col x j) ≤ b}
    have hAc : Aᶜ.card * (b + 1) ≤ hammingNorm x := by
      have : Aᶜ = ({i | b < hammingNorm (row x i)} : Finset ι₁) := by
        ext i; simp [A]
      rw [this, hammingNorm_eq_sum_rows]
      exact card_lt_mul_le _ b
    have hBc : Bᶜ.card * (b + 1) ≤ hammingNorm x := by
      have : Bᶜ = ({j | b < hammingNorm (col x j)} : Finset ι₂) := by
        ext j; simp [B]
      rw [this, hammingNorm_eq_sum_cols]
      exact card_lt_mul_le _ b
    have hAb : Aᶜ.card ≤ b := by
      by_contra h
      have : (b + 1) * (b + 1) ≤ Aᶜ.card * (b + 1) := Nat.mul_le_mul_right _ (by omega)
      nlinarith
    have hBb : Bᶜ.card ≤ b := by
      by_contra h
      have : (b + 1) * (b + 1) ≤ Bᶜ.card * (b + 1) := Nat.mul_le_mul_right _ (by omega)
      nlinarith
    have hd₁ : ∀ v ∈ C₁, v ≠ 0 → a + 1 ≤ hammingNorm v := fun v hv hv0 => h₁.dist ht v hv hv0
    have hd₂ : ∀ v ∈ C₂, v ≠ 0 → a + 1 ≤ hammingNorm v := fun v hv hv0 => h₂.dist ht v hv hv0
    have hA := inf_supp_eq_bot hd₁ (R := Aᶜ) (by omega)
    have hB := inf_supp_eq_bot hd₂ (R := Bᶜ) (by omega)
    have hvan := vanish_of_sparseGeneric h₁ h₂ hx hX hY hA hB
      (fun j hj => by
        have h1 : #{i ∈ A | x (i, j) ≠ 0} ≤ hammingNorm (col x j) :=
          card_le_card fun i hi => by simp only [mem_filter] at hi ⊢; exact ⟨mem_univ _, hi.2⟩
        have h2 : hammingNorm (col x j) ≤ b := (mem_filter.1 hj).2
        omega)
      (fun i hi => by
        have h1 : #{j ∈ B | x (i, j) ≠ 0} ≤ hammingNorm (row x i) :=
          card_le_card fun j hj => by simp only [mem_filter] at hj ⊢; exact ⟨mem_univ _, hj.2⟩
        have h2 : hammingNorm (row x i) ≤ b := (mem_filter.1 hi).2
        omega)
    obtain ⟨c, hc, r, hr, hsplit, hcS, hrR⟩ := exists_split_of_vanish hA hB hx
      (fun i j hi hj => hvan i (by simpa using hi) j (by simpa using hj))
    refine ⟨c, hc, r, hr, hsplit, ?_⟩
    have hcs : ((colSupp c).card : ℝ) ≤ Bᶜ.card :=
      Nat.cast_le.2 (card_le_card (colSupp_subset_of_vanish hcS))
    have hrs : ((rowSupp r).card : ℝ) ≤ Aᶜ.card :=
      Nat.cast_le.2 (card_le_card (rowSupp_subset_of_vanish hrR))
    have hAc' : (Aᶜ.card : ℝ) * (b + 1) ≤ hammingNorm x := by exact_mod_cast hAc
    have hBc' : (Bᶜ.card : ℝ) * (b + 1) ≤ hammingNorm x := by exact_mod_cast hBc
    have hb0 : (0 : ℝ) < b + 1 := by positivity
    have hx0 : (0 : ℝ) ≤ hammingNorm x := Nat.cast_nonneg _
    have hn₁ : (0 : ℝ) ≤ n₁ := Nat.cast_nonneg _
    have hn₂ : (0 : ℝ) ≤ n₂ := Nat.cast_nonneg _
    have key : ρ * (n₁ * (colSupp c).card + n₂ * (rowSupp r).card) * (b + 1) ≤
        hammingNorm x * (b + 1) := by
      calc ρ * (n₁ * (colSupp c).card + n₂ * (rowSupp r).card) * (b + 1)
          ≤ ρ * (n₁ * (Bᶜ.card * (b + 1)) + n₂ * (Aᶜ.card * (b + 1))) := by
            have : ρ * (n₁ * (colSupp c).card + n₂ * (rowSupp r).card) * (b + 1) =
                ρ * (n₁ * ((colSupp c).card * (b + 1)) + n₂ * ((rowSupp r).card * (b + 1))) := by
              ring
            rw [this]
            gcongr
        _ ≤ ρ * (n₁ * hammingNorm x + n₂ * hammingNorm x) := by gcongr
        _ = ρ * (n₁ + n₂) * hammingNorm x := by ring
        _ ≤ (b + 1) * hammingNorm x := mul_le_mul_of_nonneg_right hρ₁ hx0
        _ = hammingNorm x * (b + 1) := by ring
    exact le_of_mul_le_mul_right key hb0
  · obtain ⟨c, hc, r, hr, hsplit⟩ := exists_split_dualTensor hx
    refine ⟨c, hc, r, hr, hsplit, ?_⟩
    have hcs : ((colSupp c).card : ℝ) ≤ n₂ := by exact_mod_cast card_le_univ _
    have hrs : ((rowSupp r).card : ℝ) ≤ n₁ := by exact_mod_cast card_le_univ _
    have hxw' : (w : ℝ) + 1 ≤ hammingNorm x := by
      have : w + 1 ≤ hammingNorm x := by omega
      exact_mod_cast this
    calc ρ * (n₁ * (colSupp c).card + n₂ * (rowSupp r).card)
        ≤ ρ * (n₁ * n₂ + n₂ * n₁) := by gcongr
      _ = ρ * (2 * n₁ * n₂) := by ring
      _ ≤ w + 1 := hρ₂
      _ ≤ hammingNorm x := hxw'

end LinearCode
