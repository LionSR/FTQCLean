/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.TensorCodes.ProductCodes
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Short generators from information sets

A systematic basis of an `[n,k]` linear code has row weight at most
`n-k+1`. Tensor two systematic bases to get a basis of a product code
with the product of the two row bounds, useful when one factor has
high rate.
-/

open Finset Module

namespace LinearCode

variable {K ι A B : Type*} [Field K] [Fintype ι] [Fintype A] [Fintype B]

/-- **Information set.** Choose `k` coordinates giving an isomorphism
from the code onto the full space of messages. -/
theorem exists_informationSet {ι : Type*} [Finite ι] (C : LinearCode K ι) :
    ∃ p : Fin (finrank K C) ↪ ι, ∃ e : C ≃ₗ[K] (Fin (finrank K C) → K),
      ∀ x i, e x i = (x : ι → K) (p i) := by
  classical
  let a (i : ι) : Dual K C := (LinearMap.proj i).comp C.subtype
  obtain ⟨s, hs, hspan, hi⟩ := exists_linearIndependent K (Set.range a)
  let : Fintype s := ((Set.finite_range a).subset hs).fintype
  choose p hp using fun i : s => hs i.property
  have hinj : Function.Injective p := by
    intro i j h
    exact Subtype.ext ((hp i).symm.trans ((congrArg a h).trans (hp j)))
  let f : C →ₗ[K] (s → K) := LinearMap.pi fun i => a (p i)
  have hf : Function.Injective f := by
    intro x y h
    have he : ∀ φ ∈ Submodule.span K s, φ x = φ y := by
      intro φ hφ
      induction hφ using Submodule.span_induction with
      | mem φ hφ =>
        have hw : a (p ⟨φ, hφ⟩) x = a (p ⟨φ, hφ⟩) y := congrFun h ⟨φ, hφ⟩
        rwa [hp] at hw
      | zero => rfl
      | add _ _ _ _ h₁ h₂ => simp only [LinearMap.add_apply, h₁, h₂]
      | smul _ _ _ h₁ => simp only [LinearMap.smul_apply, h₁]
    rw [hspan] at he
    exact Subtype.ext (funext fun i => he (a i) (Submodule.subset_span ⟨i, rfl⟩))
  have hcard : Fintype.card s = finrank K C := by
    refine le_antisymm (hi.fintype_card_le_finrank.trans_eq Subspace.dual_finrank_eq) ?_
    simpa using LinearMap.finrank_le_finrank_of_injective hf
  let r := (Fintype.equivFinOfCardEq hcard).symm
  let e := LinearEquiv.ofInjectiveOfFinrankEq f hf (by simp [hcard])
  exact ⟨⟨p ∘ r, hinj.comp r.injective⟩, e.trans (LinearEquiv.funCongrLeft K K r), fun _ _ => rfl⟩

variable [DecidableEq K]

/-- **Systematic basis**, with a weight bound and explicit pivot positions. -/
theorem exists_systematic (C : LinearCode K ι) :
    ∃ (b : Basis (Fin (finrank K C)) K C) (p : Fin (finrank K C) ↪ ι),
      (∀ i j, (b i : ι → K) (p j) = if i = j then 1 else 0) ∧
      ∀ i, hammingNorm (b i : ι → K) ≤ Fintype.card ι - finrank K C + 1 := by
  classical
  obtain ⟨p, e, he⟩ := exists_informationSet C
  let b := (Pi.basisFun K (Fin (finrank K C))).map e.symm
  have hb (i j) : (b i : ι → K) (p j) = if i = j then 1 else 0 := by
    rw [← he]
    simp [b, Pi.single_apply, eq_comm]
  refine ⟨b, p, hb, fun i => ?_⟩
  let S := univ.filter fun j => (b i : ι → K) j ≠ 0
  have hd : Disjoint S ((univ.erase i).map p) := by
    refine disjoint_left.mpr ?_
    intro j hj hj'
    obtain ⟨k, hk, rfl⟩ := mem_map.mp hj'
    exact (mem_filter.mp hj).2 ((hb _ _).trans (ite_eq_right (ne_of_mem_erase hk).symm))
  have hu := card_le_univ (S ∪ (univ.erase i).map p)
  rw [card_union_of_disjoint hd, card_map, card_erase_of_mem (mem_univ _), card_univ,
    Fintype.card_fin] at hu
  change S.card ≤ _
  omega

/-- **Product generators.** This bound exploits the individual
codimensions even when the product itself has low rate. -/
theorem exists_short_product_basis (C : LinearCode K A) (D : LinearCode K B) :
    ∃ b : Basis (Fin (finrank K (productCode C D))) K (productCode C D),
      ∀ i, hammingNorm (b i : A × B → K) ≤
        (Fintype.card A - finrank K C + 1) * (Fintype.card B - finrank K D + 1) := by
  classical
  obtain ⟨u, p, hu, hw⟩ := exists_systematic C
  obtain ⟨v, q, hv, hz⟩ := exists_systematic D
  let I := Fin (finrank K C) × Fin (finrank K D)
  let a (i : I) : productCode C D :=
    ⟨tensor (u i.1 : A → K) (v i.2 : B → K),
      tensor_mem_productCode (u i.1).property (v i.2).property⟩
  have he (i j : I) :
      (a i : A × B → K) (p j.1, q j.2) = if i = j then 1 else 0 := by
    rcases i with ⟨i,k⟩
    rcases j with ⟨j,l⟩
    by_cases h : i = j <;> by_cases h' : k = l <;> simp [I, a, tensor, hu, hv, h, h']
  have hi : LinearIndependent K a := by
    refine Fintype.linearIndependent_iff.mpr fun f hf j => ?_
    have h := congrArg (fun w : productCode C D => (w : A × B → K) (p j.1, q j.2)) hf
    simpa [Submodule.coe_sum, sum_apply, he] using h
  have hc : Fintype.card I = finrank K (productCode C D) := by
    simp [I, finrank_productCode]
  let b := basisOfLinearIndependentOfCardEqFinrank' a hi hc
  let r := Fintype.equivFinOfCardEq hc
  refine ⟨b.reindex r, fun i => ?_⟩
  rw [Basis.reindex_apply]
  rw [show b (r.symm i) = a (r.symm i) by
    simp only [b, coe_basisOfLinearIndependentOfCardEqFinrank']]
  simp only [a]
  rw [hammingNorm_tensor]
  exact Nat.mul_le_mul (hw _) (hz _)

end LinearCode
