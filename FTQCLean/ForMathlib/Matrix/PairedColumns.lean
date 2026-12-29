/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Matrix.CauchyBinet
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.CharP.Two

/-!
# Selecting whole pairs of columns over a field of characteristic two

Suppose the Gram matrix of the rows, with respect to a permutation
pairing of the coordinates, is nonsingular. In Cauchy–Binet the
summands for two subsets related by the pairing are transposes of
each other before taking determinants. Paired summands cancel, so
there is a nonsingular restriction to a union of whole orbits.
-/

open Finset Module

namespace Matrix

variable {m n K : Type*} [Fintype m] [DecidableEq m] [Fintype n] [Field K]
    {A : Matrix m n K} {B : Matrix n m K} {s : Finset n}

private theorem mulVec_eq_zero_on (hs : #s = Fintype.card m) (hd : (mulOn A B s).det ≠ 0)
    {v : n → K} (hv : ∀ i ∉ s, v i = 0) (he : A *ᵥ v = 0) : v = 0 := by
  let C := A.submatrix id (Subtype.val : s → n)
  let D := B.submatrix (Subtype.val : s → n) id
  have hm : mulOn A B s = C * D := by
    ext i j
    exact sum_subtype s (fun _ => Iff.rfl) (fun k => A i k * B k j)
  have hsur : Function.Surjective C.mulVecLin := by
    have hu := (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hd)
    intro w
    obtain ⟨u, hu⟩ := Matrix.mulVec_surjective_iff_isUnit.2 hu w
    exact ⟨D *ᵥ u, by rwa [mulVecLin_apply, mulVec_mulVec, ← hm]⟩
  have hinj : Function.Injective C.mulVecLin :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
      rw [finrank_fintype_fun_eq_card, Fintype.card_coe, hs, finrank_fintype_fun_eq_card])).2 hsur
  have hz : (fun i : s => v i) = 0 := by
    apply hinj
    rw [map_zero, ← he]
    funext i
    refine (sum_subtype s (fun _ => Iff.rfl) (fun k => A i k * v k)).symm.trans ?_
    exact sum_subset (subset_univ _) fun j _ hj => by rw [hv j hj, mul_zero]
  funext i
  by_cases hi : i ∈ s
  · exact congrFun hz ⟨i, hi⟩
  · exact hv i hi

/-- An involution-compatible full-rank minor. The coordinates selected
are closed under `σ`, and support no nonzero kernel vector. -/
theorem exists_invariant_columns [CharP K 2] (σ : n → n) (hσ : Function.Involutive σ)
    (hb : ∀ a i, B a i = A i (σ a)) (hd : (A * B).det ≠ 0) :
    ∃ s : Finset n, #s = Fintype.card m ∧ (∀ a ∈ s, σ a ∈ s) ∧
      ∀ v : n → K, (∀ i ∉ s, v i = 0) → A *ᵥ v = 0 → v = 0 := by
  classical
  have ht (s : Finset n) : mulOn A B (s.image σ) = (mulOn A B s)ᵀ := by
    ext i j
    simp only [mulOn, of_apply, transpose_apply, sum_image hσ.injective.injOn, hb]
    exact sum_congr rfl fun i _ => by rw [hσ i, mul_comm]
  by_contra! h
  apply hd
  rw [det_mul_eq_sum_mulOn]
  refine sum_involution (fun s _ => s.image σ) (fun s _ => ?_)
    (fun s hs hn he => ?_) (fun s hs => ?_) (fun s _ => ?_)
  · rw [ht, det_transpose, CharTwo.add_self_eq_zero]
  · have hc := (mem_powersetCard.1 hs).2
    obtain ⟨_, hv, ha, hn'⟩ := h s hc (fun a ha => he ▸ mem_image_of_mem σ ha)
    exact hn' (mulVec_eq_zero_on hc hn hv ha)
  · exact mem_powersetCard.2 ⟨subset_univ _, (card_image_of_injective _ hσ.injective).trans
      (mem_powersetCard.1 hs).2⟩
  · rw [image_image, hσ.comp_self, image_id]

end Matrix
