/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.LinearAlgebra.InertiaBound

/-!
# Sylvester's law of inertia

Let `T` be self-adjoint on an `n`-dimensional inner product space, and let `n₊`, `n₋` count
its positive and negative eigenvalues.

* `finrank_le_card_pos`: every subspace on which the form `re ⟪T x, x⟫` is positive definite
  has dimension at most `n₊`.  The span of the positive eigenvectors attains this
  (`finrank_posSpan`, `re_inner_pos`), so `n₊` is the maximal dimension of a positive definite
  subspace.  `finrank_le_card_neg` is the negative analogue.
* `sylvester` (**Sylvester's law of inertia**): if `T'` is congruent to `T`, i.e.
  `re ⟪T' x, x⟫ = re ⟪T (A x), A x⟫` for an invertible `A` (as for `T' = A* T A`), then `T`
  and `T'` have the same numbers of positive and negative eigenvalues.
-/

open RCLike Module Finset CourantFischer InertiaBound

namespace SylvesterInertia

variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] {n : ℕ} (hn : finrank 𝕜 E = n) {T : E →ₗ[𝕜] E} (hT : T.IsSymmetric)

lemma re_inner_nonpos {x : E}
    (hx : x ∈ eigenspan hn hT (univ.filter fun j => hT.eigenvalues hn j ≤ 0)) :
    re (inner 𝕜 (T x) x) ≤ 0 := by
  rw [re_inner_eq hn hT]
  refine sum_nonpos fun i _ => ?_
  by_cases hi : i ∈ univ.filter fun j => hT.eigenvalues hn j ≤ 0
  · exact mul_nonpos_of_nonpos_of_nonneg (mem_filter.1 hi).2 (by positivity)
  · rw [coord_eq_zero_of_mem hn hT hx hi]; simp

lemma re_inner_nonneg {x : E}
    (hx : x ∈ eigenspan hn hT (univ.filter fun j => 0 ≤ hT.eigenvalues hn j)) :
    0 ≤ re (inner 𝕜 (T x) x) := by
  rw [re_inner_eq hn hT]
  refine sum_nonneg fun i _ => ?_
  by_cases hi : i ∈ univ.filter fun j => 0 ≤ hT.eigenvalues hn j
  · exact mul_nonneg (mem_filter.1 hi).2 (by positivity)
  · rw [coord_eq_zero_of_mem hn hT hx hi]; simp

/-- A positive definite subspace has dimension at most `n₊`. -/
theorem finrank_le_card_pos (V : Submodule 𝕜 E)
    (hV : ∀ x ∈ V, x ≠ 0 → 0 < re (inner 𝕜 (T x) x)) :
    finrank 𝕜 V ≤ #(univ.filter fun j => 0 < hT.eigenvalues hn j) := by
  by_contra h
  push Not at h
  have hc := card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
    (fun j => 0 < hT.eigenvalues hn j)
  simp only [not_lt, card_univ, Fintype.card_fin] at hc
  obtain ⟨x, hxV, hxW, hx0⟩ := exists_mem_inf_ne_zero hn V
    (eigenspan hn hT (univ.filter fun j => hT.eigenvalues hn j ≤ 0))
    (by rw [finrank_span]; omega)
  exact absurd (hV x hxV hx0) (not_lt.2 (re_inner_nonpos hn hT hxW))

/-- A negative definite subspace has dimension at most `n₋`. -/
theorem finrank_le_card_neg (V : Submodule 𝕜 E)
    (hV : ∀ x ∈ V, x ≠ 0 → re (inner 𝕜 (T x) x) < 0) :
    finrank 𝕜 V ≤ #(univ.filter fun j => hT.eigenvalues hn j < 0) := by
  by_contra h
  push Not at h
  have hc := card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
    (fun j => hT.eigenvalues hn j < 0)
  simp only [not_lt, card_univ, Fintype.card_fin] at hc
  obtain ⟨x, hxV, hxW, hx0⟩ := exists_mem_inf_ne_zero hn V
    (eigenspan hn hT (univ.filter fun j => 0 ≤ hT.eigenvalues hn j))
    (by rw [finrank_span]; omega)
  exact absurd (hV x hxV hx0) (not_lt.2 (re_inner_nonneg hn hT hxW))

/-- The positive eigenvectors span a positive definite subspace of dimension `n₊`. -/
theorem finrank_posSpan :
    finrank 𝕜 (eigenspan hn hT (univ.filter fun j => 0 < hT.eigenvalues hn j)) =
      #(univ.filter fun j => 0 < hT.eigenvalues hn j) :=
  finrank_span hn hT _

variable {T' : E →ₗ[𝕜] E} (hT' : T'.IsSymmetric)

/-- One half of Sylvester's law: `n₊(T') ≤ n₊(T)`. -/
lemma card_pos_le (A : E ≃ₗ[𝕜] E)
    (hA : ∀ x, re (inner 𝕜 (T' x) x) = re (inner 𝕜 (T (A x)) (A x))) :
    #(univ.filter fun j => 0 < hT'.eigenvalues hn j) ≤
      #(univ.filter fun j => 0 < hT.eigenvalues hn j) := by
  set P := eigenspan hn hT' (univ.filter fun j => 0 < hT'.eigenvalues hn j)
  rw [← finrank_posSpan hn hT', ← LinearEquiv.finrank_map_eq A P]
  refine finrank_le_card_pos hn hT _ fun x hx hx0 => ?_
  obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.1 hx
  have hy0 : y ≠ 0 := fun h => hx0 (by simp [h])
  rw [LinearEquiv.coe_toLinearMap, ← hA]
  exact InertiaBound.re_inner_pos hn hT' hy hy0

/-- One half of Sylvester's law: `n₋(T') ≤ n₋(T)`. -/
lemma card_neg_le (A : E ≃ₗ[𝕜] E)
    (hA : ∀ x, re (inner 𝕜 (T' x) x) = re (inner 𝕜 (T (A x)) (A x))) :
    #(univ.filter fun j => hT'.eigenvalues hn j < 0) ≤
      #(univ.filter fun j => hT.eigenvalues hn j < 0) := by
  set N := eigenspan hn hT' (univ.filter fun j => hT'.eigenvalues hn j < 0)
  rw [← finrank_span hn hT', ← LinearEquiv.finrank_map_eq A N]
  refine finrank_le_card_neg hn hT _ fun x hx hx0 => ?_
  obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.1 hx
  have hy0 : y ≠ 0 := fun h => hx0 (by simp [h])
  rw [LinearEquiv.coe_toLinearMap, ← hA]
  exact InertiaBound.re_inner_neg hn hT' hy hy0

/-- **Sylvester's law of inertia.** -/
theorem sylvester (A : E ≃ₗ[𝕜] E)
    (hA : ∀ x, re (inner 𝕜 (T' x) x) = re (inner 𝕜 (T (A x)) (A x))) :
    #(univ.filter fun j => 0 < hT'.eigenvalues hn j) =
        #(univ.filter fun j => 0 < hT.eigenvalues hn j) ∧
      #(univ.filter fun j => hT'.eigenvalues hn j < 0) =
        #(univ.filter fun j => hT.eigenvalues hn j < 0) := by
  have hA' : ∀ x, re (inner 𝕜 (T x) x) = re (inner 𝕜 (T' (A.symm x)) (A.symm x)) := fun x => by
    rw [hA, LinearEquiv.apply_symm_apply]
  exact ⟨le_antisymm (card_pos_le hn hT hT' A hA) (card_pos_le hn hT' hT A.symm hA'),
    le_antisymm (card_neg_le hn hT hT' A hA) (card_neg_le hn hT' hT A.symm hA')⟩

end SylvesterInertia
