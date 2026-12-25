/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition

/-!
# Linear independence from triangular evaluations

* `linearIndependent_of_triangular`: functions `v i` with points `p i` for which the matrix
  `v j (p i)` is triangular with nonzero diagonal are linearly independent.
* `linearIndependent_of_pivot`: the echelon form, where the points are ranked instead.
-/

/-- **The triangular criterion.** Let `v i` be functions with points `p i` such that
`v i (p i) ≠ 0`, and `v j (p i) = 0` for every `j ≠ i` of at least the rank of `i`. Then the `v i`
are linearly independent: in a vanishing combination, evaluate at `p i` for a coefficient
`c i ≠ 0` of smallest rank. -/
theorem linearIndependent_of_triangular {I α K : Type*} [Finite I] [Field K] {v : I → α → K}
    (r : I → ℕ) (p : I → α) (hp : ∀ i, v i (p i) ≠ 0)
    (hlow : ∀ i j, j ≠ i → r i ≤ r j → v j (p i) = 0) : LinearIndependent K v := by
  classical
  have := Fintype.ofFinite I
  refine Fintype.linearIndependent_iff.2 fun c hc => ?_
  by_contra! hne
  obtain ⟨i₀, hi₀, hmin⟩ := (Finset.univ.filter fun i => c i ≠ 0).exists_min_image r
    (hne.imp fun i hi => by simpa using hi)
  have hev := congrFun hc (p i₀)
  rw [Finset.sum_apply, Finset.sum_eq_single i₀ (fun i _ hi => ?_) (by simp)] at hev
  · exact mul_ne_zero (Finset.mem_filter.1 hi₀).2 (hp i₀) hev
  · by_cases hci : c i = 0
    · simp [hci]
    · simp [hlow i₀ i hi (hmin i (by simp [hci]))]

/-- **Echelon form.** A family of vectors, each with a *pivot* coordinate at which it does not
vanish and below which (for a ranking of the coordinates) it vanishes, the pivots having
distinct ranks, is linearly independent. -/
theorem linearIndependent_of_pivot {I α K : Type*} [Finite I] [Field K] {v : I → α → K}
    (r : α → ℕ) (p : I → α) (hinj : Function.Injective (r ∘ p)) (hp : ∀ i, v i (p i) ≠ 0)
    (hlow : ∀ i a, r a < r (p i) → v i a = 0) : LinearIndependent K v :=
  linearIndependent_of_triangular (r ∘ p) p hp fun _ j hj h =>
    hlow j _ (lt_of_le_of_ne h (hinj.ne hj.symm))
