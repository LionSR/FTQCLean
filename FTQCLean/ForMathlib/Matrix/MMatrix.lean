/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Filter.Basic

/-!
# M-matrices: monotonicity and the discrete maximum principle

A real square matrix `A` is a **Z-matrix** if its off-diagonal entries are `≤ 0`. A Z-matrix
that is **semipositive**, i.e. `A x > 0` for some `x > 0` (entrywise), is a nonsingular
**M-matrix**. Discretisations of elliptic operators (the second-difference matrix, graph
Laplacians plus a positive diagonal) are the main examples.

* `monotone`: **inverse-positivity**. `A y ≥ 0` implies `y ≥ 0`;
* `comparison`: the **discrete comparison / maximum principle**: `A y ≤ A z` implies `y ≤ z`;
* `mulVec_injective`, `isUnit`: `A` is invertible;
* `inv_nonneg`: `A⁻¹ ≥ 0` entrywise.

**Proof of monotonicity.** If some `yᵢ < 0`, take `i` minimising `yᵢ / xᵢ =: t < 0` and put
`z = y - t x ≥ 0`, with `zᵢ = 0`. Then `(A z)ᵢ = ∑_{j ≠ i} Aᵢⱼ zⱼ ≤ 0`, but also
`(A z)ᵢ = (A y)ᵢ - t (A x)ᵢ > 0`.

## References

* A. Berman and R. J. Plemmons, *Nonnegative Matrices in the Mathematical Sciences*, Ch. 6
  (condition (I₂₇) and (N₃₈)).
* R. S. Varga, *Matrix Iterative Analysis*, §3.5.
-/

open Matrix Finset

namespace MMatrix

variable {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℝ}

/-- Off-diagonal entries are non-positive. -/
def IsZ (A : Matrix n n ℝ) : Prop := ∀ i j, i ≠ j → A i j ≤ 0

omit [DecidableEq n] in
/-- **Inverse-positivity of semipositive Z-matrices**. -/
theorem monotone (hZ : IsZ A) {x : n → ℝ} (hx : ∀ i, 0 < x i) (hAx : ∀ i, 0 < (A *ᵥ x) i)
    {y : n → ℝ} (hy : ∀ i, 0 ≤ (A *ᵥ y) i) : ∀ i, 0 ≤ y i := by
  classical
  by_contra hneg
  push Not at hneg
  obtain ⟨i₀, hi₀⟩ := hneg
  obtain ⟨i, -, hi⟩ := exists_min_image univ (fun j => y j / x j) ⟨i₀, mem_univ _⟩
  set t := y i / x i
  have ht : t < 0 := lt_of_le_of_lt (hi i₀ (mem_univ _)) (div_neg_of_neg_of_pos hi₀ (hx i₀))
  set z : n → ℝ := y - t • x
  have hz : ∀ j, 0 ≤ z j := by
    intro j
    have h1 : t ≤ y j / x j := hi j (mem_univ _)
    rw [le_div_iff₀ (hx j)] at h1
    simp only [z, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linarith
  have hzi : z i = 0 := by
    simp only [z, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, t]
    rw [div_mul_cancel₀ _ (hx i).ne', sub_self]
  have h1 : (A *ᵥ z) i ≤ 0 := by
    simp only [mulVec, dotProduct]
    refine sum_nonpos fun j _ => ?_
    by_cases hj : j = i
    · rw [hj, hzi, mul_zero]
    · exact mul_nonpos_of_nonpos_of_nonneg (hZ i j (Ne.symm hj)) (hz j)
  have h2 : (A *ᵥ z) i = (A *ᵥ y) i - t * (A *ᵥ x) i := by
    simp only [z, mulVec_sub, mulVec_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  have h3 : 0 < -t * (A *ᵥ x) i := mul_pos (by linarith) (hAx i)
  linarith [hy i]

omit [DecidableEq n] in
/-- **The discrete comparison principle**. -/
theorem comparison (hZ : IsZ A) {x : n → ℝ} (hx : ∀ i, 0 < x i) (hAx : ∀ i, 0 < (A *ᵥ x) i)
    {y z : n → ℝ} (h : ∀ i, (A *ᵥ y) i ≤ (A *ᵥ z) i) : ∀ i, y i ≤ z i := by
  have := monotone hZ hx hAx (y := z - y) (fun i => by
    rw [mulVec_sub, Pi.sub_apply]; linarith [h i])
  intro i
  have := this i
  simp only [Pi.sub_apply] at this
  linarith

omit [DecidableEq n] in
theorem mulVec_injective (hZ : IsZ A) {x : n → ℝ} (hx : ∀ i, 0 < x i)
    (hAx : ∀ i, 0 < (A *ᵥ x) i) : Function.Injective A.mulVec := by
  intro y z h
  funext i
  exact le_antisymm (comparison hZ hx hAx (fun j => by rw [h]) i)
    (comparison hZ hx hAx (fun j => by rw [h]) i)

/-- **A semipositive Z-matrix is invertible**. -/
theorem isUnit (hZ : IsZ A) {x : n → ℝ} (hx : ∀ i, 0 < x i) (hAx : ∀ i, 0 < (A *ᵥ x) i) :
    IsUnit A :=
  mulVec_injective_iff_isUnit.1 (mulVec_injective hZ hx hAx)

/-- **The inverse of a nonsingular M-matrix is entrywise nonnegative**. -/
theorem inv_nonneg (hZ : IsZ A) {x : n → ℝ} (hx : ∀ i, 0 < x i)
    (hAx : ∀ i, 0 < (A *ᵥ x) i) (i j : n) : 0 ≤ A⁻¹ i j := by
  have hu := isUnit hZ hx hAx
  have hdet : IsUnit A.det := (isUnit_iff_isUnit_det A).1 hu
  have hcol : A *ᵥ (A⁻¹ *ᵥ Pi.single j 1) = Pi.single j 1 := by
    rw [mulVec_mulVec, mul_nonsing_inv A hdet, one_mulVec]
  have := monotone hZ hx hAx (y := A⁻¹ *ᵥ Pi.single j 1) (fun k => by
    rw [hcol]
    by_cases hk : k = j
    · subst hk; simp
    · simp [hk])
  have h := this i
  simpa [mulVec_single] using h

end MMatrix
