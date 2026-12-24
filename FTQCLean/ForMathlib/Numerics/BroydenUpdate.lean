/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp

/-!
# Broyden's update: the secant condition and least change

Broyden's quasi-Newton method for `F(x) = 0` updates a Jacobian approximation `B` after a step
`s` with observed change `y = F(x + s) - F(x)` by the rank-one correction
`B₊ = B + (y - B s) sᵀ / (sᵀ s)`.

* `secant`: `B₊ s = y` (the **secant equation**);
* `orthogonal`: `B₊ v = B v` whenever `sᵀ v = 0`;
* `least_change`: **Broyden's update is the least change** to `B` in the Frobenius norm among
  all matrices satisfying the secant equation: `‖B₊ - B‖_F ≤ ‖A - B‖_F` whenever `A s = y`.

## References

* C. G. Broyden, *A class of methods for solving nonlinear simultaneous equations*, Math. Comp.
  19 (1965).
* J. E. Dennis and J. J. Moré, *Quasi-Newton methods, motivation and theory*, SIAM Rev. 19
  (1977), Theorem 4.1.
-/

open Matrix Finset

namespace BroydenUpdate

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Broyden's update. -/
noncomputable def update (B : Matrix n n ℝ) (s y : n → ℝ) : Matrix n n ℝ :=
  B + (s ⬝ᵥ s)⁻¹ • vecMulVec (y - B *ᵥ s) s

/-- The squared Frobenius norm. -/
def frob (M : Matrix n n ℝ) : ℝ := ∑ i, ∑ j, M i j ^ 2

omit [DecidableEq n] in
theorem vecMulVec_mulVec (u s v : n → ℝ) : vecMulVec u s *ᵥ v = (s ⬝ᵥ v) • u := by
  funext i
  simp only [mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul, sum_mul]
  exact sum_congr rfl fun j _ => by ring

omit [DecidableEq n] in
/-- **The secant equation**. -/
theorem secant (B : Matrix n n ℝ) {s : n → ℝ} (hs : s ⬝ᵥ s ≠ 0) (y : n → ℝ) :
    update B s y *ᵥ s = y := by
  rw [update, add_mulVec, smul_mulVec, vecMulVec_mulVec, smul_smul, inv_mul_cancel₀ hs,
    one_smul, add_sub_cancel]

omit [DecidableEq n] in
/-- Directions orthogonal to the step are not changed. -/
theorem orthogonal (B : Matrix n n ℝ) (s y : n → ℝ) {v : n → ℝ} (hv : s ⬝ᵥ v = 0) :
    update B s y *ᵥ v = B *ᵥ v := by
  rw [update, add_mulVec, smul_mulVec, vecMulVec_mulVec, hv, zero_smul, smul_zero, add_zero]

omit [DecidableEq n] in
/-- Row-wise Cauchy–Schwarz: `(M s)ᵢ² ≤ (∑ⱼ Mᵢⱼ²)(sᵀ s)`. -/
theorem sq_mulVec_le (M : Matrix n n ℝ) (s : n → ℝ) (i : n) :
    (M *ᵥ s) i ^ 2 ≤ (∑ j, M i j ^ 2) * (s ⬝ᵥ s) := by
  have := sum_mul_sq_le_sq_mul_sq univ (fun j => M i j) s
  simpa [mulVec, dotProduct, sq] using this

omit [DecidableEq n] in
/-- **Broyden's update is the least change satisfying the secant equation**. -/
theorem least_change (B A : Matrix n n ℝ) {s : n → ℝ} (hs : s ⬝ᵥ s ≠ 0) {y : n → ℝ}
    (hA : A *ᵥ s = y) : frob (update B s y - B) ≤ frob (A - B) := by
  have hpos : 0 < s ⬝ᵥ s :=
    lt_of_le_of_ne (sum_nonneg fun j _ => mul_self_nonneg (s j)) (Ne.symm hs)
  have hy : y - B *ᵥ s = (A - B) *ᵥ s := by rw [sub_mulVec, hA]
  have hrow : ∀ i, ∑ j, (update B s y - B) i j ^ 2 = ((A - B) *ᵥ s) i ^ 2 / (s ⬝ᵥ s) := by
    intro i
    simp only [update, add_sub_cancel_left, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul, hy]
    have : ∀ j, ((s ⬝ᵥ s)⁻¹ * (((A - B) *ᵥ s) i * s j)) ^ 2 =
        ((A - B) *ᵥ s) i ^ 2 / (s ⬝ᵥ s) ^ 2 * (s j * s j) := by
      intro j; field_simp
    simp only [this, ← mul_sum]
    have hss : ∑ j, s j * s j = s ⬝ᵥ s := rfl
    rw [hss]
    field_simp
  unfold frob
  refine sum_le_sum fun i _ => ?_
  rw [hrow i, div_le_iff₀ hpos]
  exact sq_mulVec_le (A - B) s i

end BroydenUpdate
