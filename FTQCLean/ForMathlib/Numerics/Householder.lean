/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Householder reflections

For a nonzero vector `v` of a real inner product space, the **Householder reflection**
`H v x = x - (2 ⟨v, x⟩ / ‖v‖²) v` is the reflection through the hyperplane `v⊥`. It is the
basic building block of Householder QR factorization and of tridiagonalization.

* `apply_self`: `H v v = -v`; `apply_of_inner_eq_zero`: `H v w = w` for `w ⊥ v`;
* `involutive`: `H v (H v x) = x`;
* `inner_apply_apply`: `⟨H v x, H v y⟩ = ⟨x, y⟩` (orthogonal), so `norm_apply`;
* `inner_apply_left`: `⟨H v x, y⟩ = ⟨x, H v y⟩` (self-adjoint);
* `apply_sub_eq` (**the QR step**): if `‖x‖ = ‖y‖` and `x ≠ y`, then `H (x - y) x = y`.
  Taking `y = ±‖x‖ e₁` zeroes all but the first entry of a column.

## References

* A. S. Householder, *Unitary triangularization of a nonsymmetric matrix*, J. ACM 5 (1958).
* G. H. Golub, C. F. Van Loan, *Matrix Computations*, §5.1.
-/

namespace Householder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The Householder reflection through `v⊥`. -/
noncomputable def H (v x : E) : E := x - (2 * inner ℝ v x / ‖v‖ ^ 2) • v

theorem inner_v_apply {v : E} (hv : v ≠ 0) (x : E) : inner ℝ v (H v x) = -inner ℝ v x := by
  have h : ‖v‖ ^ 2 ≠ 0 := by positivity
  rw [H, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  field_simp
  ring

theorem apply_self {v : E} (hv : v ≠ 0) : H v v = -v := by
  have h : ‖v‖ ^ 2 ≠ 0 := by positivity
  rw [H, real_inner_self_eq_norm_sq, show 2 * ‖v‖ ^ 2 / ‖v‖ ^ 2 = 2 by field_simp, two_smul]
  abel

theorem apply_of_inner_eq_zero (v : E) {w : E} (hw : inner ℝ v w = 0) : H v w = w := by
  simp [H, hw]

theorem involutive {v : E} (hv : v ≠ 0) (x : E) : H v (H v x) = x := by
  rw [H, inner_v_apply hv, H, sub_sub, ← add_smul]
  have : 2 * inner ℝ v x / ‖v‖ ^ 2 + 2 * -inner ℝ v x / ‖v‖ ^ 2 = 0 := by ring
  rw [this, zero_smul, sub_zero]

theorem inner_apply_left (v x y : E) : inner ℝ (H v x) y = inner ℝ x (H v y) := by
  simp only [H, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm v x]
  ring

theorem inner_apply_apply {v : E} (hv : v ≠ 0) (x y : E) :
    inner ℝ (H v x) (H v y) = inner ℝ x y := by
  rw [inner_apply_left, involutive hv]

theorem norm_apply {v : E} (hv : v ≠ 0) (x : E) : ‖H v x‖ = ‖x‖ := by
  have h := inner_apply_apply hv x x
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

/-- **The QR step**: a Householder reflection maps `x` to any `y` with the same norm. -/
theorem apply_sub_eq {x y : E} (hn : ‖x‖ = ‖y‖) (hxy : x ≠ y) : H (x - y) x = y := by
  have hv : x - y ≠ 0 := sub_ne_zero.mpr hxy
  have h0 : ‖x - y‖ ^ 2 ≠ 0 := by positivity
  have hxx := real_inner_self_eq_norm_sq x
  have hyy := real_inner_self_eq_norm_sq y
  have hnorm : ‖x - y‖ ^ 2 = 2 * (inner ℝ x x - inner ℝ y x) := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_comm x y]
    rw [hxx, hyy, hn]; ring
  have hc : 2 * inner ℝ (x - y) x / ‖x - y‖ ^ 2 = 1 := by
    rw [div_eq_one_iff_eq h0, hnorm, inner_sub_left]
  rw [H, hc, one_smul, sub_sub_cancel]

end Householder
