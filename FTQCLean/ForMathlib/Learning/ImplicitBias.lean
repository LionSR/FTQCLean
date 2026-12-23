/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Implicit bias of gradient descent for least squares

For an underdetermined linear system `A w = b` (`A : ℝ^{m × d}`), gradient descent on
`½ ‖A w - b‖²` started at `0`, `w_{t+1} = w_t - η Aᵀ (A w_t - b)`, never leaves the row space
`range Aᵀ`. Among all interpolating solutions, the one in the row space has minimum norm:

* `ImplicitBias.gd_mem_row`: every iterate lies in `range Aᵀ`.
* `ImplicitBias.norm_sq_eq`: if `w* ∈ range Aᵀ` and `A w* = A w = b`, then
  `‖w‖² = ‖w*‖² + ‖w - w*‖²` (Pythagoras).
* `ImplicitBias.eq_of_row`: there is at most one interpolating solution in the row space.
* `ImplicitBias.limit_min_norm` (**implicit bias**): if the iterates converge to an
  interpolating `w∞`, then `w∞` is the minimum-norm interpolant: `‖w∞‖² ≤ ‖w‖²` for every
  `w` with `A w = b`. The choice of algorithm, not an explicit regularizer, selects the
  solution.

## References

* S. Gunasekar, J. Lee, D. Soudry, N. Srebro, *Characterizing implicit bias in terms of
  optimization geometry*, ICML 2018.
* C. Zhang, S. Bengio, M. Hardt, B. Recht, O. Vinyals, *Understanding deep learning requires
  rethinking generalization*, ICLR 2017, §5.
-/

open Matrix Filter Topology

namespace ImplicitBias

variable {m d : Type*} [Fintype m] [Fintype d]

/-- The row space `range Aᵀ`. -/
def row (A : Matrix m d ℝ) : Submodule ℝ (d → ℝ) := LinearMap.range (mulVecLin Aᵀ)

omit [Fintype d] in
theorem mem_row {A : Matrix m d ℝ} {w : d → ℝ} : w ∈ row A ↔ ∃ u, Aᵀ *ᵥ u = w := by
  simp [row, mulVec_transpose]

/-- Gradient descent iterates from `0`. -/
def gd (A : Matrix m d ℝ) (b : m → ℝ) (η : ℝ) : ℕ → d → ℝ
  | 0 => 0
  | t + 1 => gd A b η t - η • (Aᵀ *ᵥ (A *ᵥ gd A b η t - b))

/-- **Gradient descent stays in the row space.** -/
theorem gd_mem_row (A : Matrix m d ℝ) (b : m → ℝ) (η : ℝ) : ∀ t, gd A b η t ∈ row A
  | 0 => (row A).zero_mem
  | t + 1 => by
    refine (row A).sub_mem (gd_mem_row A b η t) ((row A).smul_mem η ?_)
    exact mem_row.2 ⟨_, rfl⟩

theorem dot_transpose (A : Matrix m d ℝ) (u : m → ℝ) (v : d → ℝ) :
    (Aᵀ *ᵥ u) ⬝ᵥ v = u ⬝ᵥ (A *ᵥ v) := by
  rw [mulVec_transpose, dotProduct_mulVec]

/-- **Pythagoras for interpolants.** -/
theorem norm_sq_eq {A : Matrix m d ℝ} {w₀ w : d → ℝ} (h₀ : w₀ ∈ row A)
    (hw : A *ᵥ w = A *ᵥ w₀) : w ⬝ᵥ w = w₀ ⬝ᵥ w₀ + (w - w₀) ⬝ᵥ (w - w₀) := by
  obtain ⟨u, rfl⟩ := mem_row.1 h₀
  have horth : (Aᵀ *ᵥ u) ⬝ᵥ (w - Aᵀ *ᵥ u) = 0 := by
    rw [dot_transpose, mulVec_sub, hw, sub_self, dotProduct_zero]
  have e : w = Aᵀ *ᵥ u + (w - Aᵀ *ᵥ u) := by abel
  conv_lhs => rw [e]
  rw [add_dotProduct, dotProduct_add, dotProduct_add, horth, dotProduct_comm (w - _), horth]
  ring

theorem dot_self_nonneg (v : d → ℝ) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)

/-- **Minimum norm.** -/
theorem min_norm {A : Matrix m d ℝ} {w₀ w : d → ℝ} (h₀ : w₀ ∈ row A)
    (hw : A *ᵥ w = A *ᵥ w₀) : w₀ ⬝ᵥ w₀ ≤ w ⬝ᵥ w := by
  rw [norm_sq_eq h₀ hw]
  linarith [dot_self_nonneg (w - w₀)]

/-- **Uniqueness** of the interpolant in the row space. -/
theorem eq_of_row {A : Matrix m d ℝ} {w₀ w : d → ℝ} (h₀ : w₀ ∈ row A) (h : w ∈ row A)
    (hw : A *ᵥ w = A *ᵥ w₀) : w = w₀ := by
  have h1 := norm_sq_eq h₀ hw
  have h2 := norm_sq_eq h hw.symm
  have hz : (w - w₀) ⬝ᵥ (w - w₀) = 0 := by
    have : (w₀ - w) ⬝ᵥ (w₀ - w) = (w - w₀) ⬝ᵥ (w - w₀) := by
      rw [← neg_sub w w₀, neg_dotProduct, dotProduct_neg, neg_neg]
    linarith [dot_self_nonneg (w - w₀)]
  have : w - w₀ = 0 := by
    funext i
    have hsum := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => mul_self_nonneg ((w - w₀) j)).1 hz
      i (Finset.mem_univ i)
    simpa using mul_self_eq_zero.1 hsum
  exact sub_eq_zero.1 this

omit [Fintype d] in
/-- The row space is closed. -/
theorem isClosed_row [Finite d] (A : Matrix m d ℝ) : IsClosed (row A : Set (d → ℝ)) :=
  (row A).isClosed_of_finiteDimensional

/-- **Implicit bias**: an interpolating limit of gradient descent is the minimum-norm
interpolant. -/
theorem limit_min_norm (A : Matrix m d ℝ) (b : m → ℝ) (η : ℝ) {w_inf : d → ℝ}
    (hlim : Tendsto (gd A b η) atTop (𝓝 w_inf)) (hint : A *ᵥ w_inf = b) :
    w_inf ∈ row A ∧ ∀ w, A *ᵥ w = b → w_inf ⬝ᵥ w_inf ≤ w ⬝ᵥ w := by
  have hmem : w_inf ∈ row A :=
    (isClosed_row A).mem_of_tendsto hlim (Eventually.of_forall (gd_mem_row A b η))
  exact ⟨hmem, fun w hw => min_norm hmem (hw.trans hint.symm)⟩

end ImplicitBias
