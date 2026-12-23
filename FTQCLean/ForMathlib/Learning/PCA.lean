/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Principal component analysis: reconstruction error versus captured variance

Let `U` be an `n × k` matrix with orthonormal columns (`Uᵀ U = 1`) and `P = U Uᵀ` the
orthogonal projection onto its column space.

* `PCA.residual_orth`: `Uᵀ (x - P x) = 0`.
* `PCA.proj_idem`: `P (P x) = P x`.
* `PCA.recon_eq` (**Pythagoras**): `‖x - P x‖² = ‖x‖² - ‖Uᵀ x‖²`.
* `PCA.total_recon_eq`: for data `x₁, …, x_m`, the total reconstruction error is
  `∑ ‖xᵢ‖² - tr(Uᵀ S U)`, where `S = ∑ xᵢ xᵢᵀ` is the scatter matrix.
* `PCA.recon_le_iff`: hence `U` has smaller reconstruction error than `U'` iff it captures more
  variance, `tr(U'ᵀ S U') ≤ tr(Uᵀ S U)`: the minimum-error and maximum-variance formulations
  of PCA agree.

## References

* K. Pearson, *On lines and planes of closest fit to systems of points in space*,
  Phil. Mag. 2 (1901), 559–572.
* H. Hotelling, *Analysis of a complex of statistical variables into principal components*,
  J. Educ. Psych. 24 (1933).
-/

namespace PCA

open Matrix Finset

variable {n k ι : Type*} [Fintype n] [Fintype k] [Fintype ι] [DecidableEq k]

/-- The projection `x ↦ U Uᵀ x`. -/
def proj (U : Matrix n k ℝ) (x : n → ℝ) : n → ℝ := U *ᵥ (Uᵀ *ᵥ x)

/-- The squared norm `‖x‖² = x ⬝ x`. -/
def nsq {m : Type*} [Fintype m] (x : m → ℝ) : ℝ := x ⬝ᵥ x

omit [DecidableEq k] in
theorem dot_mulVec (U : Matrix n k ℝ) (x : n → ℝ) (y : k → ℝ) :
    x ⬝ᵥ (U *ᵥ y) = (Uᵀ *ᵥ x) ⬝ᵥ y := by
  rw [dotProduct_mulVec, mulVec_transpose]

variable {U : Matrix n k ℝ}

theorem coord_proj (hU : Uᵀ * U = 1) (x : n → ℝ) : Uᵀ *ᵥ proj U x = Uᵀ *ᵥ x := by
  rw [proj, mulVec_mulVec, hU, one_mulVec]

/-- The residual is orthogonal to the subspace. -/
theorem residual_orth (hU : Uᵀ * U = 1) (x : n → ℝ) : Uᵀ *ᵥ (x - proj U x) = 0 := by
  rw [mulVec_sub, coord_proj hU, sub_self]

/-- `P` is idempotent. -/
theorem proj_idem (hU : Uᵀ * U = 1) (x : n → ℝ) : proj U (proj U x) = proj U x := by
  rw [proj, coord_proj hU]; rfl

/-- **Pythagoras for the projection.** -/
theorem recon_eq (hU : Uᵀ * U = 1) (x : n → ℝ) :
    nsq (x - proj U x) = nsq x - nsq (Uᵀ *ᵥ x) := by
  have h1 : x ⬝ᵥ proj U x = nsq (Uᵀ *ᵥ x) := by rw [proj, dot_mulVec]; rfl
  have h2 : proj U x ⬝ᵥ proj U x = nsq (Uᵀ *ᵥ x) := by
    have h := coord_proj hU x
    rw [proj] at h
    rw [proj, dot_mulVec, h]; rfl
  have h3 : proj U x ⬝ᵥ x = nsq (Uᵀ *ᵥ x) := by rw [dotProduct_comm, h1]
  unfold nsq at *
  rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, h1, h2, h3]
  ring

omit [DecidableEq k] in
/-- The captured variance of one point, as a trace. -/
theorem nsq_coord (U : Matrix n k ℝ) (x : n → ℝ) :
    nsq (Uᵀ *ᵥ x) = trace (Uᵀ * vecMulVec x x * U) := by
  simp only [nsq, dotProduct, trace, Matrix.diag, Matrix.mul_apply, vecMulVec_apply, mulVec,
    transpose_apply]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_mul_sum]
  simp only [sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun i' _ => by ring

/-- The scatter matrix `S = ∑ xᵢ xᵢᵀ`. -/
def scatter (x : ι → n → ℝ) : Matrix n n ℝ := ∑ i, vecMulVec (x i) (x i)

/-- **Total reconstruction error.** -/
theorem total_recon_eq (hU : Uᵀ * U = 1) (x : ι → n → ℝ) :
    ∑ i, nsq (x i - proj U (x i)) = ∑ i, nsq (x i) - trace (Uᵀ * scatter x * U) := by
  simp only [recon_eq hU, sum_sub_distrib, nsq_coord, scatter, Matrix.mul_sum, Matrix.sum_mul,
    trace_sum]

/-- **Minimum reconstruction error = maximum captured variance.** -/
theorem recon_le_iff {U' : Matrix n k ℝ} (hU : Uᵀ * U = 1) (hU' : U'ᵀ * U' = 1)
    (x : ι → n → ℝ) :
    ∑ i, nsq (x i - proj U (x i)) ≤ ∑ i, nsq (x i - proj U' (x i)) ↔
      trace (U'ᵀ * scatter x * U') ≤ trace (Uᵀ * scatter x * U) := by
  rw [total_recon_eq hU, total_recon_eq hU']
  constructor <;> intro h <;> linarith

/-- The reconstruction error is at most the total energy. -/
theorem recon_le (hU : Uᵀ * U = 1) (x : n → ℝ) : nsq (x - proj U x) ≤ nsq x := by
  rw [recon_eq hU]
  have : 0 ≤ nsq (Uᵀ *ᵥ x) := by
    unfold nsq; exact sum_nonneg fun i _ => mul_self_nonneg _
  linarith

end PCA
