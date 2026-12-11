/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Data.Matrix.Mul
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Fisher's linear discriminant

Let `S` be a symmetric positive semidefinite (within-class scatter) matrix and
`d = μ₁ - μ₀` the difference of class means. Fisher's criterion for a direction `w` is
`J(w) = (w ⬝ d)² / (wᵀ S w)`, the ratio of between-class to within-class variance of the
projection `x ↦ w ⬝ x`.

* `FisherLDA.sq_le` (**Cauchy–Schwarz**): `(vᵀ S w)² ≤ (vᵀ S v)(wᵀ S w)`.
* `FisherLDA.fisher_le`: if `S u = d`, then `J(w) ≤ u ⬝ d` for every `w` with `wᵀ S w > 0`.
* `FisherLDA.fisher_opt`: the direction `w = u = S⁻¹ d` attains the bound, `J(u) = u ⬝ d`.
* `FisherLDA.fisher_smul`: `J` is scale invariant.
* `FisherLDA.between_eq`: `wᵀ (d dᵀ) w = (w ⬝ d)²`, the between-class form.

## References

* R. A. Fisher, *The use of multiple measurements in taxonomic problems*, Ann. Eugenics 7
  (1936), 179–188.
* C. M. Bishop, *Pattern Recognition and Machine Learning*, §4.1.4.
-/

namespace FisherLDA

open Matrix

variable {n : Type*} [Fintype n]

/-- The quadratic form `vᵀ S w`. -/
def form (S : Matrix n n ℝ) (v w : n → ℝ) : ℝ := v ⬝ᵥ (S *ᵥ w)

/-- Fisher's criterion. -/
noncomputable def J (S : Matrix n n ℝ) (d w : n → ℝ) : ℝ := (w ⬝ᵥ d) ^ 2 / form S w w

theorem form_symm {S : Matrix n n ℝ} (hS : Sᵀ = S) (v w : n → ℝ) :
    form S v w = form S w v := by
  unfold form
  rw [dotProduct_mulVec, dotProduct_comm, ← mulVec_transpose, hS]

theorem form_add_smul (S : Matrix n n ℝ) (v w : n → ℝ) (t : ℝ) :
    form S (v + t • w) (v + t • w) =
      form S w w * (t * t) + (form S v w + form S w v) * t + form S v v := by
  unfold form
  simp only [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
    dotProduct_smul, smul_eq_mul]
  ring

/-- **Cauchy–Schwarz** for a symmetric positive semidefinite form. -/
theorem sq_le {S : Matrix n n ℝ} (hS : Sᵀ = S) (hpos : ∀ x, 0 ≤ form S x x) (v w : n → ℝ) :
    form S v w ^ 2 ≤ form S v v * form S w w := by
  have h := discrim_le_zero (a := form S w w) (b := form S v w + form S w v)
    (c := form S v v) fun t => by rw [← form_add_smul]; exact hpos _
  rw [discrim, form_symm hS w v] at h
  nlinarith

/-- The between-class form `wᵀ (d dᵀ) w = (w ⬝ d)²`. -/
theorem between_eq (d w : n → ℝ) : form (vecMulVec d d) w w = (w ⬝ᵥ d) ^ 2 := by
  unfold form
  rw [vecMulVec_mulVec, dotProduct_smul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op,
    dotProduct_comm d w]
  ring

/-- The key inequality `(w ⬝ d)² ≤ (wᵀ S w)(u ⬝ d)` when `S u = d`. -/
theorem sq_dot_le {S : Matrix n n ℝ} (hS : Sᵀ = S) (hpos : ∀ x, 0 ≤ form S x x)
    {u d : n → ℝ} (hu : S *ᵥ u = d) (w : n → ℝ) :
    (w ⬝ᵥ d) ^ 2 ≤ form S w w * (u ⬝ᵥ d) := by
  have h1 : w ⬝ᵥ d = form S w u := by rw [form, hu]
  have h2 : u ⬝ᵥ d = form S u u := by rw [form, hu]
  rw [h1, h2]
  exact sq_le hS hpos w u

/-- **Fisher's bound.** -/
theorem fisher_le {S : Matrix n n ℝ} (hS : Sᵀ = S) (hpos : ∀ x, 0 ≤ form S x x)
    {u d : n → ℝ} (hu : S *ᵥ u = d) {w : n → ℝ} (hw : 0 < form S w w) :
    J S d w ≤ u ⬝ᵥ d := by
  rw [J, div_le_iff₀ hw, mul_comm]
  exact sq_dot_le hS hpos hu w

/-- **Fisher's direction** `u = S⁻¹ d` is optimal. -/
theorem fisher_opt {S : Matrix n n ℝ} {u d : n → ℝ} (hu : S *ᵥ u = d) (hud : u ⬝ᵥ d ≠ 0) :
    J S d u = u ⬝ᵥ d := by
  have h2 : form S u u = u ⬝ᵥ d := by rw [form, hu]
  rw [J, h2]
  field_simp

/-- Fisher's criterion is invariant under rescaling the direction. -/
theorem fisher_smul (S : Matrix n n ℝ) (d w : n → ℝ) {c : ℝ} (hc : c ≠ 0) :
    J S d (c • w) = J S d w := by
  unfold J form
  simp only [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  by_cases h : w ⬝ᵥ (S *ᵥ w) = 0
  · simp [h]
  · field_simp

/-- In the optimum, `u ⬝ d ≥ 0`. -/
theorem dot_nonneg {S : Matrix n n ℝ} (hpos : ∀ x, 0 ≤ form S x x) {u d : n → ℝ}
    (hu : S *ᵥ u = d) : 0 ≤ u ⬝ᵥ d := by
  have := hpos u
  rwa [form, hu] at this

end FisherLDA
