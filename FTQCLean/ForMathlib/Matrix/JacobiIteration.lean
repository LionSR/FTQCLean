/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Data.Matrix.Mul

/-!
# Jacobi iteration for diagonally dominant linear systems

Let `A : Matrix n n ℝ` be **strictly row diagonally dominant** with ratio `ρ < 1`:
`A i i ≠ 0` and `∑_{j ≠ i} |A i j| ≤ ρ |A i i|` for every row `i`
(`JacobiIteration.Dominant`). The **Jacobi iteration** for `A x = b` is
`(J x) i = (b i - ∑_{j ≠ i} A i j x j) / A i i`.

* `JacobiIteration.J_contracting`: `J` is a `ρ`-contraction in the sup metric.
* `JacobiIteration.isFixedPt_iff`: the fixed points of `J` are exactly the solutions of
  `A x = b`.
* `JacobiIteration.existsUnique_solution`: `A x = b` has a unique solution `x⋆`
  (so `A` is nonsingular, the Lévy–Desplanques theorem).
* `JacobiIteration.jacobi_converges`: from any start, `‖Jᵏ x₀ - x⋆‖∞ ≤ ‖x₀ - J x₀‖∞ ρᵏ / (1 - ρ)`.

## References

* C. G. J. Jacobi, *Über eine neue Auflösungsart der bei der Methode der kleinsten Quadrate
  vorkommenden lineären Gleichungen*, Astron. Nachr. 22 (1845).
* G. H. Golub, C. F. Van Loan, *Matrix Computations*, §11.2.
-/

open Finset NNReal Function Matrix

namespace JacobiIteration

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Strict row diagonal dominance with ratio `ρ < 1`. -/
structure Dominant (A : Matrix n n ℝ) (ρ : ℝ≥0) : Prop where
  diag_ne : ∀ i, A i i ≠ 0
  dom : ∀ i, ∑ j ∈ univ.erase i, |A i j| ≤ ρ * |A i i|
  lt_one : ρ < 1

/-- One Jacobi sweep. -/
noncomputable def J (A : Matrix n n ℝ) (b x : n → ℝ) (i : n) : ℝ :=
  (b i - ∑ j ∈ univ.erase i, A i j * x j) / A i i

variable {A : Matrix n n ℝ} {ρ : ℝ≥0}

theorem J_contracting (hA : Dominant A ρ) (b : n → ℝ) : ContractingWith ρ (J A b) := by
  refine ⟨hA.lt_one, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  refine (dist_pi_le_iff (by positivity)).2 fun i => ?_
  have hii : 0 < |A i i| := abs_pos.mpr (hA.diag_ne i)
  have e : J A b x i - J A b y i = -(∑ j ∈ univ.erase i, A i j * (x j - y j)) / A i i := by
    simp only [J, mul_sub, sum_sub_distrib]
    field_simp [hA.diag_ne i]
    ring
  rw [Real.dist_eq, e, abs_div, abs_neg, div_le_iff₀ hii]
  calc |∑ j ∈ univ.erase i, A i j * (x j - y j)|
      ≤ ∑ j ∈ univ.erase i, |A i j| * |x j - y j| := by
        refine (abs_sum_le_sum_abs _ _).trans_eq ?_
        exact sum_congr rfl fun j _ => abs_mul _ _
    _ ≤ ∑ j ∈ univ.erase i, |A i j| * dist x y := by
        refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        rw [← Real.dist_eq]; exact dist_le_pi_dist x y j
    _ = (∑ j ∈ univ.erase i, |A i j|) * dist x y := by rw [sum_mul]
    _ ≤ (ρ * |A i i|) * dist x y := mul_le_mul_of_nonneg_right (hA.dom i) dist_nonneg
    _ = ρ * dist x y * |A i i| := by ring

theorem mulVec_apply_eq (x : n → ℝ) (i : n) :
    (A *ᵥ x) i = A i i * x i + ∑ j ∈ univ.erase i, A i j * x j := by
  rw [Matrix.mulVec, dotProduct]
  exact (add_sum_erase univ (fun j => A i j * x j) (mem_univ i)).symm

/-- Fixed points of the Jacobi sweep are exactly the solutions of `A x = b`. -/
theorem isFixedPt_iff (hA : Dominant A ρ) (b x : n → ℝ) : IsFixedPt (J A b) x ↔ A *ᵥ x = b := by
  constructor
  · intro h
    funext i
    have hi := congr_fun h i
    simp only [J] at hi
    rw [div_eq_iff (hA.diag_ne i)] at hi
    rw [mulVec_apply_eq]
    linarith
  · intro h
    funext i
    have hi := congr_fun h i
    rw [mulVec_apply_eq] at hi
    simp only [J]
    rw [div_eq_iff (hA.diag_ne i)]
    linarith

/-- **Unique solvability** of strictly diagonally dominant systems. -/
theorem existsUnique_solution (hA : Dominant A ρ) (b : n → ℝ) : ∃! x, A *ᵥ x = b := by
  refine ⟨ContractingWith.fixedPoint (J A b) (J_contracting hA b), ?_, fun y hy => ?_⟩
  · exact (isFixedPt_iff hA b _).1 (J_contracting hA b).fixedPoint_isFixedPt
  · exact (J_contracting hA b).fixedPoint_unique ((isFixedPt_iff hA b y).2 hy)

/-- `A` is injective as a linear map. -/
theorem mulVec_injective (hA : Dominant A ρ) : Injective (A *ᵥ ·) := by
  intro x y hxy
  obtain ⟨z, -, hz⟩ := existsUnique_solution hA (A *ᵥ x)
  exact (hz x rfl).trans (hz y hxy.symm).symm

/-- **Geometric convergence of Jacobi iteration** to the solution `x⋆` of `A x⋆ = b`. -/
theorem jacobi_converges (hA : Dominant A ρ) (b xstar : n → ℝ) (hx : A *ᵥ xstar = b)
    (x₀ : n → ℝ) (k : ℕ) :
    dist ((J A b)^[k] x₀) xstar ≤ dist x₀ (J A b x₀) * (ρ : ℝ) ^ k / (1 - ρ) := by
  have h := (J_contracting hA b).apriori_dist_iterate_fixedPoint_le x₀ k
  rwa [← (J_contracting hA b).fixedPoint_unique ((isFixedPt_iff hA b xstar).2 hx)] at h

end JacobiIteration
