/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-!
# The Gauss–Seidel iteration

To solve `A x = b` with `A ∈ ℝ^{n×n}`, a Gauss–Seidel sweep computes `x'` from `x`. It
updates the coordinates in order and uses each new value as soon as it is available:

`a_{ii} x'_i = b_i - ∑_{j < i} a_{ij} x'_j - ∑_{j > i} a_{ij} x_j`.

(The Jacobi iteration, which uses only old values, is `JacobiIteration`.)

**Theorem** (`error_le`).  If `A` is strictly diagonally dominant by rows,
`∑_{j ≠ i} |a_{ij}| ≤ ρ |a_{ii}|` with `ρ ≤ 1`, then a sweep contracts the error in the
maximum norm by `ρ`. If `|x_j - x*_j| ≤ M` for all `j`, then `|x'_i - x*_i| ≤ ρ M` for all `i`.
Consequently the iterates converge geometrically (`iterate_error_le`).

The proof is by induction on `i`.  The already-updated coordinates `j < i` have error
`≤ ρ M ≤ M` by the induction hypothesis, the old ones `j > i` have error `≤ M`, and diagonal
dominance does the rest.
-/

open Finset

namespace GaussSeidel

variable {n : ℕ} (A : Fin n → Fin n → ℝ) (b : Fin n → ℝ)

/-- Strict row diagonal dominance with ratio `ρ`. -/
def DiagDom (ρ : ℝ) : Prop := ∀ i, A i i ≠ 0 ∧ ∑ j ∈ univ.erase i, |A i j| ≤ ρ * |A i i|

/-- `x` solves `A x = b`. -/
def Solves (x : Fin n → ℝ) : Prop := ∀ i, ∑ j, A i j * x j = b i

/-- `x'` is the result of a Gauss–Seidel sweep from `x`. -/
def IsSweep (x x' : Fin n → ℝ) : Prop :=
  ∀ i, A i i * x' i = b i - ∑ j ∈ univ.filter (· < i), A i j * x' j -
    ∑ j ∈ univ.filter (i < ·), A i j * x j

lemma solves_split {xs : Fin n → ℝ} (hs : Solves A b xs) (i : Fin n) :
    A i i * xs i = b i - ∑ j ∈ univ.erase i, A i j * xs j := by
  have := hs i
  rw [← add_sum_erase _ _ (mem_univ i)] at this
  linarith

lemma abs_sum_le (i : Fin n) (s : Finset (Fin n)) (e : Fin n → ℝ) (M : ℝ)
    (he : ∀ j ∈ s, |e j| ≤ M) : |∑ j ∈ s, A i j * e j| ≤ (∑ j ∈ s, |A i j|) * M := by
  rw [sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (he j hj) (abs_nonneg _)

omit A in
lemma sum_erase_eq (i : Fin n) (f : Fin n → ℝ) : ∑ j ∈ univ.erase i, f j =
    ∑ j ∈ univ.filter (· < i), f j + ∑ j ∈ univ.filter (i < ·), f j := by
  rw [← sum_union]
  · congr 1
    ext j
    simp only [mem_erase, mem_univ, and_true, mem_union, mem_filter, true_and]
    exact ⟨fun h => lt_or_gt_of_ne h, fun h => h.elim ne_of_lt ne_of_gt⟩
  · exact disjoint_filter.2 fun j _ h1 h2 => lt_asymm h1 h2

/-- **Gauss–Seidel contraction.** -/
theorem error_le {ρ M : ℝ} (hρ : ρ ≤ 1) (hA : DiagDom A ρ) {xs : Fin n → ℝ}
    (hs : Solves A b xs) {x x' : Fin n → ℝ} (hgs : IsSweep A b x x')
    (hx : ∀ j, |x j - xs j| ≤ M) (i : Fin n) : |x' i - xs i| ≤ ρ * M := by
  induction i using WellFoundedLT.induction with
  | _ i ih =>
  obtain ⟨hii, hdom⟩ := hA i
  have hpos : 0 < |A i i| := abs_pos.2 hii
  have hM : 0 ≤ M := (abs_nonneg _).trans (hx i)
  have hρ0 : 0 ≤ ρ := by
    have : 0 ≤ ρ * |A i i| := (sum_nonneg fun j _ => abs_nonneg _).trans hdom
    exact nonneg_of_mul_nonneg_left this hpos
  have key : A i i * (x' i - xs i) = -(∑ j ∈ univ.filter (· < i), A i j * (x' j - xs j)) -
      ∑ j ∈ univ.filter (i < ·), A i j * (x j - xs j) := by
    rw [mul_sub, hgs i, solves_split A b hs i, sum_erase_eq]
    simp only [mul_sub, sum_sub_distrib]
    ring
  have h1 := abs_sum_le A i (univ.filter (· < i)) (fun j => x' j - xs j) (ρ * M)
    (fun j hj => ih j (mem_filter.1 hj).2)
  have h2 := abs_sum_le A i (univ.filter (i < ·)) (fun j => x j - xs j) M (fun j _ => hx j)
  have hρM : ρ * M ≤ M := by nlinarith
  have hsum := sum_erase_eq i (fun j => |A i j|)
  have hle : |A i i| * |x' i - xs i| ≤ ρ * |A i i| * M := by
    rw [← abs_mul, key]
    calc |-(∑ j ∈ univ.filter (· < i), A i j * (x' j - xs j)) -
          ∑ j ∈ univ.filter (i < ·), A i j * (x j - xs j)|
        ≤ |∑ j ∈ univ.filter (· < i), A i j * (x' j - xs j)| +
          |∑ j ∈ univ.filter (i < ·), A i j * (x j - xs j)| := by
          refine (abs_sub _ _).trans ?_
          rw [abs_neg]
      _ ≤ (∑ j ∈ univ.filter (· < i), |A i j|) * (ρ * M) +
          (∑ j ∈ univ.filter (i < ·), |A i j|) * M := add_le_add h1 h2
      _ ≤ (∑ j ∈ univ.filter (· < i), |A i j|) * M +
          (∑ j ∈ univ.filter (i < ·), |A i j|) * M := by
          gcongr
          exact sum_nonneg fun j _ => abs_nonneg _
      _ = (∑ j ∈ univ.erase i, |A i j|) * M := by rw [hsum]; ring
      _ ≤ ρ * |A i i| * M := mul_le_mul_of_nonneg_right hdom hM
  have : |A i i| * |x' i - xs i| ≤ |A i i| * (ρ * M) := by linarith
  exact le_of_mul_le_mul_left this hpos

/-- **Geometric convergence.**  If `x_{k+1}` is a Gauss–Seidel sweep of `x_k` for all `k`, then
`|x_k(i) - x*_i| ≤ ρ^k M₀`. -/
theorem iterate_error_le {ρ M : ℝ} (hρ : ρ ≤ 1) (hA : DiagDom A ρ) {xs : Fin n → ℝ}
    (hs : Solves A b xs) (x : ℕ → Fin n → ℝ) (hgs : ∀ k, IsSweep A b (x k) (x (k + 1)))
    (h0 : ∀ j, |x 0 j - xs j| ≤ M) (k : ℕ) (i : Fin n) : |x k i - xs i| ≤ ρ ^ k * M := by
  induction k generalizing i with
  | zero => simpa using h0 i
  | succ k ih =>
    rw [pow_succ, mul_comm (ρ ^ k) ρ, mul_assoc]
    exact error_le A b hρ hA hs (hgs k) ih i

end GaussSeidel
