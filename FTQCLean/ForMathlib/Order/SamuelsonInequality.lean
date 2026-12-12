/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic

/-!
# Samuelson's and Szőkefalvi Nagy's inequalities

For reals `x₁, …, x_n` with mean `m`:

* `samuelson_centred`: if `∑ yᵢ = 0` then `n y_j² ≤ (n - 1) ∑ yᵢ²`;
* `samuelson`: **Samuelson's inequality** `n (x_j - m)² ≤ (n - 1) ∑ᵢ (xᵢ - m)²`, i.e. every
  sample lies within `√(n - 1)` population standard deviations of the mean;
* `laguerre`: if `∑ xᵢ = A` and `∑ xᵢ² = B`, then `(n x_j - A)² ≤ (n - 1)(n B - A²)` — applied to
  the roots of a real-rooted polynomial this is Laguerre's bound on its roots;
* `nagy`: **Szőkefalvi Nagy's inequality** `(x_p - x_q)² ≤ 2 ∑ᵢ (xᵢ - c)²` for `p ≠ q` and any
  `c`; with `c = m` it says the population variance is at least `(max - min)² / (2n)`.

## References
* P. A. Samuelson, *How deviant can you be?*, J. Amer. Statist. Assoc. 63 (1968).
* J. v. Szőkefalvi Nagy, *Über algebraische Gleichungen mit lauter reellen Wurzeln* (1918).
-/

open Finset

namespace Samuelson

variable {n : ℕ}

/-- Samuelson's inequality for centred data. -/
theorem samuelson_centred (y : Fin n → ℝ) (hy : ∑ i, y i = 0) (j : Fin n) :
    n * y j ^ 2 ≤ (n - 1) * ∑ i, y i ^ 2 := by
  have hsplit : ∑ i, y i = y j + ∑ i ∈ univ.erase j, y i := (add_sum_erase _ _ (mem_univ j)).symm
  have hsplit2 : ∑ i, y i ^ 2 = y j ^ 2 + ∑ i ∈ univ.erase j, y i ^ 2 :=
    (add_sum_erase _ _ (mem_univ j)).symm
  have hrest : ∑ i ∈ univ.erase j, y i = -y j := by linarith
  have hcs := sq_sum_le_card_mul_sum_sq (s := univ.erase j) (f := y)
  rw [hrest, card_erase_of_mem (mem_univ j), card_univ, Fintype.card_fin] at hcs
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (by rintro rfl; exact j.elim0)
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hn]; simp
  rw [hcast, neg_sq] at hcs
  rw [hsplit2]
  nlinarith [sq_nonneg (y j)]

/-- **Samuelson's inequality.** -/
theorem samuelson (x : Fin n → ℝ) (j : Fin n) :
    n * (x j - (∑ i, x i) / n) ^ 2 ≤ (n - 1) * ∑ i, (x i - (∑ i, x i) / n) ^ 2 := by
  apply samuelson_centred (fun i => x i - (∑ i, x i) / n)
  have hn : (n : ℝ) ≠ 0 := by
    have : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; exact j.elim0)
    exact_mod_cast this.ne'
  simp only [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

/-- **Laguerre's bound**: from the first two power sums. -/
theorem laguerre (x : Fin n → ℝ) (j : Fin n) :
    (n * x j - ∑ i, x i) ^ 2 ≤ (n - 1) * (n * ∑ i, x i ^ 2 - (∑ i, x i) ^ 2) := by
  have hn : (n : ℝ) ≠ 0 := by
    have : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; exact j.elim0)
    exact_mod_cast this.ne'
  have h := samuelson x j
  set A := ∑ i, x i
  have hvar : ∑ i, (x i - A / n) ^ 2 = ∑ i, x i ^ 2 - A ^ 2 / n := by
    have : ∀ i, (x i - A / n) ^ 2 = x i ^ 2 - 2 * (A / n) * x i + (A / n) ^ 2 := fun i => by ring
    simp only [this, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring
  rw [hvar] at h
  have e1 : (n * x j - A) ^ 2 = n * (n * (x j - A / n) ^ 2) := by field_simp
  have e2 : (n - 1) * (n * ∑ i, x i ^ 2 - A ^ 2) =
      n * ((n - 1) * (∑ i, x i ^ 2 - A ^ 2 / n)) := by field_simp
  rw [e1, e2]
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  exact mul_le_mul_of_nonneg_left h hn0

/-- **Szőkefalvi Nagy's inequality.** -/
theorem nagy (x : Fin n → ℝ) (c : ℝ) {p q : Fin n} (hpq : p ≠ q) :
    (x p - x q) ^ 2 ≤ 2 * ∑ i, (x i - c) ^ 2 := by
  have h2 : (x p - c) ^ 2 + (x q - c) ^ 2 ≤ ∑ i, (x i - c) ^ 2 := by
    have := sum_le_sum_of_subset_of_nonneg (s := {p, q}) (t := univ) (f := fun i => (x i - c) ^ 2)
      (subset_univ _) (fun i _ _ => sq_nonneg _)
    rw [sum_pair hpq] at this
    exact this
  nlinarith [sq_nonneg (x p + x q - 2 * c)]

end Samuelson
