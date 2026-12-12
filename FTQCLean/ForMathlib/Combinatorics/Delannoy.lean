/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Delannoy numbers

The Delannoy number `D(m, n)` counts the lattice paths from `(0, 0)` to `(m, n)` with steps
`(1, 0)`, `(0, 1)` and `(1, 1)`. Sorting by the last step gives the recurrence
`D(m+1, n+1) = D(m, n+1) + D(m+1, n) + D(m, n)` with `D(0, n) = D(m, 0) = 1`, which is the
definition used here.

## Main results

* `Delannoy.delannoy_eq_sum`: `D(m, n) = ∑ₖ C(m, k) C(n, k) 2ᵏ`.
* `Delannoy.delannoy_symm`: `D(m, n) = D(n, m)`.
* `Delannoy.delannoy_one_left`: `D(1, n) = 2 n + 1`.

## References

* H. Delannoy, *Emploi de l'échiquier pour la résolution de certains problèmes de probabilités*,
  Assoc. Franç. Avance. Sci. 24 (1895), 70–90.
* C. Banderier, S. Schwer, *Why Delannoy numbers?*, J. Statist. Plann. Inference 135 (2005).
-/

open Finset

namespace Delannoy

/-- The Delannoy numbers, by their recurrence. -/
def delannoy : ℕ → ℕ → ℕ
  | 0, _ => 1
  | _ + 1, 0 => 1
  | m + 1, n + 1 => delannoy m (n + 1) + delannoy (m + 1) n + delannoy m n

@[simp] lemma delannoy_zero_left (n : ℕ) : delannoy 0 n = 1 := by
  rw [delannoy]

@[simp] lemma delannoy_zero_right (m : ℕ) : delannoy m 0 = 1 := by
  cases m <;> rw [delannoy]

lemma delannoy_succ_succ (m n : ℕ) :
    delannoy (m + 1) (n + 1) = delannoy m (n + 1) + delannoy (m + 1) n + delannoy m n := by
  rw [delannoy]

/-- The truncated sum `∑_{k < N} C(m, k) C(n, k) 2ᵏ`. -/
def G (m n N : ℕ) : ℕ := ∑ k ∈ range N, m.choose k * n.choose k * 2 ^ k

lemma G_eq {m n N : ℕ} (hN : m + 1 ≤ N) : G m n N = G m n (m + 1) := by
  unfold G
  refine (sum_subset (range_subset_range.2 hN) fun k _ hk => ?_).symm
  rw [Nat.choose_eq_zero_of_lt (by simp at hk; omega)]
  simp

lemma G_succ (m n N : ℕ) :
    G m n (N + 1) = ∑ k ∈ range N, m.choose (k + 1) * n.choose (k + 1) * 2 ^ (k + 1) + 1 := by
  rw [G, sum_range_succ']
  simp

/-- The closed formula satisfies the Delannoy recurrence. -/
theorem G_rec (m n : ℕ) :
    G (m + 1) (n + 1) (m + 2) = G m (n + 1) (m + 1) + G (m + 1) n (m + 2) + G m n (m + 1) := by
  have a1 : G (m + 1) (n + 1) (m + 2) = G (m + 1) (n + 1) (m + 3) := (G_eq (by omega)).symm
  have a2 : G m (n + 1) (m + 1) = G m (n + 1) (m + 3) := (G_eq (by omega)).symm
  have a3 : G (m + 1) n (m + 2) = G (m + 1) n (m + 3) := (G_eq (by omega)).symm
  have a4 : G m n (m + 1) = G m n (m + 3) := (G_eq (by omega)).symm
  rw [a1, a2, a3, a4]
  have e5 : ∑ k ∈ range (m + 2), m.choose k * n.choose k * 2 ^ (k + 1) = 2 * G m n (m + 3) := by
    have b : G m n (m + 3) = G m n (m + 2) := (G_eq (by omega)).trans (G_eq (by omega)).symm
    rw [b, G, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    ring
  rw [G_succ, G_succ, G_succ, G_succ (m := m) (n := n)] at *
  simp only [Nat.choose_succ_succ', add_mul, mul_add, sum_add_distrib]
  omega

/-- **The closed formula.** `D(m, n) = ∑ₖ C(m, k) C(n, k) 2ᵏ`. -/
theorem delannoy_eq_G (m n : ℕ) : delannoy m n = G m n (m + 1) := by
  induction m generalizing n with
  | zero => simp [G]
  | succ m ih =>
    induction n with
    | zero =>
      rw [delannoy_zero_right, G_succ]
      simp
    | succ n ihn =>
      rw [delannoy_succ_succ, ih, ihn, ih, G_rec]

theorem delannoy_eq_sum (m n : ℕ) :
    delannoy m n = ∑ k ∈ range (m + 1), m.choose k * n.choose k * 2 ^ k :=
  delannoy_eq_G m n

/-- **Symmetry.** `D(m, n) = D(n, m)`. -/
theorem delannoy_symm (m n : ℕ) : delannoy m n = delannoy n m := by
  have a1 : G m n (m + 1) = G m n (m + n + 1) := (G_eq (by omega)).symm
  have a2 : G n m (n + 1) = G n m (m + n + 1) := (G_eq (by omega)).symm
  rw [delannoy_eq_G, delannoy_eq_G, a1, a2, G, G]
  refine sum_congr rfl fun k _ => ?_
  ring

/-- `D(1, n) = 2 n + 1`. -/
theorem delannoy_one_left (n : ℕ) : delannoy 1 n = 2 * n + 1 := by
  rw [delannoy_eq_sum]
  simp [sum_range_succ]
  ring

end Delannoy
