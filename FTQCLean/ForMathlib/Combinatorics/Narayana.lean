/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Combinatorics.Enumerative.Catalan.Basic
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Tactic.LinearCombination

/-!
# Narayana numbers

The Narayana number `N(n+1, k+1) = C(n+1,k+1) C(n+1,k) / (n+1)` counts Dyck paths of semilength
`n+1` with `k+1` peaks.  We index it as `narayana n k` (so that no side conditions are needed) and
prove:

* `mul_narayana` : `(n+1) * narayana n k = C(n+1,k+1) * C(n+1,k)` (the division is exact);
* `succ_mul_narayana` : `(k+1) * narayana n k = C(n,k) * C(n+1,k)`;
* `narayana_eq_sub` : `narayana n k = C(n,k) C(n+1,k+1) - C(n+1,k) C(n,k+1)`;
* `narayana_symm` : `narayana n (n - k) = narayana n k`;
* `sum_narayana` : the row sums are the Catalan numbers,
  `∑_{k ≤ n} narayana n k = catalan (n+1)`.
-/

namespace FTQCLean.Narayana

open Finset

/-- The Narayana number `N(n+1, k+1)`. -/
def narayana (n k : ℕ) : ℕ := (n + 1).choose (k + 1) * (n + 1).choose k / (n + 1)

/-- The key integer identity behind the exactness of the division. -/
theorem key (n k : ℕ) :
    (n + 1) * (n.choose k * (n + 1).choose (k + 1)) =
      (n + 1) * ((n + 1).choose k * n.choose (k + 1)) +
        (n + 1).choose (k + 1) * (n + 1).choose k := by
  rcases lt_or_ge n k with hk | hk
  · rw [Nat.choose_eq_zero_of_lt hk, Nat.choose_eq_zero_of_lt (by omega : n + 1 < k + 1),
      Nat.choose_eq_zero_of_lt (by omega : n < k + 1)]
    simp
  have h1 := Nat.choose_mul_succ_eq n k
  have h2 := Nat.choose_succ_right_eq n k
  rw [Nat.choose_succ_succ' n k]
  set a := n.choose k
  set b := n.choose (k + 1)
  set c := (n + 1).choose k
  have h1' : (a : ℤ) * (n + 1) = c * ((n : ℤ) + 1 - k) := by
    have := congrArg (fun x : ℕ => (x : ℤ)) h1
    push_cast [Nat.sub_add_comm hk, Nat.cast_sub hk] at this
    linear_combination this
  have h2' : (b : ℤ) * (k + 1) = a * ((n : ℤ) - k) := by
    have := congrArg (fun x : ℕ => (x : ℤ)) h2
    push_cast [Nat.cast_sub hk] at this
    linear_combination this
  have hpos : ((n : ℤ) + 1 - k) ≠ 0 := by
    have : (k : ℤ) ≤ n := by exact_mod_cast hk
    omega
  have hE : (((n : ℤ) + 1) * (a * (a + b)) -
      (((n : ℤ) + 1) * (c * b) + (a + b) * c)) * ((n : ℤ) + 1 - k) = 0 := by
    linear_combination (↑a + ↑b + (↑n + 1) * ↑b) * h1' - (↑n + 1) * ↑a * h2'
  have hZ : ((n : ℤ) + 1) * (a * (a + b)) = ((n : ℤ) + 1) * (c * b) + (a + b) * c := by
    have := (mul_eq_zero.mp hE).resolve_right hpos
    linear_combination this
  exact_mod_cast hZ

theorem dvd (n k : ℕ) : n + 1 ∣ (n + 1).choose (k + 1) * (n + 1).choose k := by
  have h := key n k
  refine ⟨n.choose k * (n + 1).choose (k + 1) - (n + 1).choose k * n.choose (k + 1), ?_⟩
  rw [Nat.mul_sub]
  omega

/-- The division defining `narayana` is exact. -/
theorem mul_narayana (n k : ℕ) :
    (n + 1) * narayana n k = (n + 1).choose (k + 1) * (n + 1).choose k :=
  Nat.mul_div_cancel' (dvd n k)

theorem narayana_eq_sub (n k : ℕ) :
    narayana n k = n.choose k * (n + 1).choose (k + 1) - (n + 1).choose k * n.choose (k + 1) := by
  have h := key n k
  have h' := mul_narayana n k
  have : (n + 1) * narayana n k =
      (n + 1) * (n.choose k * (n + 1).choose (k + 1) - (n + 1).choose k * n.choose (k + 1)) := by
    rw [Nat.mul_sub]
    omega
  exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos n) this

theorem succ_mul_narayana (n k : ℕ) :
    (k + 1) * narayana n k = n.choose k * (n + 1).choose k := by
  have h := mul_narayana n k
  have h2 := Nat.add_one_mul_choose_eq n k
  apply Nat.eq_of_mul_eq_mul_left (Nat.succ_pos n)
  calc (n + 1) * ((k + 1) * narayana n k) = (k + 1) * ((n + 1) * narayana n k) := by ring
    _ = (n + 1).choose (k + 1) * (k + 1) * (n + 1).choose k := by rw [h]; ring
    _ = (n + 1) * (n.choose k * (n + 1).choose k) := by rw [← h2]; ring

theorem narayana_eq_zero {n k : ℕ} (h : n < k) : narayana n k = 0 := by
  rw [narayana, Nat.choose_eq_zero_of_lt (by omega : n + 1 < k + 1)]
  simp

@[simp] theorem narayana_zero_right (n : ℕ) : narayana n 0 = 1 := by
  simp [narayana]

@[simp] theorem narayana_self (n : ℕ) : narayana n n = 1 := by
  simp [narayana, Nat.choose_succ_self_right]

theorem narayana_symm {n k : ℕ} (hk : k ≤ n) : narayana n (n - k) = narayana n k := by
  rw [narayana, narayana, show n - k + 1 = n + 1 - k by omega,
    Nat.choose_symm (by omega : k ≤ n + 1),
    show n - k = n + 1 - (k + 1) by omega, Nat.choose_symm (by omega : k + 1 ≤ n + 1), mul_comm]

/-- `C(2m, m+1) = m · catalan m`. -/
theorem choose_succ_eq_mul_catalan (m : ℕ) : (2 * m).choose (m + 1) = m * catalan m := by
  have h1 := Nat.choose_succ_right_eq (2 * m) m
  have h2 := succ_mul_catalan_eq_centralBinom m
  rw [Nat.centralBinom] at h2
  apply Nat.eq_of_mul_eq_mul_right (by omega : 0 < m + 1)
  rw [h1, show 2 * m - m = m by omega, ← h2]
  ring

/-- Vandermonde for the Narayana row. -/
theorem sum_choose_mul_choose (n : ℕ) :
    ∑ k ∈ range (n + 1), (n + 1).choose (k + 1) * (n + 1).choose k =
      (2 * (n + 1)).choose (n + 2) := by
  rw [show 2 * (n + 1) = (n + 1) + (n + 1) by ring, Nat.add_choose_eq,
    Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => (n + 1).choose i * (n + 1).choose j)]
  conv_rhs => rw [sum_range_succ', sum_range_succ]
  simp only [Nat.choose_zero_right,
    Nat.choose_eq_zero_of_lt (by omega : n + 1 < n + 2), zero_mul, add_zero]
  rw [Nat.sub_zero, Nat.choose_eq_zero_of_lt (by omega : n + 1 < n + 2), mul_zero, add_zero]
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  rw [show n + 2 - (i + 1) = n + 1 - i by omega, Nat.choose_symm (by omega : i ≤ n + 1)]

/-- **Row sums of the Narayana triangle are Catalan numbers.** -/
theorem sum_narayana (n : ℕ) : ∑ k ∈ range (n + 1), narayana n k = catalan (n + 1) := by
  apply Nat.eq_of_mul_eq_mul_left (Nat.succ_pos n)
  rw [mul_sum]
  simp_rw [mul_narayana]
  rw [sum_choose_mul_choose, choose_succ_eq_mul_catalan]

end FTQCLean.Narayana
