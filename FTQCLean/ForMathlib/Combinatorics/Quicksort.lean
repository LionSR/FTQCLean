/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Expected number of comparisons of randomized quicksort

With a uniformly random pivot, sorting `n` distinct keys costs `n - 1` comparisons for the
partition plus the recursive costs on parts of sizes `i` and `n - 1 - i`, `i` uniform in
`{0, …, n - 1}`. By symmetry the expected cost `C n` satisfies
`C n = n - 1 + (2 / n) ∑_{i < n} C i`.

* `Quicksort.sum_closed`: `∑_{i<n} (2 (i + 1) H_i - 4 i) = n (n + 1) H_n - n (5 n - 1) / 2`;
* `Quicksort.cost_eq`: **`C n = 2 (n + 1) H_n - 4 n`** (`H_n` the harmonic number);
* `Quicksort.cost_le`: `C n ≤ 2 (n + 1) (1 + log n)`, i.e. `O(n log n)`.

**Quickselect** recurses only into the part containing the sought rank; in the worst case for
the rank this is the larger part, so the expected cost `T n` satisfies
`T (n + 1) = n + (1 / (n + 1)) ∑_{i ≤ n} T (max i (n - i))`.

* `Quicksort.four_mul_sumMax_le`: `4 ∑_{i ≤ n} max i (n - i) ≤ 3 (n + 1)²`;
* `Quicksort.select_le`: **`T n ≤ 4 n`** — selection in expected linear time.
-/

open Finset

namespace Quicksort

/-- Expected number of comparisons of randomized quicksort on `n` keys. -/
noncomputable def cost : ℕ → ℝ
  | 0 => 0
  | n + 1 => n + 2 / (n + 1 : ℝ) * ∑ i : Fin (n + 1), cost i

/-- The harmonic numbers, as reals. -/
noncomputable def H (n : ℕ) : ℝ := harmonic n

theorem H_succ (n : ℕ) : H (n + 1) = H n + 1 / (n + 1) := by
  simp [H, harmonic_succ]

/-- The closed form. -/
noncomputable def f (n : ℕ) : ℝ := 2 * (n + 1) * H n - 4 * n

theorem sum_closed (n : ℕ) :
    ∑ i ∈ range n, f i = n * (n + 1) * H n - n * (5 * n - 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, f, H_succ]
    push_cast
    field_simp
    ring

theorem cost_succ (n : ℕ) : cost (n + 1) = n + 2 / (n + 1 : ℝ) * ∑ i ∈ range (n + 1), cost i := by
  rw [cost, Fin.sum_univ_eq_sum_range (fun i => cost i)]

/-- **Expected quicksort cost**: `C n = 2 (n + 1) H_n - 4 n`. -/
theorem cost_eq (n : ℕ) : cost n = f n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => simp [cost, f, H]
    | n + 1 =>
      rw [cost_succ, sum_congr rfl fun i hi => ih i (mem_range.mp hi), sum_closed, f, H_succ]
      push_cast
      field_simp
      ring

/-- **`O(n log n)`**: `C n ≤ 2 (n + 1) (1 + log n)`. -/
theorem cost_le (n : ℕ) : cost n ≤ 2 * (n + 1) * (1 + Real.log n) := by
  rw [cost_eq, f]
  have h : H n ≤ 1 + Real.log n := harmonic_le_one_add_log n
  have : (0 : ℝ) ≤ 2 * (n + 1) := by positivity
  nlinarith [Nat.cast_nonneg (α := ℝ) n]

/-! ### Quickselect -/

/-- Expected comparisons of quickselect when the sought rank always lies in the larger part. -/
noncomputable def select : ℕ → ℝ
  | 0 => 0
  | n + 1 => n + 1 / (n + 1 : ℝ) * ∑ i : Fin (n + 1),
      have : max (i : ℕ) (n - i) < n + 1 := by have := i.isLt; omega
      select (max (i : ℕ) (n - i))

/-- `∑_{i ≤ n} max i (n - i)`. -/
def sumMax (n : ℕ) : ℕ := ∑ i ∈ range (n + 1), max i (n - i)

theorem sumMax_add_two (n : ℕ) : sumMax (n + 2) = sumMax n + 3 * n + 5 := by
  simp only [sumMax]
  rw [sum_range_succ', sum_range_succ]
  have : ∀ i ∈ range (n + 1), max (i + 1) (n + 2 - (i + 1)) = max i (n - i) + 1 :=
    fun i hi => by have := mem_range.mp hi; omega
  rw [sum_congr rfl this, sum_add_distrib]
  simp
  omega

theorem four_mul_sumMax_le : ∀ n, 4 * sumMax n ≤ 3 * (n + 1) ^ 2
  | 0 => by simp [sumMax]
  | 1 => by simp [sumMax, sum_range_succ]
  | n + 2 => by
    rw [sumMax_add_two]
    have := four_mul_sumMax_le n
    nlinarith

/-- **Quickselect runs in expected linear time**: `T n ≤ 4 n`. -/
theorem select_le (n : ℕ) : select n ≤ 4 * n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => simp [select]
    | n + 1 =>
      rw [select]
      have hb : ∑ i : Fin (n + 1), select (max (i : ℕ) (n - i)) ≤ 4 * (sumMax n : ℝ) := by
        rw [sumMax, Nat.cast_sum, mul_sum, ← Fin.sum_univ_eq_sum_range
          (fun i => (4 : ℝ) * ((max i (n - i) : ℕ) : ℝ))]
        refine sum_le_sum fun i _ => ?_
        have := i.isLt
        exact ih _ (by omega)
      have h4 : (4 * sumMax n : ℝ) ≤ 3 * (n + 1) ^ 2 := by exact_mod_cast four_mul_sumMax_le n
      have hn : (0 : ℝ) < n + 1 := by positivity
      have : 1 / (n + 1 : ℝ) * ∑ i : Fin (n + 1), select (max (i : ℕ) (n - i)) ≤ 3 * (n + 1) := by
        rw [one_div, inv_mul_le_iff₀ hn]
        nlinarith
      push_cast
      linarith

end Quicksort
