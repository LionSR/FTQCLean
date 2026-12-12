/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Growth factor of Gaussian elimination with partial pivoting

One step of Gaussian elimination on a matrix `a` uses the pivot entry `a p c`.  It updates every
row `i ≠ p` by `a' i j = a i j - lᵢ a p j` with multiplier `lᵢ = a i c / a p c`.  *Partial
pivoting* chooses `p` so that `|a p c|` is maximal in column `c`, which forces `|lᵢ| ≤ 1`.

* `step_col_eq_zero`: the step eliminates column `c` below the pivot.
* `abs_mult_le_one`: partial pivoting gives multipliers of modulus at most `1`.
* `step_abs_le`: hence every entry at most doubles, `max |a'| ≤ 2 max |a|`.
* `iterate_abs_le`: after `k` steps the entries are bounded by `2^k max |a|`.  So the growth
  factor of partial pivoting is at most `2^{n-1}` (Wilkinson), and this bound is attained.
-/

namespace PivotingGrowth

variable {ι κ : Type*} [DecidableEq ι]

/-- One elimination step with pivot `(p, c)`; the pivot row is unchanged. -/
noncomputable def step (a : ι → κ → ℝ) (p : ι) (c : κ) : ι → κ → ℝ :=
  fun i j => if i = p then a i j else a i j - a i c / a p c * a p j

theorem step_col_eq_zero (a : ι → κ → ℝ) {p : ι} {c : κ} (hpc : a p c ≠ 0) {i : ι}
    (hi : i ≠ p) : step a p c i c = 0 := by
  simp only [step, hi, ↓reduceIte, div_mul_cancel₀ _ hpc, sub_self]

omit [DecidableEq ι] in
theorem abs_mult_le_one (a : ι → κ → ℝ) {p : ι} {c : κ} (hpc : a p c ≠ 0)
    (hpiv : ∀ i, |a i c| ≤ |a p c|) (i : ι) : |a i c / a p c| ≤ 1 := by
  rw [abs_div, div_le_one (abs_pos.2 hpc)]
  exact hpiv i

/-- **One step at most doubles the entries.** -/
theorem step_abs_le (a : ι → κ → ℝ) {p : ι} {c : κ} (hpc : a p c ≠ 0)
    (hpiv : ∀ i, |a i c| ≤ |a p c|) {M : ℝ} (hM : ∀ i j, |a i j| ≤ M) (i : ι) (j : κ) :
    |step a p c i j| ≤ 2 * M := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM i j)
  unfold step
  split_ifs
  · linarith [hM i j]
  · have hl := abs_mult_le_one a hpc hpiv i
    calc |a i j - a i c / a p c * a p j| ≤ |a i j| + |a i c / a p c * a p j| := abs_sub _ _
      _ ≤ M + 1 * M := by
          rw [abs_mul]
          exact add_le_add (hM i j) (mul_le_mul hl (hM p j) (abs_nonneg _) zero_le_one)
      _ = 2 * M := by ring

/-- **Growth bound**: if each of `k` steps uses partial pivoting, the entries grow by at most
`2^k`. -/
theorem iterate_abs_le (a : ℕ → ι → κ → ℝ) (p : ℕ → ι) (c : ℕ → κ)
    (hstep : ∀ t, a (t + 1) = step (a t) (p t) (c t)) (hpc : ∀ t, a t (p t) (c t) ≠ 0)
    (hpiv : ∀ t i, |a t i (c t)| ≤ |a t (p t) (c t)|) {M : ℝ} (hM : ∀ i j, |a 0 i j| ≤ M)
    (k : ℕ) (i : ι) (j : κ) : |a k i j| ≤ 2 ^ k * M := by
  induction k generalizing i j with
  | zero => simpa using hM i j
  | succ k ih =>
    rw [hstep k, pow_succ, mul_comm (2 ^ k : ℝ) 2, mul_assoc]
    exact step_abs_le (a k) (hpc k) (hpiv k) ih i j

end PivotingGrowth
