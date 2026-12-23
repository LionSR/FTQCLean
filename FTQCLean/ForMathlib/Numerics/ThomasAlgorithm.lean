/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# The Thomas algorithm for tridiagonal systems

The tridiagonal system `aᵢ x_{i-1} + bᵢ xᵢ + cᵢ x_{i+1} = dᵢ` (`0 ≤ i < n`, with `x_{-1}` and
`x_n` absent) is solved by Gaussian elimination without pivoting:

* forward sweep: pivots `p₀ = b₀`, `p_{i+1} = b_{i+1} - a_{i+1} c'ᵢ`, multipliers
  `c'ᵢ = cᵢ / pᵢ`, and `d'₀ = d₀ / b₀`, `d'_{i+1} = (d_{i+1} - a_{i+1} d'ᵢ) / p_{i+1}`;
* back substitution: `x_{n-1} = d'_{n-1}`, `xᵢ = d'ᵢ - c'ᵢ x_{i+1}`.

Results:

* `stable` (**stability under diagonal dominance**): if `|aᵢ| + |cᵢ| ≤ |bᵢ|` and `|aᵢ| < |bᵢ|`
  for all `i`, then every pivot satisfies `|pᵢ| ≥ |bᵢ| - |aᵢ| > 0` and every multiplier
  `|c'ᵢ| ≤ 1`, so the elimination never breaks down and no growth occurs;
* `solve_correct`: whenever the pivots are nonzero, the computed `x` solves the system.

The algorithm costs `O(n)` operations, against `O(n³)` for dense elimination.

## References

* L. H. Thomas, *Elliptic problems in linear difference equations over a network*, Watson
  Sci. Comput. Lab. Report, Columbia University (1949).
* N. J. Higham, *Accuracy and Stability of Numerical Algorithms*, 2nd ed., SIAM (2002), §9.6.
-/

namespace ThomasAlgorithm

variable (a b c d : ℕ → ℝ)

/-- The modified super-diagonal `c'ᵢ`. -/
noncomputable def cp : ℕ → ℝ
  | 0 => c 0 / b 0
  | i + 1 => c (i + 1) / (b (i + 1) - a (i + 1) * cp i)

/-- The pivots `pᵢ`. -/
noncomputable def piv : ℕ → ℝ
  | 0 => b 0
  | i + 1 => b (i + 1) - a (i + 1) * cp a b c i

/-- The modified right-hand side `d'ᵢ`. -/
noncomputable def dp : ℕ → ℝ
  | 0 => d 0 / b 0
  | i + 1 => (d (i + 1) - a (i + 1) * dp i) / piv a b c (i + 1)

lemma cp_eq (i : ℕ) : cp a b c i = c i / piv a b c i := by
  cases i <;> rfl

/-- Back substitution: `xᵢ = d'ᵢ - c'ᵢ x_{i+1}` for `i < n`, and `xᵢ = 0` for `i ≥ n`. -/
noncomputable def solve (n : ℕ) (i : ℕ) : ℝ :=
  if i < n then dp a b c d i - cp a b c i * solve n (i + 1) else 0
termination_by n - i

lemma solve_of_lt {n i : ℕ} (h : i < n) :
    solve a b c d n i = dp a b c d i - cp a b c i * solve a b c d n (i + 1) := by
  rw [solve]; simp [h]

lemma solve_of_ge {n i : ℕ} (h : n ≤ i) : solve a b c d n i = 0 := by
  rw [solve]; simp [show ¬i < n by omega]

/-- **Stability**: under diagonal dominance, pivots are bounded away from zero and the
multipliers are bounded by one. -/
theorem stable (hdom : ∀ i, |a i| + |c i| ≤ |b i|) (hstrict : ∀ i, |a i| < |b i|) (i : ℕ) :
    |b i| - |a i| ≤ |piv a b c i| ∧ |cp a b c i| ≤ 1 := by
  have key : ∀ i, |b i| - |a i| ≤ |piv a b c i| → |cp a b c i| ≤ 1 := fun i h => by
    have hp : 0 < |piv a b c i| := by linarith [hstrict i]
    rw [cp_eq, abs_div, div_le_one hp]
    linarith [hdom i]
  induction i with
  | zero =>
    have h : |b 0| - |a 0| ≤ |piv a b c 0| := by
      simp only [piv]; linarith [abs_nonneg (a 0)]
    exact ⟨h, key 0 h⟩
  | succ i ih =>
    have h : |b (i + 1)| - |a (i + 1)| ≤ |piv a b c (i + 1)| := by
      simp only [piv]
      have h1 := abs_sub_abs_le_abs_sub (b (i + 1)) (a (i + 1) * cp a b c i)
      rw [abs_mul] at h1
      have h2 : |a (i + 1)| * |cp a b c i| ≤ |a (i + 1)| :=
        mul_le_of_le_one_right (abs_nonneg _) ih.2
      linarith
    exact ⟨h, key (i + 1) h⟩

/-- Under diagonal dominance every pivot is nonzero. -/
theorem piv_ne_zero (hdom : ∀ i, |a i| + |c i| ≤ |b i|) (hstrict : ∀ i, |a i| < |b i|)
    (i : ℕ) : piv a b c i ≠ 0 := by
  have := (stable a b c hdom hstrict i).1
  intro h
  rw [h, abs_zero] at this
  linarith [hstrict i]

/-- **Correctness of the Thomas algorithm**: with nonzero pivots, the back-substituted `x`
satisfies every equation of the tridiagonal system. -/
theorem solve_correct (n : ℕ) (hp : ∀ i, piv a b c i ≠ 0) {i : ℕ} (hi : i < n) :
    (if i = 0 then 0 else a i * solve a b c d n (i - 1)) + b i * solve a b c d n i +
      c i * solve a b c d n (i + 1) = d i := by
  set x := solve a b c d n
  have hx : x i = dp a b c d i - cp a b c i * x (i + 1) := solve_of_lt a b c d hi
  have hc : piv a b c i * cp a b c i = c i := by
    rw [cp_eq]; field_simp [hp i]
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · simp only [↓reduceIte, zero_add]
    have hd : piv a b c 0 * dp a b c d 0 = d 0 := by
      have h0 : b 0 ≠ 0 := hp 0
      simp only [dp, piv]; field_simp
    have hb : piv a b c 0 = b 0 := rfl
    rw [← hb]
    linear_combination piv a b c 0 * hx + hd - x 1 * hc
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    have hxj : x j = dp a b c d j - cp a b c j * x (j + 1) := solve_of_lt a b c d (by omega)
    have hd : piv a b c (j + 1) * dp a b c d (j + 1) = d (j + 1) - a (j + 1) * dp a b c d j := by
      simp only [dp]; field_simp [hp (j + 1)]
    have hb : piv a b c (j + 1) = b (j + 1) - a (j + 1) * cp a b c j := rfl
    linear_combination piv a b c (j + 1) * hx + hd - x (j + 2) * hc +
      a (j + 1) * hxj - x (j + 1) * hb

end ThomasAlgorithm
