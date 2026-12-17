/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

/-!
# Farey neighbours, mediants and Ford circles

Two fractions `a/b < c/d` (with `b, d > 0`) are **Farey neighbours** if `bc - ad = 1`.

* `mediant_between`: the mediant `(a + c)/(b + d)` lies strictly between `a/b` and `c/d`;
* `mediant_neighbours`: it is a Farey neighbour of both;
* `between_eq`: **Stern–Brocot structure.** Every fraction `p/q` strictly between neighbours
  `a/b < c/d` is `p = λ a + μ c`, `q = λ b + μ d` for integers `λ, μ ≥ 1`;
* `denom_ge`: consequently `q ≥ b + d`: the mediant is the fraction with the smallest denominator
  in the interval;
* `no_between_of_le`: neighbours with denominators `≤ n` and `b + d > n` are consecutive in the
  Farey sequence `F_n`;
* `ford_dist`, `ford_disjoint`, `ford_tangent_iff`: **Ford circles.** The circle of radius
  `1/(2q²)` tangent to the real line at `p/q` and that of `r/s` satisfy
  `|O₁O₂|² - (ρ₁ + ρ₂)² = ((ps - rq)² - 1) / (q² s²)`, so distinct Ford circles never overlap,
  and they are tangent exactly when the fractions are Farey neighbours (`|ps - rq| = 1`).

## References

* G. H. Hardy and E. M. Wright, *An Introduction to the Theory of Numbers*, Ch. III.
* L. R. Ford, *Fractions*, Amer. Math. Monthly 45 (1938).
-/

namespace FareyFord

/-- The mediant lies strictly between (cross-multiplied form). -/
theorem mediant_between {a b c d : ℤ} (h : a * d < c * b) :
    a * (b + d) < (a + c) * b ∧ (a + c) * d < c * (b + d) := by
  constructor <;> linarith

/-- The mediant of Farey neighbours is a neighbour of both. -/
theorem mediant_neighbours {a b c d : ℤ} (h : b * c - a * d = 1) :
    b * (a + c) - a * (b + d) = 1 ∧ (b + d) * c - (a + c) * d = 1 := by
  constructor <;> linarith

/-- **Stern–Brocot structure**: a fraction strictly between Farey neighbours is a positive
integer combination of them. -/
theorem between_eq {a b c d p q : ℤ} (h : b * c - a * d = 1) (h1 : a * q < p * b)
    (h2 : p * d < c * q) :
    ∃ l m : ℤ, 1 ≤ l ∧ 1 ≤ m ∧ p = l * a + m * c ∧ q = l * b + m * d := by
  refine ⟨c * q - d * p, b * p - a * q, by linarith, by linarith, ?_, ?_⟩
  · linear_combination (-p) * h
  · linear_combination (-q) * h

/-- **The mediant has the least denominator in the interval**. -/
theorem denom_ge {a b c d p q : ℤ} (hb : 0 < b) (hd : 0 < d) (h : b * c - a * d = 1)
    (h1 : a * q < p * b) (h2 : p * d < c * q) : b + d ≤ q := by
  obtain ⟨l, m, hl, hm, -, hq⟩ := between_eq h h1 h2
  rw [hq]
  nlinarith

/-- Neighbours `a/b < c/d` with `b, d ≤ n < b + d` are consecutive in the Farey sequence `F_n`.
-/
theorem no_between_of_le {a b c d p q n : ℤ} (hb : 0 < b) (hd : 0 < d) (h : b * c - a * d = 1)
    (hn : n < b + d) (hq : q ≤ n) : ¬ (a * q < p * b ∧ p * d < c * q) := by
  rintro ⟨h1, h2⟩
  have := denom_ge hb hd h h1 h2
  omega

/-- The same in `ℚ`: the fraction `p/q` strictly between `a/b` and `c/d` has `q ≥ b + d`. -/
theorem denom_ge_rat {a b c d p q : ℤ} (hb : 0 < b) (hd : 0 < d) (hq : 0 < q)
    (h : b * c - a * d = 1) (h1 : (a : ℚ) / b < p / q) (h2 : (p : ℚ) / q < c / d) :
    b + d ≤ q := by
  have hb' : (0 : ℚ) < b := by exact_mod_cast hb
  have hd' : (0 : ℚ) < d := by exact_mod_cast hd
  have hq' : (0 : ℚ) < q := by exact_mod_cast hq
  rw [div_lt_div_iff₀ hb' hq'] at h1
  rw [div_lt_div_iff₀ hq' hd'] at h2
  exact denom_ge hb hd h (by exact_mod_cast h1) (by exact_mod_cast h2)

/-- **The distance formula for Ford circles**: centres `(p/q, 1/(2q²))`, `(r/s, 1/(2s²))`,
radii `1/(2q²)`, `1/(2s²)`. -/
theorem ford_dist (p q r s : ℝ) (hq : q ≠ 0) (hs : s ≠ 0) :
    (p / q - r / s) ^ 2 + (1 / (2 * q ^ 2) - 1 / (2 * s ^ 2)) ^ 2 -
        (1 / (2 * q ^ 2) + 1 / (2 * s ^ 2)) ^ 2 =
      ((p * s - r * q) ^ 2 - 1) / (q ^ 2 * s ^ 2) := by
  field_simp
  ring

/-- **Ford circles of distinct fractions do not overlap**. -/
theorem ford_disjoint {p q r s : ℤ} (hq : q ≠ 0) (hs : s ≠ 0) (hne : p * s - r * q ≠ 0) :
    (1 / (2 * (q : ℝ) ^ 2) + 1 / (2 * (s : ℝ) ^ 2)) ^ 2 ≤
      ((p : ℝ) / q - r / s) ^ 2 + (1 / (2 * (q : ℝ) ^ 2) - 1 / (2 * (s : ℝ) ^ 2)) ^ 2 := by
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq
  have hs' : (s : ℝ) ≠ 0 := by exact_mod_cast hs
  have h := ford_dist p q r s hq' hs'
  have h1 : (1 : ℝ) ≤ ((p : ℝ) * s - r * q) ^ 2 := by
    have : (1 : ℤ) ≤ (p * s - r * q) ^ 2 := by
      have := sq_nonneg (p * s - r * q)
      rcases lt_or_gt_of_ne hne with h | h <;> nlinarith
    exact_mod_cast this
  have h2 : 0 ≤ (((p : ℝ) * s - r * q) ^ 2 - 1) / ((q : ℝ) ^ 2 * (s : ℝ) ^ 2) := by
    apply div_nonneg (by linarith); positivity
  linarith

/-- **Ford circles are tangent exactly for Farey neighbours**. -/
theorem ford_tangent_iff {p q r s : ℤ} (hq : q ≠ 0) (hs : s ≠ 0) :
    ((p : ℝ) / q - r / s) ^ 2 + (1 / (2 * (q : ℝ) ^ 2) - 1 / (2 * (s : ℝ) ^ 2)) ^ 2 =
        (1 / (2 * (q : ℝ) ^ 2) + 1 / (2 * (s : ℝ) ^ 2)) ^ 2 ↔
      (p * s - r * q) ^ 2 = 1 := by
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq
  have hs' : (s : ℝ) ≠ 0 := by exact_mod_cast hs
  have h := ford_dist p q r s hq' hs'
  have hden : (0 : ℝ) < (q : ℝ) ^ 2 * (s : ℝ) ^ 2 := by positivity
  constructor
  · intro heq
    have : (((p : ℝ) * s - r * q) ^ 2 - 1) / ((q : ℝ) ^ 2 * (s : ℝ) ^ 2) = 0 := by linarith
    rw [div_eq_zero_iff] at this
    rcases this with h0 | h0
    · have : ((p * s - r * q) ^ 2 : ℤ) = ((1 : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    · exact absurd h0 hden.ne'
  · intro h1
    have h1' : ((p : ℝ) * s - r * q) ^ 2 = 1 := by exact_mod_cast h1
    rw [h1', sub_self, zero_div] at h
    linarith

end FareyFord
