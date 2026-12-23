/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Field

/-!
# `f`-divergences: nonnegativity and data processing

For a convex `f : [0, ∞) → ℝ`, probability vectors `p ≥ 0` and `q > 0` on a finite set, the
**`f`-divergence** (Csiszár, Ali–Silvey) is `D_f(p ‖ q) = ∑ q f(p / q)`. Relative entropy
(`f = t log t`), total variation (`f = |t - 1| / 2`), `χ²` (`f = (t - 1)²`) and the squared
Hellinger distance (`f = (√t - 1)²`) are all `f`-divergences.

* `le_fdiv`: **`D_f(p ‖ q) ≥ f(1)`** (Jensen), so `D_f ≥ 0` when `f(1) = 0`;
* `fdiv_push_le`: the **data processing inequality**: for a stochastic matrix `W`,
  `D_f(p W ‖ q W) ≤ D_f(p ‖ q)`. Each output letter is handled by Jensen's inequality with the
  posterior weights `q(x) W(x, y) / (q W)(y)`;
* `fdiv_klFun`: for `f(t) = t log t`, `D_f(p ‖ q) = ∑ p log (p / q)`.

## References

* I. Csiszár, *Information-type measures of difference of probability distributions and
  indirect observations*, Studia Sci. Math. Hungar. 2 (1967).
* S. M. Ali and S. D. Silvey, *A general class of coefficients of divergence of one
  distribution from another*, J. R. Stat. Soc. B 28 (1966).
-/

open Finset Set

namespace FDivergence

variable {α β : Type*} [Fintype α] [Fintype β] (f : ℝ → ℝ)

/-- The `f`-divergence `D_f(p ‖ q) = ∑ q f(p / q)`. -/
noncomputable def fdiv (p q : α → ℝ) : ℝ := ∑ x, q x * f (p x / q x)

/-- Push a vector through a channel: `(p W)(y) = ∑ₓ p(x) W(x, y)`. -/
def push (W : α → β → ℝ) (p : α → ℝ) : β → ℝ := fun y => ∑ x, p x * W x y

variable {f}

/-- **`D_f(p ‖ q) ≥ f(1)`**. -/
theorem le_fdiv (hf : ConvexOn ℝ (Ici 0) f) {p q : α → ℝ} (hp : ∀ x, 0 ≤ p x)
    (hq : ∀ x, 0 < q x) (hp1 : ∑ x, p x = 1) (hq1 : ∑ x, q x = 1) : f 1 ≤ fdiv f p q := by
  have hJ := hf.map_sum_le (t := univ) (w := q) (p := fun x => p x / q x)
    (fun x _ => (hq x).le) hq1 (fun x _ => div_nonneg (hp x) (hq x).le)
  simp only [smul_eq_mul] at hJ
  have : ∑ x, q x * (p x / q x) = 1 := by
    rw [← hp1]; exact sum_congr rfl fun x _ => mul_div_cancel₀ _ (hq x).ne'
  rw [this] at hJ
  exact hJ

/-- **The data processing inequality for `f`-divergences**. -/
theorem fdiv_push_le (hf : ConvexOn ℝ (Ici 0) f) {p q : α → ℝ} (hp : ∀ x, 0 ≤ p x)
    (hq : ∀ x, 0 < q x) {W : α → β → ℝ} (hW : ∀ x y, 0 ≤ W x y) (hW1 : ∀ x, ∑ y, W x y = 1)
    (hqW : ∀ y, 0 < push W q y) : fdiv f (push W p) (push W q) ≤ fdiv f p q := by
  have hstep : ∀ y, push W q y * f (push W p y / push W q y) ≤
      ∑ x, q x * W x y * f (p x / q x) := by
    intro y
    have hpos := hqW y
    have hJ := hf.map_sum_le (t := univ) (w := fun x => q x * W x y / push W q y)
      (p := fun x => p x / q x)
      (fun x _ => div_nonneg (mul_nonneg (hq x).le (hW x y)) hpos.le)
      (by rw [← sum_div]; exact div_self hpos.ne')
      (fun x _ => div_nonneg (hp x) (hq x).le)
    simp only [smul_eq_mul] at hJ
    have h1 : ∑ x, q x * W x y / push W q y * (p x / q x) = push W p y / push W q y := by
      rw [show push W p y = ∑ x, p x * W x y from rfl, sum_div]
      refine sum_congr rfl fun x _ => ?_
      have := (hq x).ne'
      field_simp
    rw [h1] at hJ
    have h2 : ∑ x, q x * W x y / push W q y * f (p x / q x) =
        (∑ x, q x * W x y * f (p x / q x)) / push W q y := by
      rw [sum_div]
      exact sum_congr rfl fun x _ => by ring
    rw [h2, le_div_iff₀ hpos] at hJ
    linarith
  calc fdiv f (push W p) (push W q) = ∑ y, push W q y * f (push W p y / push W q y) := rfl
    _ ≤ ∑ y, ∑ x, q x * W x y * f (p x / q x) := sum_le_sum fun y _ => hstep y
    _ = ∑ x, q x * f (p x / q x) * ∑ y, W x y := by
        rw [sum_comm]
        refine sum_congr rfl fun x _ => ?_
        rw [mul_sum]
        exact sum_congr rfl fun y _ => by ring
    _ = fdiv f p q := by simp only [hW1, mul_one]; rfl

/-- For `f(t) = t log t` the `f`-divergence is the relative entropy. -/
theorem fdiv_klFun {p q : α → ℝ} (hq : ∀ x, 0 < q x) :
    fdiv (fun t => t * Real.log t) p q = ∑ x, p x * Real.log (p x / q x) := by
  refine sum_congr rfl fun x _ => ?_
  have := (hq x).ne'
  field_simp

end FDivergence
