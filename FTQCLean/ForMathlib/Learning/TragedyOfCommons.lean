/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The tragedy of the commons

`n` users draw `x i ≥ 0` from a common resource whose per-unit value `a - X` falls with the
total draw `X = ∑ x`; user `i` earns `x i (a - X)`.

* `TragedyOfCommons.best_response`: a best response to the others' total `X₋ᵢ` is
  `max 0 ((a - X₋ᵢ) / 2)`, and it is unique;
* `TragedyOfCommons.nash_iff`: for `a > 0` the unique Nash equilibrium is `x i = a / (n + 1)`;
* `TragedyOfCommons.welfare_le`: total welfare `X (a - X)` never exceeds `a² / 4` (attained at
  `X = a / 2`), while the equilibrium welfare is `n a² / (n + 1)²`
  (`TragedyOfCommons.welfare_nash`): the efficiency ratio `4n / (n + 1)²` tends to `0`.

## References

* G. Hardin, *The tragedy of the commons*, Science 162 (1968).
* R. Gibbons, *Game Theory for Applied Economists*, §1.2.D.
-/

open Finset

namespace TragedyOfCommons

variable {n : ℕ} (a : ℝ)

/-- Payoff of user `i`. -/
def payoff (x : Fin n → ℝ) (i : Fin n) : ℝ := x i * (a - ∑ j, x j)

/-- Pure Nash equilibrium (with nonnegative draws). -/
def IsNash (x : Fin n → ℝ) : Prop :=
  (∀ i, 0 ≤ x i) ∧ ∀ i y, 0 ≤ y → payoff a (Function.update x i y) i ≤ payoff a x i

theorem payoff_update (x : Fin n → ℝ) (i : Fin n) (y : ℝ) :
    payoff a (Function.update x i y) i = y * ((a - ∑ j, x j + x i) - y) := by
  unfold payoff
  rw [Function.update_self, sum_update_of_mem (mem_univ i)]
  have h := sum_sdiff (f := x) (subset_univ ({i} : Finset (Fin n)))
  rw [sum_singleton] at h
  rw [show ∑ j ∈ univ \ {i}, x j = ∑ j, x j - x i by linarith]; ring

/-- **Best responses** to `y (b - y)` over `y ≥ 0`. -/
theorem best_response {b x : ℝ} (hx : 0 ≤ x) (h : ∀ y, 0 ≤ y → y * (b - y) ≤ x * (b - x)) :
    (0 < b → x = b / 2) ∧ (b ≤ 0 → x = 0) := by
  constructor
  · intro hb
    have := h (b / 2) (by linarith)
    nlinarith [sq_nonneg (x - b / 2)]
  · intro hb
    have := h 0 le_rfl
    nlinarith

/-- **The equilibrium** of the commons game. -/
theorem nash_iff (ha : 0 < a) (x : Fin n → ℝ) : IsNash a x ↔ ∀ i, x i = a / (n + 1) := by
  constructor
  · rintro ⟨hx0, hx⟩
    set t := a - ∑ j, x j with ht
    have br : ∀ i, (0 < t + x i → x i = (t + x i) / 2) ∧ (t + x i ≤ 0 → x i = 0) := fun i =>
      best_response (hx0 i) fun y hy => by
        have := hx i y hy
        rwa [payoff_update, show payoff a x i = x i * ((a - ∑ j, x j + x i) - x i) by
          unfold payoff; ring] at this
    have htpos : 0 < t := by
      by_contra hneg
      rw [not_lt] at hneg
      have hz : ∀ i, x i = 0 := fun i => by
        rcases lt_or_ge 0 (t + x i) with h | h
        · have := (br i).1 h; linarith [hx0 i]
        · exact (br i).2 h
      have : t = a := by rw [ht]; simp [hz]
      linarith
    have hall : ∀ i, x i = t := fun i => by
      have := (br i).1 (by linarith [hx0 i]); linarith
    have hsum : ∑ j, x j = n * t := by simp [hall]
    have : t = a / (n + 1) := by
      rw [eq_div_iff (by positivity)]
      have : t = a - n * t := by rw [← hsum]
      linarith
    exact fun i => (hall i).trans this
  · intro hx
    have hsum : ∑ j, x j = n * (a / (n + 1)) := by simp [hx]
    refine ⟨fun i => by rw [hx]; positivity, fun i y hy => ?_⟩
    rw [payoff_update, payoff, hsum, hx]
    have h1 : a - n * (a / (n + 1)) = a / (n + 1) := by field_simp; ring
    rw [h1]
    nlinarith [sq_nonneg (y - a / (n + 1))]

/-- Total welfare. -/
def welfare (x : Fin n → ℝ) : ℝ := ∑ i, payoff a x i

theorem welfare_eq (x : Fin n → ℝ) : welfare a x = (∑ j, x j) * (a - ∑ j, x j) := by
  simp [welfare, payoff, sum_mul]

/-- **The social optimum** is `a² / 4`. -/
theorem welfare_le (x : Fin n → ℝ) : welfare a x ≤ a ^ 2 / 4 := by
  rw [welfare_eq]; nlinarith [sq_nonneg (∑ j, x j - a / 2)]

/-- **Equilibrium welfare** is `n a² / (n + 1)²`. -/
theorem welfare_nash (ha : 0 < a) {x : Fin n → ℝ} (h : IsNash a x) :
    welfare a x = n * a ^ 2 / (n + 1) ^ 2 := by
  have hx := (nash_iff a ha x).1 h
  rw [welfare_eq]
  simp only [hx, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

/-- The efficiency ratio `4n / (n + 1)²` is at most `4 / n`. -/
theorem ratio_le (hn : 1 ≤ n) : (4 * n : ℝ) / (n + 1) ^ 2 ≤ 4 / n := by
  have : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

end TragedyOfCommons
