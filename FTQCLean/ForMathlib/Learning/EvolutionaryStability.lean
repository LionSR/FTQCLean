/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Basic.Real.Basic

/-!
# Evolutionarily stable strategies in symmetric 2 × 2 games

A symmetric game with payoff matrix `[[a, b], [c, d]]` (row player's payoff for strategies
`1, 2` against `1, 2`); a mixed strategy is the probability `x ∈ [0, 1]` of playing `1`, and
`u x y` is the expected payoff of `x` against `y`. A strategy `p` is **evolutionarily stable**
(Maynard Smith–Price) if every mutant `q ≠ p` either does worse against `p`, or ties against
`p` and does worse against itself than `p` does against it.

* `ESS.exists_ess`: every generic symmetric `2 × 2` game (`a ≠ c`, `b ≠ d`) has an ESS: a
  strict pure equilibrium if `a > c` or `d > b`, and otherwise the mixed strategy
  `p* = (b - d) / ((b - d) + (c - a))`;
* `ESS.hawkDove`: in the **hawk–dove game** with resource `V` and fight cost `C > V`, playing
  hawk with probability `V / C` is the ESS, and `ESS.hawkDove_unique` shows it is the only one.
-/

namespace ESS

variable (a b c d : ℝ)

/-- Expected payoff of mixed strategy `x` against `y`. -/
def u (x y : ℝ) : ℝ := x * y * a + x * (1 - y) * b + (1 - x) * y * c + (1 - x) * (1 - y) * d

/-- Evolutionary stability. -/
def IsESS (p : ℝ) : Prop :=
  0 ≤ p ∧ p ≤ 1 ∧ ∀ q, 0 ≤ q → q ≤ 1 → q ≠ p →
    u a b c d q p < u a b c d p p ∨
      (u a b c d q p = u a b c d p p ∧ u a b c d q q < u a b c d p q)

theorem u_sub (x x' y : ℝ) :
    u a b c d x y - u a b c d x' y = (x - x') * (y * (a - c) + (1 - y) * (b - d)) := by
  simp only [u]; ring

variable {a b c d}

theorem ess_one (h : c < a) : IsESS a b c d 1 := by
  refine ⟨zero_le_one, le_rfl, fun q _ hq1 hne => Or.inl ?_⟩
  have hq : q < 1 := lt_of_le_of_ne hq1 hne
  have := u_sub a b c d q 1 1
  nlinarith

theorem ess_zero (h : b < d) : IsESS a b c d 0 := by
  refine ⟨le_rfl, zero_le_one, fun q hq0 _ hne => Or.inl ?_⟩
  have hq : 0 < q := lt_of_le_of_ne hq0 (Ne.symm hne)
  have := u_sub a b c d q 0 0
  nlinarith

/-- The interior ESS of an anti-coordination game. -/
theorem ess_mixed (h1 : a < c) (h2 : d < b) :
    IsESS a b c d ((b - d) / ((b - d) + (c - a))) := by
  set s := (b - d) + (c - a) with hs
  have hs0 : 0 < s := by linarith
  set p := (b - d) / s
  have hp : p * s = b - d := div_mul_cancel₀ _ hs0.ne'
  have hp0 : 0 ≤ p := div_nonneg (by linarith) hs0.le
  have hp1 : p ≤ 1 := by rw [div_le_one hs0]; linarith
  refine ⟨hp0, hp1, fun q _ _ hne => Or.inr ⟨?_, ?_⟩⟩
  · have := u_sub a b c d q p p
    have : p * (a - c) + (1 - p) * (b - d) = 0 := by linear_combination -hp + p * hs
    nlinarith
  · have e := u_sub a b c d p q q
    have : q * (a - c) + (1 - q) * (b - d) = (p - q) * s := by linear_combination -hp + q * hs
    have hpq : 0 < (p - q) ^ 2 := by
      have : p - q ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
      positivity
    rw [this] at e
    nlinarith

/-- **Every generic symmetric 2 × 2 game has an evolutionarily stable strategy.** -/
theorem exists_ess (hac : a ≠ c) (hbd : b ≠ d) : ∃ p, IsESS a b c d p := by
  rcases lt_or_gt_of_ne hac with h1 | h1
  · rcases lt_or_gt_of_ne hbd with h2 | h2
    · exact ⟨0, ess_zero h2⟩
    · exact ⟨_, ess_mixed h1 h2⟩
  · exact ⟨1, ess_one h1⟩

/-! ### Hawk–dove -/

/-- The hawk–dove payoffs: hawks split the cost of fighting, doves share peacefully. -/
theorem hawkDove {V C : ℝ} (hV : 0 < V) (hVC : V < C) :
    IsESS ((V - C) / 2) V 0 (V / 2) (V / C) := by
  have hC : 0 < C := by linarith
  have := ess_mixed (a := (V - C) / 2) (b := V) (c := 0) (d := V / 2) (by linarith)
    (by linarith)
  convert this using 1
  rw [div_eq_div_iff hC.ne' (by linarith)]
  ring

theorem hawkDove_unique {V C : ℝ} (hV : 0 < V) (hVC : V < C) {p : ℝ}
    (h : IsESS ((V - C) / 2) V 0 (V / 2) p) : p = V / C := by
  have hC : 0 < C := by linarith
  obtain ⟨hp0, hp1, hq⟩ := h
  by_contra hne
  have key := u_sub ((V - C) / 2) V 0 (V / 2) (V / C) p p
  rcases hq (V / C) (by positivity) (by rw [div_le_one hC]; linarith) (Ne.symm hne) with h | ⟨h, -⟩
  · -- the mutant `V / C` must do strictly worse against `p`, but it never does
    have hlin : p * ((V - C) / 2 - 0) + (1 - p) * (V - V / 2) = (V - C * p) / 2 := by ring
    rw [hlin] at key
    have hpC : V / C - p = (V - C * p) / C := by field_simp
    rw [hpC] at key
    have : 0 ≤ (V - C * p) / C * ((V - C * p) / 2) := by
      rw [div_mul_div_comm]; exact div_nonneg (mul_self_nonneg _) (by positivity)
    linarith
  · -- a tie forces `p` to be the indifference point
    have hlin : p * ((V - C) / 2 - 0) + (1 - p) * (V - V / 2) = (V - C * p) / 2 := by ring
    rw [hlin, h, sub_self] at key
    rcases mul_eq_zero.mp key.symm with h0 | h0
    · exact hne (by linarith)
    · apply hne
      field_simp
      linarith

end ESS
