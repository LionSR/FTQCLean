/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Basic.Real.Basic

/-!
# The Tullock contest

`n ≥ 2` players compete for a prize `V > 0`. A player exerting effort `x ≥ 0` against total
opposing effort `S > 0` wins with probability `x / (x + S)` and earns `V x / (x + S) - x`.

* `Tullock.best_response`: against `S = (n - 1) x*` with `x* = (n - 1) V / n²`, the effort `x*` is
  optimal; precisely `payoff x* - payoff x = (x - x*)² / (x + S)`;
* `Tullock.equilibrium_payoff`: in the symmetric equilibrium each player earns `V / n²`;
* `Tullock.rent_dissipation`: the total effort `(n - 1) V / n` dissipates a fraction
  `(n - 1) / n` of the prize, approaching full dissipation as `n → ∞`.
-/

namespace Tullock

/-- Payoff of effort `x` against total opposing effort `S`. -/
noncomputable def payoff (V x S : ℝ) : ℝ := V * x / (x + S) - x

/-- The symmetric equilibrium effort. -/
noncomputable def xstar (V : ℝ) (n : ℕ) : ℝ := (n - 1) * V / n ^ 2

theorem xstar_pos {V : ℝ} (hV : 0 < V) {n : ℕ} (hn : 2 ≤ n) : 0 < xstar V n := by
  have : (2 : ℝ) ≤ n := by exact_mod_cast hn
  unfold xstar
  apply div_pos _ (by positivity)
  nlinarith

/-- The exact gain of playing `x*` instead of `x` against `(n - 1) x*`. -/
theorem payoff_sub {V : ℝ} (hV : 0 < V) {n : ℕ} (hn : 2 ≤ n) {x : ℝ} (hx : 0 ≤ x) :
    payoff V (xstar V n) ((n - 1) * xstar V n) - payoff V x ((n - 1) * xstar V n) =
      (x - xstar V n) ^ 2 / (x + (n - 1) * xstar V n) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hs := xstar_pos hV hn
  have hS : 0 < (n - 1) * xstar V n := mul_pos (by linarith) hs
  unfold payoff
  have h1 : xstar V n + (n - 1) * xstar V n ≠ 0 := by positivity
  have h2 : x + (n - 1) * xstar V n ≠ 0 := by positivity
  rw [div_sub' h1, div_sub' h2, div_sub_div _ _ h1 h2, div_eq_div_iff (mul_ne_zero h1 h2) h2]
  · unfold xstar
    field_simp
    ring

/-- **`x*` is a best response** to `n - 1` opponents playing `x*`: the symmetric Nash
equilibrium of the Tullock contest. -/
theorem best_response {V : ℝ} (hV : 0 < V) {n : ℕ} (hn : 2 ≤ n) {x : ℝ} (hx : 0 ≤ x) :
    payoff V x ((n - 1) * xstar V n) ≤ payoff V (xstar V n) ((n - 1) * xstar V n) := by
  have h := payoff_sub hV hn hx
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hS : 0 < x + (n - 1) * xstar V n := by
    have := xstar_pos hV hn; nlinarith
  have : 0 ≤ (x - xstar V n) ^ 2 / (x + (n - 1) * xstar V n) := by positivity
  linarith

/-- The best response is unique. -/
theorem best_response_unique {V : ℝ} (hV : 0 < V) {n : ℕ} (hn : 2 ≤ n) {x : ℝ} (hx : 0 ≤ x)
    (h : payoff V (xstar V n) ((n - 1) * xstar V n) ≤ payoff V x ((n - 1) * xstar V n)) :
    x = xstar V n := by
  have e := payoff_sub hV hn hx
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hS : 0 < x + (n - 1) * xstar V n := by
    have := xstar_pos hV hn; nlinarith
  have h0 : (x - xstar V n) ^ 2 / (x + (n - 1) * xstar V n) ≤ 0 := by linarith
  have : (x - xstar V n) ^ 2 ≤ 0 := by
    rwa [div_le_iff₀ hS, zero_mul] at h0
  nlinarith [sq_nonneg (x - xstar V n)]

/-- Each player earns `V / n²` in equilibrium. -/
theorem equilibrium_payoff {V : ℝ} {n : ℕ} (hn : 2 ≤ n) :
    payoff V (xstar V n) ((n - 1) * xstar V n) = V / n ^ 2 := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
  rcases eq_or_ne V 0 with rfl | hV
  · simp [payoff, xstar]
  unfold payoff xstar
  rw [show (n - 1) * V / n ^ 2 + (n - 1) * ((n - 1) * V / n ^ 2) = (n - 1) * V / n by
    field_simp; ring]
  field_simp
  ring

/-- **Rent dissipation**: total equilibrium effort is `(n - 1) / n` of the prize. -/
theorem rent_dissipation (V : ℝ) (n : ℕ) : n * xstar V n = (n - 1) / n * V := by
  rcases eq_or_ne (n : ℝ) 0 with h | h
  · simp [xstar, h]
  unfold xstar
  field_simp

end Tullock
