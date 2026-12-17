/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Stackelberg duopoly

Two firms face linear inverse demand `P(Q) = a - b Q` (`b > 0`) and marginal cost `c < a`.
The leader commits to a quantity `q₁`; the follower observes it and best-responds. We prove:

* `Stackelberg.br_optimal`, `Stackelberg.br_unique`: the follower's unique best response is
  `max 0 ((a - c - b q₁) / (2 b))`;
* `Stackelberg.leader_optimal`: the subgame-perfect leader quantity is `(a - c) / (2 b)`
  (the monopoly quantity), and the follower then produces `(a - c) / (4 b)`;
* `Stackelberg.leader_profit`, `Stackelberg.follower_profit`: the profits are
  `(a - c)² / (8 b)` and `(a - c)² / (16 b)`;
* `Stackelberg.first_mover_advantage`: the leader earns more, and the follower less, than in
  the Cournot equilibrium (`(a - c)² / (9 b)` each); total output is higher and the price lower.
-/

namespace Stackelberg

variable {a b c : ℝ}

/-- Profit of a firm producing `x` while the other firm produces `y`. -/
def profit (a b c x y : ℝ) : ℝ := (a - b * (x + y) - c) * x

/-- The follower's best response to the leader's quantity `q`. -/
noncomputable def br (a b c q : ℝ) : ℝ := max 0 ((a - c - b * q) / (2 * b))

theorem br_nonneg (q : ℝ) : 0 ≤ br a b c q := le_max_left _ _

/-- The best response is optimal among nonnegative quantities. -/
theorem br_optimal (hb : 0 < b) (q x : ℝ) (hx : 0 ≤ x) :
    profit a b c x q ≤ profit a b c (br a b c q) q := by
  unfold profit br
  rcases le_total ((a - c - b * q) / (2 * b)) 0 with h | h
  · rw [max_eq_left h]
    rw [div_nonpos_iff] at h
    rcases h with ⟨-, h⟩ | ⟨h, -⟩
    · linarith
    · nlinarith [mul_nonneg hb.le (mul_nonneg hx hx), mul_nonneg (neg_nonneg.2 h) hx]
  · rw [max_eq_right h]
    set r := (a - c - b * q) / (2 * b)
    have hr : a - c - b * q = 2 * b * r := by simp only [r]; field_simp
    have : (a - b * (x + q) - c) * x = b * r ^ 2 - b * (x - r) ^ 2 := by
      linear_combination x * hr
    have h2 : (a - b * (r + q) - c) * r = b * r ^ 2 := by linear_combination r * hr
    rw [this, h2]
    nlinarith [sq_nonneg (x - r)]

/-- The best response is unique. -/
theorem br_unique (hb : 0 < b) (q x : ℝ) (hx : 0 ≤ x)
    (hopt : profit a b c (br a b c q) q ≤ profit a b c x q) : x = br a b c q := by
  unfold profit br at *
  rcases le_total ((a - c - b * q) / (2 * b)) 0 with h | h
  · rw [max_eq_left h] at hopt ⊢
    have h' : a - c - b * q ≤ 0 := by
      rwa [div_nonpos_iff, or_iff_right (by intro h; linarith [h.2]), and_iff_left
        (by positivity)] at h
    have hx2 : b * (x * x) ≤ 0 := by nlinarith [mul_nonneg (neg_nonneg.2 h') hx]
    have : x * x ≤ 0 := by
      by_contra hcon
      push Not at hcon
      linarith [mul_pos hb hcon]
    nlinarith
  · rw [max_eq_right h] at hopt ⊢
    set r := (a - c - b * q) / (2 * b)
    have hr : a - c - b * q = 2 * b * r := by simp only [r]; field_simp
    have : (a - b * (x + q) - c) * x = b * r ^ 2 - b * (x - r) ^ 2 := by
      linear_combination x * hr
    have h2 : (a - b * (r + q) - c) * r = b * r ^ 2 := by linear_combination r * hr
    rw [this, h2] at hopt
    have : (x - r) ^ 2 ≤ 0 := by nlinarith
    nlinarith [sq_nonneg (x - r)]

/-- The leader's profit when the follower best-responds. -/
noncomputable def leaderValue (a b c q : ℝ) : ℝ := profit a b c q (br a b c q)

/-- The subgame-perfect leader quantity. -/
noncomputable def qL (a b c : ℝ) : ℝ := (a - c) / (2 * b)

theorem br_qL (hb : 0 < b) (hc : c < a) : br a b c (qL a b c) = (a - c) / (4 * b) := by
  unfold br qL
  rw [max_eq_right]
  · field_simp; ring
  · apply div_nonneg _ (by positivity)
    rw [show b * ((a - c) / (2 * b)) = (a - c) / 2 by field_simp]
    linarith

theorem leader_profit (hb : 0 < b) (hc : c < a) :
    leaderValue a b c (qL a b c) = (a - c) ^ 2 / (8 * b) := by
  unfold leaderValue
  rw [br_qL hb hc]
  unfold profit qL
  field_simp
  ring

theorem follower_profit (hb : 0 < b) (hc : c < a) :
    profit a b c (br a b c (qL a b c)) (qL a b c) = (a - c) ^ 2 / (16 * b) := by
  rw [br_qL hb hc]
  unfold profit qL
  field_simp
  ring

/-- **The leader's subgame-perfect choice** is `(a - c) / (2 b)`. -/
theorem leader_optimal (hb : 0 < b) (hc : c < a) (q : ℝ) (hq : 0 ≤ q) :
    leaderValue a b c q ≤ leaderValue a b c (qL a b c) := by
  rw [leader_profit hb hc]
  unfold leaderValue profit br
  rcases le_total ((a - c - b * q) / (2 * b)) 0 with h | h
  · rw [max_eq_left h]
    have h' : a - c - b * q ≤ 0 := by
      rwa [div_nonpos_iff, or_iff_right (by intro h; linarith [h.2]), and_iff_left
        (by positivity)] at h
    have : 0 ≤ (a - c) ^ 2 / (8 * b) := by positivity
    nlinarith
  · rw [max_eq_right h, le_div_iff₀ (by positivity)]
    have e : (a - b * (q + (a - c - b * q) / (2 * b)) - c) * q * (8 * b) =
        4 * b * (a - c - b * q) * q := by field_simp; ring
    rw [e]
    nlinarith [sq_nonneg (2 * b * q - (a - c))]

/-- The Cournot equilibrium profit, for comparison. -/
noncomputable def cournotProfit (a b c : ℝ) : ℝ := (a - c) ^ 2 / (9 * b)

/-- **First-mover advantage**: the leader earns more and the follower less than in the Cournot
equilibrium; total output rises from `2 (a - c) / (3 b)` to `3 (a - c) / (4 b)`. -/
theorem first_mover_advantage (hb : 0 < b) (hc : c < a) :
    cournotProfit a b c < leaderValue a b c (qL a b c) ∧
      profit a b c (br a b c (qL a b c)) (qL a b c) < cournotProfit a b c ∧
      2 * (a - c) / (3 * b) < qL a b c + br a b c (qL a b c) := by
  rw [leader_profit hb hc, follower_profit hb hc, br_qL hb hc]
  have hac : 0 < (a - c) ^ 2 := pow_pos (by linarith) 2
  unfold cournotProfit qL
  refine ⟨?_, ?_, ?_⟩
  · rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith
  · rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith
  · rw [div_add_div _ _ (by positivity) (by positivity), div_lt_div_iff₀ (by positivity)
      (by positivity)]
    nlinarith [mul_pos (mul_pos hb hb) (sub_pos.2 hc)]

end Stackelberg
