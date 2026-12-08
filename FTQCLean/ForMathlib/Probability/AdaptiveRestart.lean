/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Probability.RateRecursion

/-!
# First-accept restart bounds without independence

An attempt is summarized by its rates conditional on reaching it, not by an
unconditional distribution. The history may change after each rejection.
This suffices for exact finite mass accounting and quantitative work and
error bounds. The rate hypotheses in this file must hold *after* averaging
over the surviving histories, or uniformly over those histories.
-/

open Filter Finset Topology

namespace FTQCLean

/-- At each reached attempt, a rejection requests another attempt; an accepted
output can be either good or bad. The other accepted mass is (1-q-b). -/
structure RestartRates where
  reject : ℕ → ℝ
  acceptBad : ℕ → ℝ
  reject_nonneg : ∀ i, 0 ≤ reject i
  acceptBad_nonneg : ∀ i, 0 ≤ acceptBad i
  reject_add_acceptBad_le_one : ∀ i, reject i + acceptBad i ≤ 1

namespace RestartRates

variable (r : RestartRates)

/-- Probability of reaching attempt `i` (numbered from zero). -/
def reach (r : RestartRates) : ℕ → ℝ
  | 0 => 1
  | i + 1 => reach r i * r.reject i

/-- Total probability of returning an accepted output before exhausting the cap. -/
def accepted (n : ℕ) : ℝ :=
  ∑ i ∈ range n, r.reach i * (1 - r.reject i)

/-- Undetected error mass up to the cap, before normalizing on acceptance. -/
def bad (n : ℕ) : ℝ :=
  ∑ i ∈ range n, r.reach i * r.acceptBad i

/-- Expected cost of executing at most `n` attempts, stopping at the first acceptance.
The cost of attempt `i` is its conditional expected cost given that it is reached. -/
def work (cost : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ range n, r.reach i * cost i

theorem reject_le_one (i : ℕ) : r.reject i ≤ 1 := by
  linarith [r.reject_add_acceptBad_le_one i, r.acceptBad_nonneg i]

theorem acceptBad_le_accept (i : ℕ) : r.acceptBad i ≤ 1 - r.reject i := by
  linarith [r.reject_add_acceptBad_le_one i]

theorem reach_nonneg (i : ℕ) : 0 ≤ r.reach i := by
  induction i with
  | zero => simp [reach]
  | succ i ih => exact mul_nonneg ih (r.reject_nonneg i)

theorem reach_succ_le (i : ℕ) : r.reach (i + 1) ≤ r.reach i := by
  exact mul_le_of_le_one_right (r.reach_nonneg i) (r.reject_le_one i)

theorem reach_antitone : Antitone r.reach :=
  antitone_nat_of_succ_le r.reach_succ_le

theorem accepted_add_reach (n : ℕ) : r.accepted n + r.reach n = 1 := by
  induction n with
  | zero => simp [accepted, reach]
  | succ n ih =>
    rw [accepted, sum_range_succ, ← accepted, reach]
    linarith only [ih, show r.reach n * (1 - r.reject n) +
      r.reach n * r.reject n = r.reach n by ring]

theorem bad_nonneg (n : ℕ) : 0 ≤ r.bad n :=
  sum_nonneg fun i _ => mul_nonneg (r.reach_nonneg i) (r.acceptBad_nonneg i)

theorem bad_le_accepted (n : ℕ) : r.bad n ≤ r.accepted n :=
  sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (r.acceptBad_le_accept i) (r.reach_nonneg i)

theorem bad_monotone : Monotone r.bad := by
  apply monotone_nat_of_le_succ
  intro i
  rw [show r.bad (i + 1) = r.bad i + r.reach i * r.acceptBad i by
    simp only [bad, sum_range_succ]]
  exact le_add_of_nonneg_right (mul_nonneg (r.reach_nonneg i) (r.acceptBad_nonneg i))

theorem accepted_le_one (n : ℕ) : r.accepted n ≤ 1 := by
  linarith [r.accepted_add_reach n, r.reach_nonneg n]

/-- A uniform conditional rejection bound controls the cap-exhaustion event. -/
theorem reach_le_pow {q : ℝ} (hq : 0 ≤ q) (h : ∀ i, r.reject i ≤ q) (n : ℕ) :
    r.reach n ≤ q ^ n := by
  induction n with
  | zero => simp [reach]
  | succ n ih =>
    rw [reach, pow_succ]
    exact mul_le_mul ih (h n) (r.reject_nonneg n) (pow_nonneg hq n)

/-- A bad-to-accepted ratio bounded at every reached attempt stays bounded with
any cap. This route does not require that the probability of reaching the cap
be small, and does not divide by an upper bound on the acceptance mass. -/
theorem bad_le_mul_accepted {ε : ℝ} (h : ∀ i, r.acceptBad i ≤ ε * (1 - r.reject i))
    (n : ℕ) : r.bad n ≤ ε * r.accepted n := by
  rw [bad, accepted, mul_sum]
  apply sum_le_sum
  intro i _
  rw [mul_left_comm ε]
  exact mul_le_mul_of_nonneg_left (h i) (r.reach_nonneg i)

theorem bad_given_accept_le {ε : ℝ} (h : ∀ i, r.acceptBad i ≤ ε * (1 - r.reject i))
    {n : ℕ} (hn : 0 < r.accepted n) : r.bad n / r.accepted n ≤ ε :=
  (div_le_iff₀ hn).2 (r.bad_le_mul_accepted h n)

/-- With conditional bad mass at most `b`, a rejection rate at most `q < 1`
gives the cap-independent bound `b / (1 - q)` even for adaptive attempts. -/
theorem bad_le_div {q b : ℝ} (hq : q < 1) (hb : 0 ≤ b)
    (hreject : ∀ i, r.reject i ≤ q) (hbad : ∀ i, r.acceptBad i ≤ b) (n : ℕ) :
    r.bad n ≤ b / (1 - q) := by
  have he : 0 ≤ b / (1 - q) := div_nonneg hb (sub_pos.mpr hq).le
  apply (r.bad_le_mul_accepted (ε := b / (1 - q)) ?_ n).trans
    (mul_le_of_le_one_right he (r.accepted_le_one n))
  intro i
  calc r.acceptBad i ≤ b := hbad i
    _ = b / (1 - q) * (1 - q) := (div_mul_cancel₀ _ (sub_pos.mpr hq).ne').symm
    _ ≤ b / (1 - q) * (1 - r.reject i) :=
      mul_le_mul_of_nonneg_left (sub_le_sub_left (hreject i) 1) he

/-- Abort is counted as a failure, separately from an undetected bad acceptance. -/
theorem capped_failure_le {q b : ℝ} (hq0 : 0 ≤ q) (hq : q < 1) (hb : 0 ≤ b)
    (hreject : ∀ i, r.reject i ≤ q) (hbad : ∀ i, r.acceptBad i ≤ b) (n : ℕ) :
    r.bad n + r.reach n ≤ b / (1 - q) + q ^ n :=
  add_le_add (r.bad_le_div hq hb hreject hbad n) (r.reach_le_pow hq0 hreject n)

/-- Bounded conditional cost gives a cap-independent expected work bound. -/
theorem work_le_div {q C : ℝ} (hq0 : 0 ≤ q) (hq : q < 1) (hC : 0 ≤ C)
    (hreject : ∀ i, r.reject i ≤ q) {cost : ℕ → ℝ} (hcost : ∀ i, cost i ≤ C) (n : ℕ) :
    r.work cost n ≤ C / (1 - q) := by
  calc r.work cost n ≤ ∑ i ∈ range n, q ^ i * C := by
        apply sum_le_sum
        intro i _
        exact (mul_le_mul_of_nonneg_left (hcost i) (r.reach_nonneg i)).trans
          (mul_le_mul_of_nonneg_right (r.reach_le_pow hq0 hreject i) hC)
    _ ≤ C / (1 - q) := sum_range_pow_mul_le hC hq0 hq n

/-- If the rejection rates stay uniformly below one, the no-acceptance
probability vanishes. -/
theorem tendsto_reach_zero {q : ℝ} (hq0 : 0 ≤ q) (hq : q < 1)
    (h : ∀ i, r.reject i ≤ q) : Tendsto r.reach atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq) r.reach_nonneg (r.reach_le_pow hq0 h)

/-- The first-accept probabilities sum to one in the uncapped protocol. -/
theorem tendsto_accepted_one {q : ℝ} (hq0 : 0 ≤ q) (hq : q < 1)
    (h : ∀ i, r.reject i ≤ q) : Tendsto r.accepted atTop (𝓝 1) := by
  have he : r.accepted = fun n => 1 - r.reach n := by
    funext n
    linarith [r.accepted_add_reach n]
  rw [he]
  simpa using tendsto_const_nhds.sub (r.tendsto_reach_zero hq0 hq h)

end RestartRates
end FTQCLean
