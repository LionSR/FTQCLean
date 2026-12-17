/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Field

/-!
# The Kelly criterion

**Binary bet.** A gambler stakes the fraction `f` of their wealth on an event of probability `p`
paying `b : 1`. The expected log-growth per round is `G f = p log (1 + b f) + q log (1 - f)`
with `q = 1 - p`.

* `Kelly.growth_le`: the Kelly fraction `f* = p - q / b` maximizes `G` over all admissible `f`
  (`1 + b f > 0`, `f < 1`);
* `Kelly.growth_kelly`: `G f* = p log (p (1 + b)) + q log (q (1 + b) / b)`; for even odds
  this is `log 2 - H(p)` (`Kelly.growth_even`).

**Horse race.** With win probabilities `p`, odds `o` and a betting portfolio `w` (summing to
`1`), the doubling rate is `W w = ∑ p_i log (w_i o_i)`.

* `Kelly.rate_le`: proportional betting `w = p` is log-optimal;
* `Kelly.rate_proportional`: `W p = ∑ p_i log o_i - H(p)`.

Both rest on `log x ≤ x - 1`.

## References

* J. L. Kelly, *A new interpretation of information rate*, Bell Syst. Tech. J. 35 (1956).
* T. M. Cover, J. A. Thomas, *Elements of Information Theory*, Ch. 6.
-/

open Finset Real

namespace Kelly

theorem log_sub_log_le {a c : ℝ} (ha : 0 < a) (hc : 0 < c) : log a - log c ≤ a / c - 1 := by
  rw [← log_div ha.ne' hc.ne']
  exact log_le_sub_one_of_pos (div_pos ha hc)

/-! ### The binary bet -/

/-- Expected log-growth of staking the fraction `f` at odds `b : 1` with win probability `p`. -/
noncomputable def growth (p b f : ℝ) : ℝ := p * log (1 + b * f) + (1 - p) * log (1 - f)

/-- The Kelly fraction. -/
noncomputable def kelly (p b : ℝ) : ℝ := p - (1 - p) / b

theorem one_add_kelly {p b : ℝ} (hb : 0 < b) : 1 + b * kelly p b = p * (1 + b) := by
  unfold kelly; field_simp; ring

theorem one_sub_kelly {p b : ℝ} (hb : 0 < b) : 1 - kelly p b = (1 - p) * (1 + b) / b := by
  unfold kelly; field_simp; ring

/-- **Kelly's theorem**: the Kelly fraction maximizes the expected log-growth. -/
theorem growth_le {p b f : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hb : 0 < b) (hf0 : 0 < 1 + b * f)
    (hf1 : f < 1) : growth p b f ≤ growth p b (kelly p b) := by
  have hq : 0 < 1 - p := by linarith
  have h1 := log_sub_log_le hf0 (by positivity : 0 < p * (1 + b))
  have h2 := log_sub_log_le (by linarith : 0 < 1 - f) (by positivity : 0 < (1 - p) * (1 + b) / b)
  have key : p * ((1 + b * f) / (p * (1 + b)) - 1) +
      (1 - p) * ((1 - f) / ((1 - p) * (1 + b) / b) - 1) = 0 := by
    field_simp; ring
  have := add_le_add (mul_le_mul_of_nonneg_left h1 hp0.le) (mul_le_mul_of_nonneg_left h2 hq.le)
  unfold growth
  rw [one_add_kelly hb, one_sub_kelly hb]
  linarith

theorem growth_kelly {p b : ℝ} (hb : 0 < b) :
    growth p b (kelly p b) = p * log (p * (1 + b)) + (1 - p) * log ((1 - p) * (1 + b) / b) := by
  rw [growth, one_add_kelly hb, one_sub_kelly hb]

/-- Not betting has zero growth, so the Kelly growth is nonnegative. -/
theorem growth_kelly_nonneg {p b : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hb : 0 < b) :
    0 ≤ growth p b (kelly p b) := by
  have := growth_le hp0 hp1 hb (f := 0) (by simp) (by norm_num)
  simpa [growth] using this

/-- **Even odds**: the Kelly growth is `log 2 - H(p)` (in nats). -/
theorem growth_even {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    growth p 1 (kelly p 1) = log 2 + (p * log p + (1 - p) * log (1 - p)) := by
  rw [growth_kelly one_pos, div_one, one_add_one_eq_two, log_mul hp0.ne' (by norm_num),
    log_mul (by linarith) (by norm_num)]
  ring

/-! ### The horse race -/

variable {ι : Type*} [Fintype ι]

/-- Doubling rate (in nats) of the portfolio `w` against odds `o`. -/
noncomputable def rate (p o w : ι → ℝ) : ℝ := ∑ i, p i * log (w i * o i)

/-- **Proportional betting is log-optimal.** -/
theorem rate_le {p o w : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) (ho : ∀ i, 0 < o i)
    (hw : ∀ i, 0 < w i) (hw1 : ∑ i, w i = 1) : rate p o w ≤ rate p o p := by
  have key : ∀ i, p i * log (w i * o i) - p i * log (p i * o i) ≤ w i - p i := fun i => by
    rcases (hp i).eq_or_lt with h | h
    · rw [← h]; simp [(hw i).le]
    · have := log_sub_log_le (mul_pos (hw i) (ho i)) (mul_pos h (ho i))
      rw [mul_div_mul_right _ _ (ho i).ne'] at this
      have e : p i * (w i / p i - 1) = w i - p i := by field_simp
      nlinarith [mul_le_mul_of_nonneg_left this h.le]
  have := sum_le_sum fun i (_ : i ∈ univ) => key i
  rw [sum_sub_distrib, sum_sub_distrib, hp1, hw1, sub_self] at this
  unfold rate
  linarith

/-- The optimal doubling rate is `∑ p_i log o_i - H(p)`. -/
theorem rate_proportional {p o : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (ho : ∀ i, 0 < o i) :
    rate p o p = ∑ i, p i * log (o i) + ∑ i, p i * log (p i) := by
  rw [rate, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rcases (hp i).eq_or_lt with h | h
  · rw [← h]; simp
  · rw [log_mul h.ne' (ho i).ne']; ring

end Kelly
