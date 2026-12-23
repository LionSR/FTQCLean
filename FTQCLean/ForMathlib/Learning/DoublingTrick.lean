/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# The doubling trick

Many online algorithms (Hedge, online gradient descent, ...) achieve regret `c √n` only when
the horizon `n` is known in advance, because their step size is tuned to `n`.  The *doubling
trick* removes this assumption: restart the algorithm at times `2^k - 1`, running epoch `k`
on the block `[2^k - 1, 2^{k+1} - 1)` of length `2^k`, tuned to that length.

If on every epoch, and on every prefix of an epoch, the regret is at most `c √(2^k)`, then
for every horizon `T` the total regret is at most `c · √2/(√2 - 1) · √(T + 1)`, i.e. only a
constant factor `≈ 3.41` is lost.

## Main results

* `sum_range_eq_sum_epochs`: `[0, 2^K - 1)` is the union of epochs `0, …, K - 1`.
* `sum_sqrt_two_pow_le`: `∑_{k ≤ K} √(2^k) ≤ √2/(√2-1) · √(2^K)`.
* `doubling_le`: the doubling-trick bound for an arbitrary per-round quantity `g`.
* `doubling_regret_le`: the doubling-trick regret bound against every fixed action.
-/

open Finset Real

namespace DoublingTrick

/-- Epoch `k`: the rounds `[2^k - 1, 2^{k+1} - 1)`, of length `2^k`. -/
def epoch (k : ℕ) : Finset ℕ := Ico (2 ^ k - 1) (2 ^ (k + 1) - 1)

lemma start_le (k : ℕ) : 2 ^ k - 1 ≤ 2 ^ (k + 1) - 1 := by
  have : 2 ^ k ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ k)
  omega

lemma card_epoch (k : ℕ) : (epoch k).card = 2 ^ k := by
  have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  rw [epoch, Nat.card_Ico, pow_succ]
  omega

/-- The rounds before `2^K - 1` split into the epochs `0, …, K - 1`. -/
theorem sum_range_eq_sum_epochs (g : ℕ → ℝ) (K : ℕ) :
    ∑ t ∈ range (2 ^ K - 1), g t = ∑ k ∈ range K, ∑ t ∈ epoch k, g t := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [sum_range_succ, ← ih, epoch, sum_range_add_sum_Ico g (start_le K)]

lemma sqrt_two_pow (k : ℕ) : √((2 : ℝ) ^ k) = √2 ^ k := by
  rw [show (2 : ℝ) ^ k = (√2 ^ k) ^ 2 by
    rw [← pow_mul, mul_comm, pow_mul, sq_sqrt (by norm_num)], sqrt_sq (by positivity)]

lemma one_lt_sqrt_two : (1 : ℝ) < √2 := by
  rw [show (1 : ℝ) = √1 by simp]
  exact sqrt_lt_sqrt (by norm_num) (by norm_num)

/-- The geometric sum of epoch bounds. -/
theorem sum_sqrt_two_pow_le (K : ℕ) :
    ∑ k ∈ range (K + 1), √((2 : ℝ) ^ k) ≤ √2 / (√2 - 1) * √((2 : ℝ) ^ K) := by
  have hr := one_lt_sqrt_two
  have hr1 : (0 : ℝ) < √2 - 1 := by linarith
  simp only [sqrt_two_pow]
  rw [geom_sum_eq hr.ne', div_mul_eq_mul_div, div_le_div_iff_of_pos_right hr1, pow_succ']
  have : (0 : ℝ) ≤ √2 ^ K := by positivity
  linarith

/-- **The doubling trick.**  Let `g t` be any per-round quantity (e.g. the instantaneous
regret against a fixed comparator).  If its sum over every prefix of every epoch `k` is at most
`c √(2^k)`, then its sum over the first `T` rounds is at most `c √2/(√2-1) √(T+1)`. -/
theorem doubling_le (g : ℕ → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ k s, 2 ^ k - 1 ≤ s → s ≤ 2 ^ (k + 1) - 1 →
      ∑ t ∈ Ico (2 ^ k - 1) s, g t ≤ c * √((2 : ℝ) ^ k)) (T : ℕ) :
    ∑ t ∈ range T, g t ≤ c * (√2 / (√2 - 1)) * √((T : ℝ) + 1) := by
  set K := Nat.log 2 (T + 1)
  have hK1 : 2 ^ K ≤ T + 1 := Nat.pow_log_le_self 2 (by omega)
  have hK2 : T + 1 < 2 ^ (K + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have hle : 2 ^ K - 1 ≤ T := by omega
  rw [← sum_range_add_sum_Ico g hle, sum_range_eq_sum_epochs]
  have hfull : ∑ k ∈ range K, ∑ t ∈ epoch k, g t ≤ ∑ k ∈ range K, c * √((2 : ℝ) ^ k) :=
    sum_le_sum fun k _ => h k _ (start_le k) le_rfl
  have hlast := h K T hle (by omega)
  have hgeom := sum_sqrt_two_pow_le K
  rw [sum_range_succ] at hgeom
  have hT : √((2 : ℝ) ^ K) ≤ √((T : ℝ) + 1) := by
    apply sqrt_le_sqrt
    exact_mod_cast hK1
  have hpos : 0 ≤ √2 / (√2 - 1) := by
    have := one_lt_sqrt_two
    exact div_nonneg (sqrt_nonneg _) (by linarith)
  calc ∑ k ∈ range K, ∑ t ∈ epoch k, g t + ∑ t ∈ Ico (2 ^ K - 1) T, g t
      ≤ ∑ k ∈ range K, c * √((2 : ℝ) ^ k) + c * √((2 : ℝ) ^ K) := add_le_add hfull hlast
    _ = c * (∑ k ∈ range K, √((2 : ℝ) ^ k) + √((2 : ℝ) ^ K)) := by rw [mul_add, mul_sum]
    _ ≤ c * (√2 / (√2 - 1) * √((2 : ℝ) ^ K)) := mul_le_mul_of_nonneg_left hgeom hc
    _ ≤ c * (√2 / (√2 - 1) * √((T : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hT hpos) hc
    _ = c * (√2 / (√2 - 1)) * √((T : ℝ) + 1) := by ring

/-- **Doubling-trick regret bound.**  `x t` is the learner's loss at round `t` and `ℓ t a` the
loss of action `a`.  If the restarted algorithm has regret at most `c √(2^k)` against every
action on every prefix of epoch `k`, then the overall regret after `T` rounds, against every
fixed action, is at most `c √2/(√2-1) √(T+1)`, with no knowledge of `T`. -/
theorem doubling_regret_le {A : Type*} (x : ℕ → ℝ) (ℓ : ℕ → A → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ k s a, 2 ^ k - 1 ≤ s → s ≤ 2 ^ (k + 1) - 1 →
      ∑ t ∈ Ico (2 ^ k - 1) s, x t - ∑ t ∈ Ico (2 ^ k - 1) s, ℓ t a ≤ c * √((2 : ℝ) ^ k))
    (T : ℕ) (a : A) :
    ∑ t ∈ range T, x t - ∑ t ∈ range T, ℓ t a ≤ c * (√2 / (√2 - 1)) * √((T : ℝ) + 1) := by
  rw [← sum_sub_distrib]
  exact doubling_le (fun t => x t - ℓ t a) hc
    (fun k s h1 h2 => by rw [sum_sub_distrib]; exact h k s a h1 h2) T

end DoublingTrick
