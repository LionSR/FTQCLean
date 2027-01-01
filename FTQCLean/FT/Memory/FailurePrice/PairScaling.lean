/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Memory.FailurePrice.PairTrade
import FTQCLean.Stabilizer.CheckCost.PairLayer.PairScaling

/-!
# A continuum of optimal prices from a failure budget

Between the triple and pair scales, the number of pair
probabilities absent from the budget determines the leading
constant. This is a new minimax statement, allowing the decoder
to forgo any supports provided the worst-case error target is met.
-/

open Filter Real
open scoped Topology

namespace StabCode.Memory

variable {n b : ℕ} {p δ a c u : ℝ} {P D : ℕ → ℝ}

/-- General transition criterion, allowing arbitrary rate and
target sequences in the indicated window. -/
theorem answerRank_transition_limit (ha : 0 < a)
    (h : ∀ᶠ n : ℕ in atTop, 0 < P n ∧ (n : ℝ) * P n ≤ 1 ∧
      n.choose 3 * P n ^ 3 ≤ D n ∧ D n ≤ n * P n / 2 ∧
      a * (n : ℝ) ^ u ≤ (1 + n + pairDemand n (P n) (D n) : ℕ) ∧
      ((1 + n + pairDemand n (P n) (D n) : ℕ) : ℝ) ≤ c * (n : ℝ) ^ u) :
    Tendsto (fun n : ℕ => (answerRank n (P n) (D n) : ℝ) / logb 2 n) atTop (𝓝 u) := by
  apply pair_limit_of (b := fun n => pairDemand n (P n) (D n)) (c := c) ha
  filter_upwards [h, eventually_ge_atTop 8192] with n hn hl
  obtain ⟨hp, hs, ht, hu, hv, hw⟩ := hn
  obtain ⟨h₁, h₂⟩ := answerRank_transition hl hp hs ht hu
  exact ⟨hv, hw, h₁, by omega⟩

/-- Reduce the cost of sacrificing every pair by exactly `b`
pair probabilities, prior to any decoder choice. -/
noncomputable def pairTarget (n : ℕ) (p : ℝ) (b : ℕ) :=
  ((n.choose 2 : ℝ) - b) * p ^ 2

theorem pairDemand_target (n b : ℕ) (hp : 0 < p) :
    pairDemand n p (pairTarget n p b) = b := by
  rw [pairDemand, pairTarget, mul_div_cancel_right₀ _ (by positivity),
    sub_sub_cancel, Nat.ceil_natCast]

theorem pair_le_half (hp : 0 ≤ p) (hs : n * p ≤ 1) :
    n.choose 2 * p ^ 2 ≤ n * p / 2 := by
  have he : 2 * n.choose 2 ≤ n ^ 2 := by
    rw [Nat.choose_two_right, mul_comm, sq]
    exact (Nat.div_mul_le_self _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  have hc : (2 : ℝ) * n.choose 2 ≤ (n : ℝ) ^ 2 := by exact_mod_cast he
  linarith only [mul_le_mul_of_nonneg_right hc (sq_nonneg p),
    mul_le_mul_of_nonneg_left hs (by positivity : (0 : ℝ) ≤ n * p)]

theorem triple_le_third (hp : 0 ≤ p) (hs : n * p ≤ 1) :
    n.choose 3 * p ^ 3 ≤ n.choose 2 * p ^ 2 / 3 := by
  have he : n.choose 3 * 3 ≤ n * n.choose 2 := by
    cases n with
    | zero => decide
    | succ n =>
      rw [← Nat.add_one_mul_choose_eq n 2]
      exact Nat.mul_le_mul_left _ (Nat.choose_le_choose _ (Nat.le_succ n))
  have hc : (n.choose 3 : ℝ) * 3 ≤ n * (n.choose 2 : ℝ) := by exact_mod_cast he
  linarith only [mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ p ^ 3),
    mul_le_mul_of_nonneg_left hs (by positivity : (0 : ℝ) ≤ n.choose 2 * p ^ 2)]

theorem pairTarget_band (hp : 0 ≤ p) (hs : n * p ≤ 1) (hb : 3 * b ≤ 2 * n.choose 2) :
    n.choose 3 * p ^ 3 ≤ pairTarget n p b ∧ pairTarget n p b ≤ n * p / 2 := by
  have hc : (3 : ℝ) * b ≤ 2 * n.choose 2 := by exact_mod_cast hb
  rw [pairTarget]
  constructor
  · refine (triple_le_third hp hs).trans ?_
    linarith only [mul_le_mul_of_nonneg_right hc (sq_nonneg p)]
  exact (mul_le_mul_of_nonneg_right (sub_le_self _ (by positivity)) (sq_nonneg p)).trans
    (pair_le_half hp hs)

theorem scaledPairs_quarter (hu : u ≤ 1) (hn : 4 ≤ n) :
    3 * scaledPairs (1 / 4) u n ≤ 2 * n.choose 2 := by
  have hh : (n : ℝ) ^ (1 + u) ≤ (n : ℝ) ^ 2 := by
    rw [← rpow_natCast]
    apply rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ n by omega))
    norm_num
    linarith
  have hf : (scaledPairs (1 / 4) u n : ℝ) ≤ 1 / 4 * (n : ℝ) ^ (1 + u) :=
    Nat.floor_le (by positivity)
  have h₂ : 4 * scaledPairs (1 / 4) u n ≤ n ^ 2 := by
    have : (4 : ℝ) * scaledPairs (1 / 4) u n ≤ (n : ℝ) ^ 2 := by linarith
    exact_mod_cast this
  have he : 2 * n.choose 2 = n * (n - 1) := by
    rw [mul_comm]
    simpa only [Nat.sub_add_cancel (by omega : 1 ≤ n), Nat.choose_one_right] using
      (Nat.add_one_mul_choose_eq (n - 1) 1).symm
  rw [he, Nat.mul_sub, mul_one, ← sq]
  have : 4 * n ≤ n ^ 2 := by nlinarith
  omega

/-- **Every coefficient in `[1,2]` occurs.** Set the target
below the full pair price by `floor(n^(1+u)/4)` pair probabilities.
No faster decay than `np ≤ 1` is needed for the rate. -/
theorem answerRank_spectrum (hu : 0 ≤ u) (hv : u ≤ 1)
    (h : ∀ᶠ n : ℕ in atTop, 0 < P n ∧ (n : ℝ) * P n ≤ 1) :
    Tendsto (fun n : ℕ =>
      (answerRank n (P n) (pairTarget n (P n) (scaledPairs (1 / 4) u n)) : ℝ) / logb 2 n)
      atTop (𝓝 (1 + u)) := by
  apply answerRank_transition_limit (a := 1 / 4) (c := 1 / 4 + 2) (by norm_num)
  filter_upwards [h, eventually_ge_atTop 4] with n hn hl
  obtain ⟨h₁, h₂⟩ := pairTarget_band hn.1.le hn.2 (scaledPairs_quarter hv hl)
  rw [pairDemand_target _ _ hn.1]
  exact ⟨hn.1, hn.2, h₁, h₂, scaledPairs_count (by norm_num) hu (by omega)⟩

end StabCode.Memory
