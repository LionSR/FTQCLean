/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Counting.Peierls.ExclusiveConverse
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Sum

/-!
# Necessary reliability budgets from disjoint crossings

These are new inverse estimates for `MatchingGraph.crossingBound`.
A small integer comparison can rule out distances, even with very
many rounds. The simpler bound using the largest binomial coefficient
also keeps the leading coefficient in the low-noise limit.
-/

open Finset IndependentAmbiguity

namespace MatchingGraph

variable {m n k : ℕ} {p : ℝ}

theorem rowLoss_nonneg (hp : 0 ≤ p) (hp1 : p ≤ 1) (m : ℕ) :
    0 ≤ rowLoss m p :=
  mul_nonneg (by positivity) (pairMass_nonneg hp hp1 m)

private theorem half_pairMass (m : ℕ) : pairMass m (1 / 2) = 1 / 2 ^ (m + 1) := by
  rw [pairMass,show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,← pow_add,
    show (m + 2) / 2 + (m + 1) / 2 = m + 1 by omega,one_div_pow]

theorem rowLoss_le_one (hp : 0 ≤ p) (hp1 : p ≤ 1 / 2) (m : ℕ) :
    rowLoss m p ≤ 1 := by
  unfold rowLoss
  refine (mul_le_mul_of_nonneg_left (pairMass_mono hp hp1 le_rfl m) (by positivity)).trans ?_
  rw [half_pairMass,← mul_div_assoc,mul_one,div_le_iff₀ (by positivity),one_mul,pow_succ']
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.choose_le_two_pow m _) (by norm_num)

/-- A rational lower bound that tends to one half when the expected
number of ambiguous rows tends to infinity. -/
theorem crossingBound_lower (hp : 0 ≤ p) (hp1 : p ≤ 1 / 2) {u : ℝ} (hu : 0 ≤ u)
    (h : 2 * u ≤ n * rowLoss m p) : u / (1 + 2 * u) ≤ crossingBound m n p := by
  let z := rowLoss m p
  have hz : 0 ≤ z := rowLoss_nonneg hp (by linarith) m
  have hz1 : z ≤ 1 := rowLoss_le_one hp hp1 m
  have hz' : 0 ≤ 1 - z := by linarith
  have hub : (1 - z) ^ n * (1 + n * z) ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left (one_add_mul_le_pow (a := z) (by linarith) n)
      (pow_nonneg hz' _)).trans ?_
    rw [← mul_pow]
    exact pow_le_one₀ (mul_nonneg hz' (by positivity)) (by nlinarith)
  have hv : (1 - z) ^ n * (1 + 2 * u) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl h) (pow_nonneg hz' n)).trans hub
  unfold crossingBound
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  unfold z at hv
  linarith only [hv]

/-- A product bound with a short integer test even for very large `n`. -/
theorem rowLoss_necessary (hp : 0 ≤ p) (hp1 : p ≤ 1 / 2)
    (h : crossingBound m n p ≤ 1 / 2 ^ k) :
    n * ((m.choose ((m + 1) / 2) : ℝ) * pairMass m p) * (2 ^ k - 2) ≤ 1 := by
  let u := n * ((m.choose ((m + 1) / 2) : ℝ) * pairMass m p)
  have hu : 0 ≤ u := mul_nonneg (Nat.cast_nonneg _)
    (mul_nonneg (Nat.cast_nonneg _) (pairMass_nonneg hp (by linarith) m))
  have ht : 2 * u ≤ n * rowLoss m p := by unfold u rowLoss; exact le_of_eq (by ring)
  have he := (crossingBound_lower hp hp1 hu ht).trans h
  rw [div_le_div_iff₀ (by positivity) (by positivity)] at he
  change u * (2 ^ k - 2) ≤ 1
  linarith only [he]

/-- Necessary reliability test for a bit rate `u/v` on `n`
independent crossings of length `m+1`. -/
def Necessary (u v n k m : ℕ) : Prop :=
  n * m.choose ((m + 1) / 2) * u ^ ((m + 2) / 2) * (v - u) ^ ((m + 1) / 2) *
    (2 ^ k - 2) ≤ v ^ (m + 1)

instance (u v n k m : ℕ) : Decidable (Necessary u v n k m) := by
  unfold Necessary
  infer_instance

theorem necessary_of_crossingBound {u v : ℕ} (hv : 0 < v) (hu : 2 * u ≤ v) (hk : 1 ≤ k)
    (h : crossingBound m n ((u : ℝ) / v) ≤ 1 / 2 ^ k) : Necessary u v n k m := by
  have hv' : 0 < (v : ℝ) := by exact_mod_cast hv
  have hu' : (u : ℝ) / v ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hv' (by norm_num),one_mul,mul_comm]
    exact_mod_cast hu
  have h' := rowLoss_necessary (by positivity) hu' h
  have he : (1 : ℝ) - u / v = (v - (u : ℝ)) / v := by
    rw [sub_div,div_self hv'.ne']
  rw [pairMass,he,div_pow,div_pow,div_mul_div_comm,← pow_add,
    show (m + 2) / 2 + (m + 1) / 2 = m + 1 by omega,← mul_div_assoc,← mul_div_assoc,
    div_mul_eq_mul_div,div_le_iff₀ (by positivity),one_mul] at h'
  have hk' : 2 ≤ (2 : ℕ) ^ k :=
    le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hk)
  unfold Necessary
  rw [← Nat.cast_le (α := ℝ)]
  push_cast [Nat.cast_sub (show u ≤ v by omega),Nat.cast_sub hk']
  convert h' using 1
  ring

theorem middle_choose (m : ℕ) : 2 ^ m ≤ (m + 1) * m.choose ((m + 1) / 2) := by
  rw [← Nat.sum_range_choose,show (m + 1) / 2 = m - m / 2 by omega,
    Nat.choose_symm (by omega : m / 2 ≤ m)]
  refine (sum_le_sum fun i _ => Nat.choose_le_middle i m).trans_eq ?_
  simp

/-- Absorb the central binomial prefactor using the transverse width. -/
theorem pow_le_rowLoss (hp : 0 ≤ p) (hp1 : p ≤ 1 / 2) (m : ℕ) :
    (2 * p) ^ ((m + 2) / 2) ≤ (m + 1 : ℝ) * rowLoss m p := by
  have hc : (2 : ℝ) ^ m ≤ (m + 1 : ℝ) * m.choose ((m + 1) / 2) := by
    exact_mod_cast middle_choose m
  calc
    _ ≤ (2 * p) ^ ((m + 2) / 2) * (2 * (1 - p)) ^ ((m + 1) / 2) :=
        le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by linarith))
    _ = 2 * 2 ^ m * pairMass m p := by
        rw [mul_pow,mul_pow,pairMass,show (2 : ℝ) * 2 ^ m =
            2 ^ ((m + 2) / 2) * 2 ^ ((m + 1) / 2) by
          rw [← pow_add,show (m + 2) / 2 + (m + 1) / 2 = m + 1 by omega,pow_succ']]
        ring
    _ ≤ 2 * ((m + 1 : ℝ) * m.choose ((m + 1) / 2)) * pairMass m p :=
        mul_le_mul_of_nonneg_right (by gcongr) (pairMass_nonneg hp (by linarith) m)
    _ = _ := by unfold rowLoss; ring

/-- Necessary bit budget with two families of rows per round. -/
theorem crossing_budget {D : ℕ} (hp : 0 ≤ p) (hp1 : p ≤ 1 / 2) (hk : 1 ≤ k)
    (h : crossingBound m (2 * D * (m + 1)) p ≤ 1 / 2 ^ k) :
    D * (2 ^ k - 2) * (2 * p) ^ ((m + 2) / 2) ≤ (1 : ℝ) := by
  have h' := rowLoss_necessary hp hp1 h
  have h2 : (2 : ℝ) ≤ 2 ^ k :=
    le_trans (by norm_num : (2 : ℝ) ≤ 2 ^ 1) (pow_le_pow_right₀ (by norm_num) hk)
  refine (mul_le_mul_of_nonneg_left (pow_le_rowLoss hp hp1 m)
    (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr h2))).trans ?_
  unfold rowLoss
  push_cast at h'
  linarith only [h']

/-- A direct finite lower bound, retaining the odd-distance power. -/
theorem crossingBound_two_rows (hp : 0 ≤ p) (hp1 : p ≤ 1 / 2) (m D : ℕ) :
    let u := D * (2 * p) ^ ((m + 2) / 2)
    u / (1 + 2 * u) ≤ crossingBound m (2 * D * (m + 1)) p := by
  dsimp only
  apply crossingBound_lower hp hp1 (by positivity)
  push_cast
  linarith only [mul_le_mul_of_nonneg_left (pow_le_rowLoss hp hp1 m)
    (Nat.cast_nonneg (α := ℝ) D)]

end MatchingGraph
