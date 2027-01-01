/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Erasure.Line.Windows
import FTQCLean.FT.Erasure.Hazard.Capacity
import FTQCLean.FT.Erasure.Hazard.Channel

/-!
# Quantum capacity for sliding loss windows on an open chain

A length-w gate hazard at each of n + 1 − w starts fires at rate p.
Atom losses are correlated and both end regions have lower rates.
Their total correction to the mean is at most w(w−1)p. For 2wp ≤ 1,
the quantum capacity in qubits per site equals 2(1−p)^w − 1.
-/

open Finset Filter PatternLoss
open scoped Topology

namespace HazardLoss.Line

variable {n w : ℕ} {p : ℝ}

private theorem pow_sub_le (hp : 0 ≤ p) (hp' : p ≤ 1) {m : ℕ} (hm : m ≤ w) :
    (1 - p) ^ m - (1 - p) ^ w ≤ (w - (m : ℝ)) * p := by
  have h : 1 - ((w : ℝ) - m) * p ≤ (1 - p) ^ (w - m) := by
    simpa only [mul_neg, sub_eq_add_neg, Nat.cast_sub hm] using
      one_add_mul_le_pow (show -2 ≤ -p by linarith) (w - m)
  have hq := sub_nonneg.2 hp'
  calc
    _ = (1 - p) ^ m * (1 - (1 - p) ^ (w - m)) := by
      rw [mul_sub, mul_one, ← pow_add, Nat.add_sub_of_le hm]
    _ ≤ 1 - (1 - p) ^ (w - m) :=
      mul_le_of_le_one_left (sub_nonneg.2 (pow_le_one₀ hq (sub_le_self _ hp)))
        (pow_le_one₀ hq (sub_le_self _ hp))
    _ ≤ _ := by linarith

/-- The entire finite-size boundary correction, in expected erased sites. -/
theorem boundary (n w : ℕ) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    (n : ℝ) * (1 - (1 - p) ^ w) - w * ((w : ℝ) - 1) * p ≤
      (∑ i, rate (window n w) (fun _ => p) i) ∧
    (∑ i, rate (window n w) (fun _ => p) i) ≤ (n : ℝ) * (1 - (1 - p) ^ w) := by
  have hc (r : ℝ) : (n : ℝ) * r = ∑ _ : Fin n, r := by
    rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin]
  constructor
  · rw [sub_le_comm, hc, ← sum_sub_distrib]
    refine le_trans (b := ∑ i : Fin n, (w - ((incident (window n w) i).card : ℝ)) * p)
      (sum_le_sum fun i _ => ?_) ?_
    · rw [rate_uniform _ p rfl]
      linarith only [pow_sub_le hp hp' (card_incident (w := w) i)]
    rw [← sum_mul, sum_sub_distrib, ← sum_card]
    simp only [card_window, sum_const, card_univ, nsmul_eq_mul, Fintype.card_fin]
    have h : (n : ℝ) + 1 ≤ ((n + 1 - w : ℕ) : ℝ) + w := by
      exact_mod_cast (show n + 1 ≤ n + 1 - w + w by omega)
    refine mul_le_mul_of_nonneg_right ?_ hp
    linarith only [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α := ℝ) w)]
  · rw [hc]
    refine sum_le_sum fun i _ => ?_
    rw [rate_uniform _ p rfl]
    exact sub_le_sub_left (pow_le_pow_of_le_one (sub_nonneg.2 hp') (sub_le_self _ hp)
      (card_incident i)) _

theorem fraction_limit (w : ℕ) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    Tendsto (fun n : ℕ => (∑ i, rate (window n w) (fun _ => p) i) / n)
      atTop (𝓝 (1 - (1 - p) ^ w)) := by
  let a : ℝ := w * ((w : ℝ) - 1) * p
  have hl : Tendsto (fun n : ℕ => (1 - (1 - p) ^ w) - a / n)
      atTop (𝓝 (1 - (1 - p) ^ w)) := by
    simpa using tendsto_const_nhds (x := (1 - (1 - p) ^ w)) |>.sub
      (tendsto_const_div_atTop_nhds_zero_nat a)
  refine hl.squeeze' tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : 0 < (n : ℝ) := Nat.cast_pos.2 hn
    rw [le_div_iff₀ hn', sub_mul, div_mul_cancel₀ _ hn'.ne', mul_comm]
    exact (boundary n w hp hp').1
  · filter_upwards [eventually_gt_atTop 0] with n hn
    rw [div_le_iff₀ (by positivity), mul_comm]
    exact (boundary n w hp hp').2

/-- **Exact open-chain capacity.** The converse holds for arbitrary
quantum encoders and decoders, even at p = 1/(2w). -/
theorem capacity (hw : 0 < w) (hp : 0 ≤ p) (h : 2 * w * p ≤ 1) :
    IsGreatest {R : ℝ | Achievable (fun n => lost (window n w))
      (fun _ => faultWeight (fun _ => p)) R} (2 * (1 - p) ^ w - 1) := by
  have hp' := (rates hw hp h).lt.le
  rw [show 2 * (1 - p) ^ w - 1 = 1 - 2 * (1 - (1 - p) ^ w) by ring]
  refine capacity_of_paired (fun n => window n w) (B := fun _ => w)
    (fun _ _ => hp) (fun _ _ => hp') (Eventually.of_forall fun n => ?_)
    (tendsto_const_div_atTop_nhds_zero_nat (w : ℝ)) (fraction_limit w hp hp')
    (Eventually.of_forall fun n => ?_)
  · exact ⟨hw, fun j => (card_window j).le⟩
  obtain ⟨Q, _⟩ := paired n hw hp h
  exact ⟨Q⟩

end HazardLoss.Line
