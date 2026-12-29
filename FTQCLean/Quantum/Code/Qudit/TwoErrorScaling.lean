/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.Qudit.TwoErrors
import FTQCLean.Quantum.Code.Qudit.PowerScaling

/-!
# The optimal leading price of two-error correction

The unrestricted and stabilizer optima both cost `2 log₂ n + O(1)`.
In particular the optimal price is asymptotically half the
projective budget and two thirds of the split power-check budget.
These are new comparisons of the formally specified costs.
-/

open Real Filter
open scoped Topology

namespace QCode.Redundancy

/-- A common squeeze for any address budget in the same interval.
The lower bound can be weaker than exact Hamming packing. -/
theorem two_limit_of {r : ℕ → ℕ}
    (h : ∀ᶠ n : ℕ in atTop, n ^ 2 ≤ 2 ^ r n ∧ r n ≤ 2 * Nat.clog 2 n + 7) :
    Tendsto (fun n : ℕ => (r n : ℝ) / logb 2 n) atTop (𝓝 2) := by
  have hx : Tendsto (fun n : ℕ => logb 2 n) atTop atTop :=
    (tendsto_logb_atTop (by norm_num : (1 : ℝ) < 2)).comp tendsto_natCast_atTop_atTop
  have hu : Tendsto (fun n : ℕ => 2 + 9 / logb 2 n) atTop (𝓝 2) := by
    simpa using (hx.const_div_atTop 9).const_add 2
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
  · filter_upwards [h, eventually_gt_atTop 0, hx.eventually (eventually_gt_atTop 0)]
      with n hn hp hl
    have hh := logb_le_power (by decide : 2 ≤ 2) (by positivity : 0 < (n : ℝ) ^ 2)
      (by exact_mod_cast hn.1 : (n : ℝ) ^ 2 ≤ (2 : ℕ) ^ r n)
    rw [le_div_iff₀ hl]
    simpa [logb_pow] using hh
  filter_upwards [h, hx.eventually (eventually_gt_atTop 0)] with n hn hl
  have hh : (r n : ℝ) ≤ 2 * (Nat.clog 2 n : ℝ) + 7 := by exact_mod_cast hn.2
  have hc := clog_upper (by decide : 2 ≤ 2) n
  rw [Nat.cast_ofNat] at hc
  rw [div_le_iff₀ hl, add_mul, div_mul_cancel₀ _ hl.ne']
  linarith

private theorem addresses {r n : ℕ} (h : 2 * Nat.clog 2 n + 1 ≤ r) :
    n ^ 2 ≤ 2 ^ r := by
  apply (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide : 1 < 2) n) 2).trans
  rw [← pow_mul, mul_comm]
  exact Nat.pow_le_pow_right (by decide) (by omega)

/-- Minimum redundancy for *all* binary quantum subspace codes with
whole logical qubits and correction of any two errors. -/
theorem two_limit :
    Tendsto (fun n : ℕ => (optimal 2 n 2 : ℝ) / logb 2 n) atTop (𝓝 2) := by
  apply two_limit_of
  filter_upwards [eventually_ge_atTop 8192] with n hn
  obtain ⟨hl, hs, hu⟩ := two_band hn
  exact ⟨addresses hl, hs.trans hu⟩

/-- The least stabilizer rank has the same leading constant. -/
theorem _root_.StabCode.leastRank_five_limit :
    Tendsto (fun n : ℕ => (StabCode.leastRank n 5 : ℝ) / logb 2 n) atTop (𝓝 2) := by
  apply two_limit_of
  filter_upwards [eventually_ge_atTop 8192] with n hn
  obtain ⟨hl, hs, hu⟩ := two_band hn
  exact ⟨addresses (hl.trans hs), hu⟩

private theorem two_optimal_location :
    Tendsto (fun n : ℕ => (optimal 2 n 2 : ℝ) / location 2 n 2) atTop (𝓝 1) := by
  have hx : Tendsto (fun n : ℕ => logb 2 n) atTop atTop :=
    (tendsto_logb_atTop (by norm_num : (1 : ℝ) < 2)).comp tendsto_natCast_atTop_atTop
  have hd : Tendsto (fun n : ℕ => location 2 n 2 / logb 2 n) atTop (𝓝 2) := by
    have hh : Tendsto (fun n : ℕ => 2 - 2 / logb 2 n) atTop (𝓝 2) := by
      simpa using (hx.const_div_atTop 2).const_sub 2
    refine hh.congr' ?_
    filter_upwards [eventually_gt_atTop 0, hx.eventually (eventually_gt_atTop 0)] with n hn hp
    rw [location, Nat.cast_ofNat, logb_div (by positivity) (by norm_num),
      logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    field_simp
  have ht := two_limit.div hd (by norm_num)
  rw [div_self (by norm_num : (2 : ℝ) ≠ 0)] at ht
  refine ht.congr' ?_
  filter_upwards [hx.eventually (eventually_gt_atTop 0)] with n hn
  exact div_div_div_cancel_right₀ hn.ne' _ _

/-- Asymptotic ratio to the projective Gilbert–Varshamov cost. -/
theorem two_projective_ratio :
    Tendsto (fun n : ℕ => (optimal 2 n 2 : ℝ) / sufficient 2 n 2) atTop (𝓝 (1 / 2)) := by
  have hs : Tendsto (fun n : ℕ => (n : ℝ) / (2 : ℕ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num)
  have hh := (sparse_costs (N := id) (T := fun _ => 2) (by decide : 2 ≤ 2) hs).2
  refine (two_optimal_location.div hh (by norm_num)).congr' ?_
  have hx := (tendsto_logb_atTop (by norm_num : 1 < ((2 : ℕ) : ℝ))).comp hs
  filter_upwards [hx.eventually (eventually_gt_atTop 0)] with n hn
  exact div_div_div_cancel_right₀ (show 0 < location 2 n 2 from mul_pos (by norm_num) hn).ne' _ _

/-- Asymptotic ratio to the shared split power-check construction. -/
theorem two_split_ratio :
    Tendsto (fun n : ℕ => (optimal 2 n 2 : ℝ) / PowerChecks.splitCost 2 n 2)
      atTop (𝓝 (2 / 3)) := by
  have hh := PowerChecks.fixed (q := 2) (Nat.prime_two.isPrimePow) (by decide : 1 ≤ 2)
  have ht := two_optimal_location.div hh (by norm_num [PowerChecks.count])
  norm_num [PowerChecks.count] at ht
  refine ht.congr' ?_
  have hs : Tendsto (fun n : ℕ => (n : ℝ) / (2 : ℕ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num)
  have hx := (tendsto_logb_atTop (by norm_num : 1 < ((2 : ℕ) : ℝ))).comp hs
  filter_upwards [hx.eventually (eventually_gt_atTop 0)] with n hn
  exact div_div_div_cancel_right₀ (show 0 < location 2 n 2 from mul_pos (by norm_num) hn).ne' _ _

end QCode.Redundancy
