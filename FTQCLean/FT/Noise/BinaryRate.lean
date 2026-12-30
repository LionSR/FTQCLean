/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Log

/-!
# Physical rate in bits and the cost of logarithmic side factors

Shared estimates for low-noise resource questions. A whole number of
bits gives a two-sided dyadic bound, and rounding a logarithmic factor
up to a whole bit has negligible relative cost at large demand.
-/

open Filter Topology Real

namespace BinaryRate

noncomputable section

/-- Base-two negative logarithm of the physical or effective rate. -/
def bits (p : ℝ) : ℝ := log p⁻¹ / log 2

theorem tendsto_bits {ι : Type*} {l : Filter ι} {P : ι → ℝ}
    (hp : Tendsto P l (𝓝[>] 0)) : Tendsto (fun i => bits (P i)) l atTop :=
  (tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero.comp hp)).atTop_div_const
    (log_pos (by norm_num))

theorem rate_band {p : ℝ} {a b : ℕ} (hp : 0 < p) (hl : (a : ℝ) ≤ bits p)
    (hu : bits p ≤ b) : 1 / 2 ^ b ≤ p ∧ p ≤ 1 / 2 ^ a := by
  have h2 : 0 < log 2 := log_pos (by norm_num)
  rw [bits,le_div_iff₀ h2] at hl
  rw [bits,div_le_iff₀ h2] at hu
  rw [one_div,one_div]
  constructor
  · have h : p⁻¹ ≤ 2 ^ b := by
      rw [← log_le_log_iff (by positivity) (by positivity),log_pow]
      exact hu
    simpa using (inv_le_inv₀ (by positivity) (by positivity)).mpr h
  · have h : 2 ^ a ≤ p⁻¹ := by
      rw [← log_le_log_iff (by positivity) (by positivity),log_pow]
      exact hl
    simpa using (inv_le_inv₀ (by positivity) (by positivity)).mpr h

theorem floor_band {p : ℝ} (hp : 0 < p) (hr : 0 ≤ bits p) :
    1 / 2 ^ (⌊bits p⌋₊ + 1) ≤ p ∧ p ≤ 1 / 2 ^ ⌊bits p⌋₊ := by
  refine rate_band hp (Nat.floor_le hr) ?_
  push_cast
  exact (Nat.lt_floor_add_one _).le

theorem clog_negligible :
    Tendsto (fun n : ℕ => (Nat.clog 2 (n + 1) : ℝ) / n) atTop (𝓝 0) := by
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hl : Tendsto (fun n : ℕ => log n / n) atTop (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hn
  have hu : Tendsto (fun n : ℕ => log n / n / log 2 + 1 / (n : ℝ)) atTop (𝓝 0) := by
    simpa using (hl.div_const (log 2)).add (hn.const_div_atTop 1)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (Eventually.of_forall fun _ => by positivity) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hc : Nat.clog 2 (n + 1) ≤ Nat.log 2 n + 1 :=
    Nat.clog_le_of_le_pow (Nat.lt_pow_succ_log_self (by decide) n)
  have he : (2 : ℝ) ^ Nat.log 2 n ≤ n := by
    exact_mod_cast Nat.pow_log_le_self 2 hn.ne'
  have ht : (Nat.log 2 n : ℝ) ≤ log n / log 2 := by
    rw [le_div_iff₀ (log_pos (by norm_num)),← log_pow]
    exact log_le_log (by positivity) he
  rw [div_right_comm (log n),← add_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact le_trans (by exact_mod_cast hc : (Nat.clog 2 (n + 1) : ℝ) ≤ (Nat.log 2 n : ℝ) + 1)
    (by linarith)

end

end BinaryRate
