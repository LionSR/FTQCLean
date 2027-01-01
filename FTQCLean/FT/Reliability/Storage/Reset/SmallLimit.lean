/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/
import FTQCLean.FT.Reliability.Storage.Reset.SmallSupply
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Sharp gain from resets larger than the square root of the width

Suppose k/n tends to zero and k²/n tends to infinity. A mean supply
of k fresh qubits buys asymptotically √(nk log(2)/2) correctable faults
per reset. The upper bound allows arbitrary schedules and the lower
bound uses equal intervals with k fresh qubits each time.
-/

open Filter Real
open scoped Topology

namespace Reliability.ExactMemory.LocalFaults.Supply

variable {a : ℝ} {k : ℕ → ℕ}

private theorem coefficients (ha : a < √(log 2 / 2)) :
    ∃ (K : ℕ) (v : ℝ), 4 ≤ K ∧ 0 ≤ v ∧ v ≤ 1 ∧ a < v - 4 / K ∧
      2 * v ^ 2 + 17 / K ≤ log 2 := by
  have hp := log_pos (by norm_num : (1 : ℝ) < 2)
  obtain ⟨v, hv, hc⟩ := exists_between (max_lt ha (by positivity : 0 < √(log 2 / 2)))
  obtain ⟨hav, hv'⟩ := max_lt_iff.mp hv
  have hh : v ^ 2 < log 2 / 2 := by
    simpa only [sq_sqrt (by positivity : 0 ≤ log 2 / 2)] using pow_lt_pow_left₀ hc hv'.le
      (by decide : (2 : ℕ) ≠ 0)
  have hv₁ : v ≤ 1 := hc.le.trans (sqrt_le_one.mpr
    (by linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]))
  have hl := (tendsto_const_div_atTop_nhds_zero_nat (4 : ℝ)).eventually
    (gt_mem_nhds (show 0 < v - a by linarith))
  have hu := (tendsto_const_div_atTop_nhds_zero_nat (17 : ℝ)).eventually
    (gt_mem_nhds (show 0 < log 2 - 2 * v ^ 2 by linarith))
  obtain ⟨K, h₁, h₂, hK⟩ := (hl.and (hu.and (eventually_ge_atTop 4))).exists
  exact ⟨K, v, hK, hv'.le, hv₁, by linarith, by linarith⟩

private theorem large (hk : Tendsto (fun n ↦ (k n : ℝ) ^ 2 / n) atTop atTop) :
    ∀ᶠ n in atTop, 0 < k n := by
  filter_upwards [hk.eventually (eventually_gt_atTop 0)] with n hn
  by_contra! h
  simp [Nat.eq_zero_of_le_zero h] at hn

private theorem eventual_lower (hl : Tendsto (fun n ↦ (k n : ℝ) / n) atTop (𝓝 0))
    (hu : Tendsto (fun n ↦ (k n : ℝ) ^ 2 / n) atTop atTop)
    (ha : a < √(log 2 / 2)) :
    ∀ᶠ n in atTop, a < spacing n (k n) / √((n : ℝ) * k n) := by
  obtain ⟨K, v, hK, hv, hv', h₁, h₂⟩ := coefficients ha
  have hp : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  have h₃ := hl.eventually (gt_mem_nhds (by positivity : 0 < 1 / (K : ℝ) ^ 2))
  have h₄ := hu.eventually (eventually_ge_atTop (160000 * (K : ℝ) ^ 9))
  filter_upwards [h₃, h₄, large hu, eventually_gt_atTop 0] with n he hf hk hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have he' : K ^ 2 * k n ≤ n := by
    have hh := (div_lt_div_iff₀ hn' (by positivity : 0 < (K : ℝ) ^ 2)).mp he
    rw [one_mul, mul_comm] at hh
    exact_mod_cast hh.le
  have hf' : 160000 * K ^ 9 * n ≤ k n ^ 2 := by exact_mod_cast (le_div_iff₀ hn').mp hf
  exact h₁.trans_le ((le_div_iff₀ (by positivity)).mpr
    (spacing_small hK hk he' hf' hv hv' h₂))

private theorem eventual_upper (hu : Tendsto (fun n ↦ (k n : ℝ) ^ 2 / n) atTop atTop)
    (ha : √(log 2 / 2) < a) :
    ∀ᶠ n in atTop, gain n (k n) / √((n : ℝ) * k n) < a := by
  have h₁ : Tendsto (fun n : ℕ ↦ 1 / √(n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have h₂ := (((tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).const_add 1).mul_const
    (log 2 / 2)).sqrt
  rw [add_zero, one_mul] at h₂
  have h₃ := h₁.add h₂
  rw [zero_add] at h₃
  filter_upwards [h₃.eventually (gt_mem_nhds ha), large hu, eventually_gt_atTop 0] with n hh hk hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hk' : (1 : ℝ) ≤ k n := by exact_mod_cast hk
  apply lt_of_le_of_lt (div_le_div_of_nonneg_right (gain_sqrt n (k n)) (sqrt_nonneg _))
  apply lt_of_le_of_lt _ hh
  rw [add_div]
  refine add_le_add (one_div_le_one_div_of_le (by positivity)
    (sqrt_le_sqrt (le_mul_of_one_le_right hn'.le hk'))) ?_
  have hlog := log_pos (by norm_num : (1 : ℝ) < 2)
  rw [← sqrt_div (by positivity)]
  apply le_of_eq
  congr 1
  field_simp

/-- Equal intervals suffice with this sharp constant. -/
theorem spacing_small_limit (hl : Tendsto (fun n ↦ (k n : ℝ) / n) atTop (𝓝 0))
    (hu : Tendsto (fun n ↦ (k n : ℝ) ^ 2 / n) atTop atTop) :
    Tendsto (fun n ↦ (spacing n (k n) : ℝ) / √((n : ℝ) * k n)) atTop
      (𝓝 √(log 2 / 2)) := by
  refine tendsto_order.mpr ⟨fun _ ha ↦ eventual_lower hl hu ha, fun _ ha ↦ ?_⟩
  filter_upwards [eventual_upper hu ha] with n hn
  exact lt_of_le_of_lt (div_le_div_of_nonneg_right (spacing_le_gain n (k n)) (sqrt_nonneg _)) hn

/-- Optimizing all the intervals and their supplies gives the same
limit. There is no bound on the number of intervals in one period. -/
theorem gain_small_limit (hl : Tendsto (fun n ↦ (k n : ℝ) / n) atTop (𝓝 0))
    (hu : Tendsto (fun n ↦ (k n : ℝ) ^ 2 / n) atTop atTop) :
    Tendsto (fun n ↦ gain n (k n) / √((n : ℝ) * k n)) atTop (𝓝 √(log 2 / 2)) := by
  refine tendsto_order.mpr ⟨fun _ ha ↦ ?_, fun _ ha ↦ eventual_upper hu ha⟩
  filter_upwards [eventual_lower hl hu ha] with n hn
  exact hn.trans_le (div_le_div_of_nonneg_right (spacing_le_gain n (k n)) (sqrt_nonneg _))

end Reliability.ExactMemory.LocalFaults.Supply
