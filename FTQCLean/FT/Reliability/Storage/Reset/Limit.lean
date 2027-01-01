/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/
import FTQCLean.FT.Reliability.Storage.Reset.Construction

/-!
# Optimal timing for a supply proportional to the width

Suppose the mean number of fresh qubits per reset, divided by the
width, tends to one minus the binary entropy in bits of p ∈ [0,1/2].
Then the optimal mean number of faults per reset, divided by the
width, tends to 1/2 − p. The same limit holds if every reset uses
the same number of qubits after the same number of rounds.

The upper bound uses a tangent to binary entropy just to the left
of p. The lower bound starts the idle register just to the right of p
and takes a sufficiently large but fixed active code.
-/

open Filter Real
open scoped Topology

namespace Reliability.ExactMemory.LocalFaults.Supply

variable {p q a : ℝ} {k : ℕ → ℕ}

private theorem budget_limit (hk : Tendsto (fun n ↦ (k n : ℝ) / n) atTop
    (𝓝 (1 - binEntropy p / log 2))) :
    Tendsto (fun n ↦ log 2 * k n / (n : ℝ)) atTop (𝓝 (log 2 - binEntropy p)) := by
  have he := hk.const_mul (log 2)
  have hl := log_pos (by norm_num : (1 : ℝ) < 2)
  rw [mul_sub, mul_one, mul_div_cancel₀ _ hl.ne'] at he
  simpa only [mul_div_assoc] using he

theorem allowance_limit :
    Tendsto (fun n : ℕ ↦ (log ((n : ℝ) + 1) + log 2) / n) atTop (𝓝 0) := by
  have hn : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hh := (tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp hn
  have he : Tendsto (fun n : ℕ ↦ log ((n : ℝ) + 1) / n) atTop (𝓝 0) := by
    simpa [Function.comp_def] using hh
  have ht := he.add (tendsto_const_nhds.div_atTop
    (tendsto_natCast_atTop_atTop (R := ℝ)) (a := log 2))
  simpa only [add_div, add_zero] using ht

private theorem room (hq : 0 ≤ q) (ha : a < 1 / 2 - q) :
    ∃ t w : ℕ, 0 < t ∧ 0 < w ∧
      (1 + (w : ℝ) / t) * a < (w : ℝ) / (2 * w + 1) - q := by
  have hpos : 0 < 1 / 2 - q - a := by linarith
  obtain ⟨w, hw⟩ := exists_nat_gt (2 / (1 / 2 - q - a))
  have hw' : 0 < (w : ℝ) := lt_trans (by positivity) hw
  have he := (div_lt_iff₀ hpos).mp hw
  have hu : 1 / 2 - 1 / (w : ℝ) ≤ (w : ℝ) / (2 * w + 1) := by
    field_simp
    linarith
  refine ⟨w ^ 2, w, by exact_mod_cast pow_pos hw' 2, by exact_mod_cast hw', ?_⟩
  rw [Nat.cast_pow, show (w : ℝ) / (w : ℝ) ^ 2 = 1 / w by field_simp]
  refine lt_of_lt_of_le ?_ (sub_le_sub_right hu q)
  field_simp
  linarith

private theorem spacing_lower_limit (hp : 0 ≤ p)
    (hk : Tendsto (fun n ↦ (k n : ℝ) / n) atTop (𝓝 (1 - binEntropy p / log 2)))
    (ha : a < 1 / 2 - p) :
    ∀ᶠ n in atTop, a < (spacing n (k n) : ℝ) / n := by
  rcases lt_or_ge a 0 with ha' | ha'
  · exact Eventually.of_forall fun _ ↦ ha'.trans_le (by positivity)
  obtain ⟨q, hq, hqa⟩ := exists_between (by linarith : p < 1 / 2 - a)
  have hq' : q < 2⁻¹ := by linarith
  have hi := binEntropy_strictMonoOn ⟨hp, by linarith⟩ ⟨hp.trans hq.le, hq'.le⟩ hq
  have hl : 0 < log 2 - binEntropy q :=
    sub_pos.mpr (binEntropy_lt_log_two.mpr hq'.ne)
  have hlim := (budget_limit hk).sub allowance_limit
  have hcost := hlim.eventually (lt_mem_nhds (show log 2 - binEntropy q <
      log 2 - binEntropy p - 0 by linarith))
  obtain ⟨t, w, ht, hw, hu⟩ := room (hp.trans hq.le) (show a < 1 / 2 - q by linarith)
  let F := 1 + (w : ℝ) / t
  let D := (w : ℝ) / (2 * w + 1) - q
  have hd : 0 < D - F * a := sub_pos.mpr hu
  have hf : 0 < F := by unfold F; positivity
  have hN := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_gt_atTop ((D * activeSize t + F * t + 1) / (D - F * a)))
  filter_upwards [hN, hcost, eventually_gt_atTop (activeSize t)] with n hn hc hnt
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  change _ < log 2 * k n / (n : ℝ) - (log ((n : ℝ) + 1) + log 2) / n at hc
  rw [← sub_div, lt_div_iff₀ hn'] at hc
  have hlog := log_nonneg (show (1 : ℝ) ≤ n + 1 by linarith)
  have hk' : 0 < k n := by
    by_contra! hle
    rw [Nat.eq_zero_of_le_zero hle, Nat.cast_zero, mul_zero] at hc
    linarith [log_pos (by norm_num : (1 : ℝ) < 2), mul_pos hl hn']
  have hb : D * (n - (activeSize t : ℝ)) ≤ F * (spacing n (k n) + (t : ℝ)) + 1 :=
    spacing_entropy ht hw hnt hk' (hp.trans hq.le) (by linarith only [hc])
  have he := (div_lt_iff₀ hd).mp hn
  rw [lt_div_iff₀ hn']
  apply lt_of_mul_lt_mul_left _ hf.le
  linarith only [hb, he]

private theorem gain_upper_limit (hp : 0 ≤ p) (hp' : p ≤ 1 / 2)
    (hk : Tendsto (fun n ↦ (k n : ℝ) / n) atTop (𝓝 (1 - binEntropy p / log 2)))
    (ha : 1 / 2 - p < a) :
    ∀ᶠ n in atTop, gain n (k n) / n < a := by
  rcases hp.eq_or_lt with rfl | hp
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hm : 2 * (midpoint n : ℝ) ≤ n := by
      exact_mod_cast (show 2 * midpoint n ≤ n by unfold midpoint; omega)
    rw [div_lt_iff₀ hn']
    linarith only [hm, gain_half n (k n), mul_lt_mul_of_pos_right ha hn']
  obtain ⟨q, hq, hqp⟩ := exists_between (show max 0 (1 / 2 - a) < p by
    rw [max_lt_iff]; constructor <;> linarith)
  have hq₀ := (max_lt_iff.mp hq).1
  have hqa := (max_lt_iff.mp hq).2
  have hq' := hqp.trans_le hp'
  have hi := binEntropy_strictMonoOn ⟨hq₀.le, by linarith⟩ ⟨hp.le, by linarith⟩ hqp
  have hs := negLogit_pos hq₀ hq'
  have hcost := (budget_limit hk).eventually (gt_mem_nhds
    (show log 2 - binEntropy p < log 2 - binEntropy q by linarith))
  have he : 0 < negLogit q * (a - (1 / 2 - q)) := mul_pos hs (by linarith)
  have hN := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_gt_atTop ((negLogit q + intercept q) / (negLogit q * (a - (1 / 2 - q)))))
  filter_upwards [hN, hcost, eventually_gt_atTop 0] with n hn hc hn₀
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn₀
  have hu := (div_lt_iff₀ hn').mp hc
  have hh := (div_lt_iff₀ he).mp hn
  have hg := gain_entropy n (k n) hq₀ hq'
  rw [div_lt_iff₀ hn']
  apply lt_of_mul_lt_mul_left _ hs.le
  unfold intercept at hg hh
  linarith only [hu, hh, hg]

/-- Equal spacing and equal supplies suffice to first order. -/
theorem spacing_limit (hp : 0 ≤ p) (hp' : p ≤ 1 / 2)
    (hk : Tendsto (fun n ↦ (k n : ℝ) / n) atTop (𝓝 (1 - binEntropy p / log 2))) :
    Tendsto (fun n ↦ (spacing n (k n) : ℝ) / n) atTop (𝓝 (1 / 2 - p)) := by
  refine tendsto_order.mpr ⟨fun _ ha ↦ spacing_lower_limit hp hk ha, fun a ha ↦ ?_⟩
  filter_upwards [gain_upper_limit hp hp' hk ha] with n hn
  exact lt_of_le_of_lt (div_le_div_of_nonneg_right (spacing_le_gain n (k n))
    (Nat.cast_nonneg _)) hn

/-- Optimal average over all schedules, with no bound on the number
of resets per period and no uniformity requirement on their sizes. -/
theorem gain_limit (hp : 0 ≤ p) (hp' : p ≤ 1 / 2)
    (hk : Tendsto (fun n ↦ (k n : ℝ) / n) atTop (𝓝 (1 - binEntropy p / log 2))) :
    Tendsto (fun n ↦ gain n (k n) / n) atTop (𝓝 (1 / 2 - p)) := by
  refine tendsto_order.mpr ⟨fun a ha ↦ ?_, fun _ ha ↦ gain_upper_limit hp hp' hk ha⟩
  filter_upwards [spacing_lower_limit hp hk ha] with n hn
  exact hn.trans_le (div_le_div_of_nonneg_right (spacing_le_gain n (k n)) (Nat.cast_nonneg _))

end Reliability.ExactMemory.LocalFaults.Supply
