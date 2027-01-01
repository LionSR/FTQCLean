/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.PairLayer.PairSpace
import FTQCLean.Stabilizer.CheckCost.SilentPairs.Proportional
import FTQCLean.Quantum.Code.Qudit.RedundancyBounds

/-!
# Scaling of partial correction of the pair layer

The whole interval of coefficients between one and two can be
realized. Multiplying a polynomial pair count by a constant, or
rounding to a whole number of pairs, does not change its price
to leading order.
-/

open Filter Real QCode.Redundancy
open scoped Topology

namespace StabCode

variable {r b : ℕ → ℕ} {a c u : ℝ}

/-- Common logarithmic squeeze for rank bounds with absolute
additive slack. The exponent used here is that of the combined
single and pair count. -/
theorem pair_limit_of (ha : 0 < a)
    (h : ∀ᶠ n : ℕ in atTop, a * (n : ℝ) ^ u ≤ (1 + n + b n : ℕ) ∧
      ((1 + n + b n : ℕ) : ℝ) ≤ c * (n : ℝ) ^ u ∧
      Nat.clog 2 (1 + n + b n) ≤ r n + 1 ∧ r n ≤ Nat.clog 2 (1 + n + b n) + 12) :
    Tendsto (fun n : ℕ => (r n : ℝ) / logb 2 n) atTop (𝓝 u) := by
  have hx : Tendsto (fun n : ℕ => logb 2 n) atTop atTop :=
    (tendsto_logb_atTop (by norm_num : (1 : ℝ) < 2)).comp tendsto_natCast_atTop_atTop
  have hh (v : ℝ) : Tendsto (fun n : ℕ => u + v / logb 2 n) atTop (𝓝 u) := by
    simpa using (hx.const_div_atTop v).const_add u
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (hh (logb 2 a - 1)) (hh (logb 2 c + 13))
  · filter_upwards [h, eventually_gt_atTop 0, hx.eventually (eventually_gt_atTop 0)]
      with n hn hp hl
    obtain ⟨hlow, _, hd, _⟩ := hn
    have hw := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp hd
    have ht := logb_le_power (by decide : 2 ≤ 2)
      (by positivity : 0 < a * (n : ℝ) ^ u) (hlow.trans (by exact_mod_cast hw))
    rw [Nat.cast_ofNat, logb_mul ha.ne' (by positivity),
      logb_rpow_eq_mul_logb_of_pos (by positivity), Nat.cast_add, Nat.cast_one] at ht
    rw [le_div_iff₀ hl, add_mul, div_mul_cancel₀ _ hl.ne']
    linarith
  filter_upwards [h, eventually_gt_atTop 0, hx.eventually (eventually_gt_atTop 0)]
    with n hn hp hl
  obtain ⟨_, hhigh, _, hd⟩ := hn
  let M := 1 + n + b n
  have hv : (0 : ℝ) < M := by unfold M; positivity
  have hc : c ≠ 0 := by
    intro he
    rw [he, zero_mul] at hhigh
    exact hv.not_ge hhigh
  have ht := logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hv hhigh
  rw [logb_mul hc (by positivity), logb_rpow_eq_mul_logb_of_pos (by positivity)] at ht
  have hw := clog_upper (by decide : 2 ≤ 2) M
  rw [Nat.cast_ofNat] at hw
  have hr : (r n : ℝ) ≤ Nat.clog 2 M + (12 : ℝ) := by exact_mod_cast hd
  rw [div_le_iff₀ hl, add_mul, div_mul_cancel₀ _ hl.ne']
  linarith only [ht, hw, hr]

theorem scaledPairs_count (hc : 0 < c) (hu : 0 ≤ u) {n : ℕ} (hn : 1 ≤ n) :
    c * (n : ℝ) ^ (1 + u) ≤ (1 + n + scaledPairs c u n : ℕ) ∧
      ((1 + n + scaledPairs c u n : ℕ) : ℝ) ≤ (c + 2) * (n : ℝ) ^ (1 + u) := by
  have hi : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hh : (n : ℝ) ≤ (n : ℝ) ^ (1 + u) := by
    simpa using rpow_le_rpow_of_exponent_le hi (le_add_of_nonneg_right hu : 1 ≤ 1 + u)
  have hf : (scaledPairs c u n : ℝ) ≤ c * (n : ℝ) ^ (1 + u) :=
    Nat.floor_le (by positivity)
  have hg : c * (n : ℝ) ^ (1 + u) < (scaledPairs c u n : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  push_cast
  constructor <;> linarith

/-- Whole families of partial protection profiles have the same
leading price if their support counts agree up to factors. -/
theorem layerRank_limit (ha : 0 < a)
    (h : ∀ᶠ n : ℕ in atTop, b n ≤ n.choose 2 ∧
      a * (n : ℝ) ^ u ≤ (1 + n + b n : ℕ) ∧ ((1 + n + b n : ℕ) : ℝ) ≤ c * (n : ℝ) ^ u) :
    Tendsto (fun n : ℕ => (layerRank n 1 (b n) : ℝ) / logb 2 n) atTop (𝓝 u) := by
  apply pair_limit_of (b := b) (c := c) ha
  filter_upwards [h, eventually_ge_atTop 8192] with n hn hl
  obtain ⟨h₁, h₂⟩ := layerRank_pairs hl hn.1
  exact ⟨hn.2.1, hn.2.2, by omega, by omega⟩

theorem layerRank_proportional (hc : 0 < c) (hu : 0 ≤ u)
    (h : ∀ᶠ n : ℕ in atTop, scaledPairs c u n ≤ n.choose 2) :
    Tendsto (fun n : ℕ => (layerRank n 1 (scaledPairs c u n) : ℝ) / logb 2 n)
      atTop (𝓝 (1 + u)) := by
  apply layerRank_limit (c := c + 2) hc
  filter_upwards [h, eventually_ge_atTop 1] with n hn hl
  exact ⟨hn, scaledPairs_count hc hu hl⟩

end StabCode
