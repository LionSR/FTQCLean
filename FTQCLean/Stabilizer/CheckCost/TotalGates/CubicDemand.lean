/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.TotalGates.Cubic

/-!
# Resolving demand at the next order

Set `A = g²/√k`, `H = g³/k` and save `ρ = ⌊(3/14)A + bH⌋`.
Subtract `9g²` from both squared prices and divide by `Ag`.
The demand tends to `42b` in these units. A price allowance
of `aρ + o(A)` above `3g` gives `9a/7`, even in the presence
of a further quadratic correction of order `ρ²`.
-/

open Filter Real Topology

namespace StabCode.Work.CubicSurplus

variable {g q : ℕ → ℝ}

private theorem demand_error {k ρ : ℕ} (hr : ρ ≤ k.sqrt) :
    0 ≤ (peakDemand k ρ : ℝ) - 42 * ρ * √(k : ℝ) ∧
    (peakDemand k ρ : ℝ) - 42 * ρ * √(k : ℝ) ≤ 182 * √(k : ℝ) := by
  have hu : (peakDemand k ρ : ℝ) ≤ (182 + 42 * (ρ : ℝ)) * k.sqrt :=
    by exact_mod_cast peakDemand_upper k ρ
  have hl : (56 + 42 * (ρ : ℝ)) * k.sqrt ≤ (peakDemand k ρ : ℝ) := by
    exact_mod_cast show (56 + 42 * ρ) * k.sqrt ≤ peakDemand k ρ by unfold peakDemand; omega
  have ht := Real.nat_sqrt_le_real_sqrt (a := k)
  constructor
  · linarith only [hl, Nat.cast_le (α := ℝ) |>.mpr hr, Nat.cast_nonneg (α := ℝ) ρ,
      mul_le_mul_of_nonneg_left (Real.real_sqrt_le_nat_sqrt_succ (a := k))
        (Nat.cast_nonneg (α := ℝ) ρ)]
  linarith only [hu, ht, mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) ρ)]

variable (h : CubicSurplus g)
include h

private theorem negligible (b : ℝ) :
    Tendsto (fun k => ((peakDemand k (trial g b k) : ℝ) - 42 * trial g b k * √(k : ℝ)) /
      (first g k * g k)) atTop (𝓝 0) := by
  have ht : Tendsto (fun k => 182 / second g k) atTop (𝓝 0) := h.above.const_div_atTop 182
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
  · filter_upwards [h.room b, h.positive] with k hk hg
    exact div_nonneg (demand_error (ρ := trial g b k) (k := k) (by omega)).1
      (by unfold first; positivity)
  filter_upwards [h.room b, h.above.eventually (eventually_gt_atTop 0), eventually_gt_atTop 0]
    with k hk hh hp
  change 0 < second g k at hh
  rw [← scales, div_le_iff₀ (by positivity), ← mul_assoc, div_mul_cancel₀ _ hh.ne']
  exact (demand_error (by omega)).2

theorem demand_limit (b : ℝ) :
    Tendsto (fun k => ((peakDemand k (trial g b k) : ℝ) - 9 * g k ^ 2) /
      (first g k * g k)) atTop (𝓝 (42 * b)) := by
  have ht := ((h.trial_second b).const_mul 42).add (h.negligible b)
  rw [add_zero] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop 0, h.positive] with k hk hg
  have hs : first g k * √(k : ℝ) = g k ^ 2 := div_mul_cancel₀ _ (by positivity)
  have hp : 0 < second g k := by unfold second; positivity
  rw [← scales]
  field_simp
  linarith only [hs]

private theorem adjustment {b a : ℝ}
    (hq : Tendsto (fun k => q k / first g k) atTop (𝓝 0)) :
    Tendsto (fun k => (a * trial g b k + q k) / first g k) atTop (𝓝 (a * (3 / 14))) := by
  have ht := ((h.trial_first b).const_mul a).add hq
  rw [add_zero] at ht
  exact ht.congr fun _ => by rw [← mul_div_assoc, ← add_div]

theorem price_limit (a b d : ℝ) (hq : Tendsto (fun k => q k / first g k) atTop (𝓝 0)) :
    Tendsto (fun k => ((3 * g k + a * trial g b k + q k) ^ 2 +
      d * (trial g b k : ℝ) ^ 2 - 9 * g k ^ 2) / (first g k * g k)) atTop (𝓝 (9 * a / 7)) := by
  have hx := h.adjustment (a := a) (b := b) hq
  have ht := (hx.mul ((hx.mul h.ratios.2.1).const_add 6)).add
    (((h.trial_first b).mul (h.trial_small b h.ratios.2.1)).const_mul d)
  rw [show a * (3 / 14) * (6 + a * (3 / 14) * 0) + d * (3 / 14 * 0) = 9 * a / 7 by ring] at ht
  apply ht.congr'
  filter_upwards [h.positive, h.first_tends.eventually (eventually_gt_atTop 0)] with k hg hp
  field_simp
  ring

theorem fits {a b : ℝ} (hb : 42 * b < 9 * a / 7)
    (hq : Tendsto (fun k => q k / first g k) atTop (𝓝 0)) :
    ∀ᶠ k in atTop, √(peakDemand k (trial g b k) : ℝ) < 3 * g k + a * trial g b k + q k := by
  have hx := (h.adjustment (a := a) (b := b) hq).mul h.ratios.2.1
  rw [mul_zero] at hx
  filter_upwards [(h.demand_limit b).eventually_lt (h.price_limit a b 0 hq) hb,
    hx.eventually (lt_mem_nhds (by norm_num : (-3 : ℝ) < 0)), h.positive,
    h.first_tends.eventually (eventually_gt_atTop 0)] with k hd he hg hp
  rw [div_mul_div_cancel₀ hp.ne', lt_div_iff₀ hg] at he
  rw [div_lt_div_iff_of_pos_right (by positivity), zero_mul, add_zero] at hd
  exact (Real.sqrt_lt' (by linarith only [he])).mpr (sub_lt_sub_iff_right _ |>.mp hd)

theorem excludes {a b : ℝ} (hb : 9 * a / 7 < 42 * b)
    (hq : Tendsto (fun k => q k / first g k) atTop (𝓝 0)) :
    ∀ᶠ k in atTop, (3 * g k + a * trial g b k + q k) ^ 2 + 7 * (trial g b k : ℝ) ^ 2 <
      peakDemand k (trial g b k) := by
  filter_upwards [(h.price_limit a b 7 hq).eventually_lt (h.demand_limit b) hb,
    h.positive, h.first_tends.eventually (eventually_gt_atTop 0)] with k hd hg hp
  exact (sub_lt_sub_iff_right _).mp ((div_lt_div_iff_of_pos_right (by positivity)).mp hd)

end StabCode.Work.CubicSurplus
