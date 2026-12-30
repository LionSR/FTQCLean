/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Readout.TotalGates.Cubic

/-!
# Resources recovered by charging for the actual register

Subtract the shared leading saving `(3/14)g²/√k` and divide by
`g³/k`. The resulting intervals for the two budget conventions
are disjoint. They hold even when one cost charges for just one
resource and the other requires the simultaneous saving.
-/

open Filter Asymptotics Real Topology StabCode.Work StabCode.Work.CubicSurplus

namespace PauliReadout.Cubic

/-- Savings in units of the second scale, per unit of cost on the diagonal. -/
noncomputable def residual (g : ℕ → ℝ) (F : ℕ → ℕ) (w k : ℕ) :=
  (3 * √(k : ℝ) - (F k : ℝ) / w - 3 / 14 * first g k) / second g k

/-- Every open enlargement of the indicated closed interval eventually contains `f`. -/
def Band (f : ℕ → ℝ) (l u : ℝ) : Prop :=
  (∀ b < l, ∀ᶠ k in atTop, b < f k) ∧ (∀ b > u, ∀ᶠ k in atTop, f k < b)

theorem Band.sub {f j : ℕ → ℝ} {l u v z : ℝ} (hf : Band f l u) (hj : Band j v z) :
    Band (fun k => f k - j k) (l - z) (u - v) := by
  constructor
  · intro b hb
    obtain ⟨a, ha, hl⟩ := exists_between (show b + z < l by linarith)
    filter_upwards [hf.1 a hl, hj.2 (a - b) (by linarith)] with k hk hj
    linarith
  intro b hb
  obtain ⟨a, ha, hl⟩ := exists_between (show u < b + v by linarith)
  filter_upwards [hf.2 a ha, hj.1 (a - b) (by linarith)] with k hk hj
  linarith

variable {g : ℕ → ℝ} {w u : ℕ} {R S : ℕ → ℕ → ℕ → ℕ}
  (h : CubicSurplus g) (r : ResourceCost R w) (hw : 0 < w)
  (s : ResourceCost S u) (hu : 0 < u)

include h hw in
private theorem of_trials {F : ℕ → ℕ} {l v : ℝ}
    (lo : ∀ b < l, ∀ᶠ k in atTop, F k ≤ w * (3 * k.sqrt + 1 - trial g b k))
    (hi : ∀ b > v, ∀ᶠ k in atTop, w * (3 * k.sqrt + 1 - trial g b k) ≤ F k) :
    Band (residual g F w) l v := by
  have hp : ∀ᶠ k in atTop, 0 < second g k := h.above.eventually (eventually_gt_atTop 0)
  have hq (c : ℝ) : Tendsto (fun k => c / second g k) atTop (𝓝 0) := h.above.const_div_atTop c
  constructor
  · intro a ha
    obtain ⟨b, hb, hl⟩ := exists_between ha
    have ht := (h.trial_second b).sub (hq 1)
    rw [sub_zero] at ht
    filter_upwards [ht.eventually (lt_mem_nhds hb), lo b hl, hp, h.room b] with k ht hc hk hr
    have hf : (F k : ℝ) / w ≤ 3 * (k.sqrt : ℝ) + 1 - trial g b k := by
      rw [div_le_iff₀ (by positivity), mul_comm]
      have he : (F k : ℝ) ≤ w * ((3 * k.sqrt + 1 - trial g b k : ℕ) : ℝ) := by exact_mod_cast hc
      rw [Nat.cast_sub (by omega)] at he
      push_cast at he
      exact he
    refine ht.trans_le ?_
    rw [← sub_div, residual, div_le_div_iff_of_pos_right hk]
    linarith only [hf, Real.nat_sqrt_le_real_sqrt (a := k)]
  intro a ha
  obtain ⟨b, hv, hb⟩ := exists_between ha
  have ht := (h.trial_second b).add (hq 2)
  rw [add_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds hb), hi b hv, hp, h.room b] with k ht hc hk hr
  have hf : 3 * (k.sqrt : ℝ) + 1 - trial g b k ≤ (F k : ℝ) / w := by
    rw [le_div_iff₀ (by positivity), mul_comm]
    have he : (w : ℝ) * ((3 * k.sqrt + 1 - trial g b k : ℕ) : ℝ) ≤ F k := by exact_mod_cast hc
    rw [Nat.cast_sub (by omega)] at he
    push_cast at he
    exact he
  refine lt_of_le_of_lt ?_ ht
  rw [← add_div, residual, div_le_div_iff_of_pos_right hk]
  linarith only [hf, Real.real_sqrt_le_nat_sqrt_succ (a := k)]

include h r hw

/-- The optimized cost under the premium budget. -/
theorem premium_bounds :
    Band (residual g (fun k => resourceAtPremium k (premiumBudget g k) R) w)
      (153 / 686) (27 / 98) := by
  apply of_trials h hw
  · intro b hb
    filter_upwards [premium_fits h hb] with k hd
    exact r.upper hd
  intro b hb
  filter_upwards [premium_excluded h hb, premium_fits h (b := 0) (by norm_num)] with k hh hd
  exact r.floor (iff_spare.mp hd.work_bound).1 (fun hx => (hh hx).le)

/-- The optimized cost under the absolute gate budget. -/
theorem total_bounds :
    Band (residual g (fun k => resourceAtGates k (totalBudget g k) R) w)
      (108 / 343) (18 / 49) := by
  apply of_trials h hw
  · intro b hb
    filter_upwards [total_fits h hb] with k hd
    exact r.total_upper hd
  intro b hb
  filter_upwards [total_excluded h hb, total_fits h (b := 0) (by norm_num)] with k hh hd
  exact r.total_floor hd.work_bound.totalWork_le (fun hx => (hh hx).le)

include s hu

/-- At equal surcharges, the advantage of charging for the real length is
bounded away from zero even across different cost functions. -/
theorem difference :
    Band (fun k => ((resourceAtPremium k (premiumBudget g k) R : ℝ) / w -
      (resourceAtGates k (totalBudget g k) S : ℝ) / u) / second g k) (27 / 686) (99 / 686) := by
  have hh := (total_bounds h s hu).sub (premium_bounds h r hw)
  rw [show (108 / 343 - 27 / 98 : ℝ) = 27 / 686 by norm_num,
    show (18 / 49 - 153 / 686 : ℝ) = 99 / 686 by norm_num] at hh
  convert hh using 1
  funext k
  unfold residual
  ring

theorem difference_theta :
    (fun k => (resourceAtPremium k (premiumBudget g k) R : ℝ) / w -
      (resourceAtGates k (totalBudget g k) S : ℝ) / u) =Θ[atTop] second g := by
  have hh := difference h r hw s hu
  have hp : ∀ᶠ k in atTop, 0 < second g k := h.above.eventually (eventually_gt_atTop 0)
  constructor
  · refine IsBigO.of_bound (1 / 6) ?_
    filter_upwards [hp, hh.1 0 (by norm_num), hh.2 (1 / 6) (by norm_num)] with k hk hl hv
    have ht := (lt_div_iff₀ hk).mp hl
    rw [zero_mul] at ht
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hk, abs_of_pos ht]
    exact ((div_lt_iff₀ hk).mp hv).le
  refine IsBigO.of_bound 26 ?_
  filter_upwards [hp, hh.1 (1 / 26) (by norm_num)] with k hk hl
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hk]
  exact le_trans (by linarith only [(lt_div_iff₀ hk).mp hl])
    (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num : (0 : ℝ) ≤ 26))

end PauliReadout.Cubic
