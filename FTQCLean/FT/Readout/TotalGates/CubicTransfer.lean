/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Readout.TotalGates.CubicBounds
import FTQCLean.Stabilizer.CheckCost.TotalGates.CubicTransfer

/-!
# Comparing two different gate allowances

An absolute budget can still win with a smaller surcharge.
For example, a discount of `g²/(12√k)` reduces each endpoint
of the gap by `1/28` in units of `g³/k`. This leaves a
strictly positive lower bound of `5/1372`.
-/

open Filter Real Topology StabCode.Work StabCode.Work.CubicSurplus

namespace PauliReadout.Cubic

namespace Band

variable {f j i : ℕ → ℝ} {l u c : ℝ} (h : Band f l u)
include h

theorem congr (hj : f =ᶠ[atTop] j) : Band j l u := by
  constructor
  · intro b hb
    filter_upwards [h.1 b hb, hj] with k hk he
    exact he ▸ hk
  intro b hb
  filter_upwards [h.2 b hb, hj] with k hk he
  exact he ▸ hk

theorem scale (hj : Tendsto j atTop (𝓝 1)) : Band (fun k => f k * j k) l u := by
  have hp := hj.eventually_const_lt zero_lt_one
  have ht (b : ℝ) : Tendsto (fun k => b / j k) atTop (𝓝 b) := by
    have hu := (tendsto_const_nhds (x := b)).div hj one_ne_zero
    rw [div_one] at hu
    exact hu
  constructor
  · intro b hb
    obtain ⟨a, ha, hl⟩ := exists_between hb
    filter_upwards [hp, h.1 a hl, (ht b).eventually (gt_mem_nhds ha)] with k hk hf hh
    exact (div_lt_iff₀ hk).mp (hh.trans hf)
  intro b hb
  obtain ⟨a, hu, ha⟩ := exists_between hb
  filter_upwards [hp, h.2 a hu, (ht b).eventually_const_lt ha] with k hk hf hh
  exact (lt_div_iff₀ hk).mp (hf.trans hh)

theorem shift (hj : Tendsto j atTop (𝓝 c)) : Band (fun k => f k + j k) (l + c) (u + c) := by
  have hh : Band (fun k => -j k) (-c) (-c) :=
    ⟨fun _ hb => hj.neg.eventually_const_lt hb, fun _ hb => hj.neg.eventually (gt_mem_nhds hb)⟩
  simpa only [sub_neg_eq_add] using h.sub hh

theorem rescale {g p : ℕ → ℝ} (hg : CubicSurplus g)
    (hp : Tendsto (fun k => p k / g k) atTop (𝓝 1))
    (hf : ∀ k, f k = i k / second p k) : Band (fun k => i k / second g k) l u := by
  apply (h.scale (second_ratio hp)).congr
  filter_upwards [(hg.equivalent hp).above.eventually (eventually_gt_atTop 0)] with k hk
  rw [hf, div_mul_div_cancel₀ (show second p k ≠ 0 from hk.ne')]

end Band

variable {g p q : ℕ → ℝ} {c : ℝ} {w u : ℕ} {R S : ℕ → ℕ → ℕ → ℕ}
  (h : CubicSurplus g) (r : ResourceCost R w) (hw : 0 < w)
  (s : ResourceCost S u) (hu : 0 < u)
include h r hw s hu

/-- Compare arbitrary asymptotically equivalent surcharges, keeping
the change in the first-order term at its actual size. -/
theorem adjusted (hp : Tendsto (fun k => p k / g k) atTop (𝓝 1))
    (hq : Tendsto (fun k => q k / g k) atTop (𝓝 1)) :
    Band (fun k => ((resourceAtPremium k (premiumBudget p k) R : ℝ) / w -
      (resourceAtGates k (totalBudget q k) S : ℝ) / u -
      3 / 14 * (first q k - first p k)) / second g k) (27 / 686) (99 / 686) := by
  have hp' := (premium_bounds (h.equivalent hp) r hw).rescale h hp
    (i := fun k => 3 * √(k : ℝ) - (resourceAtPremium k (premiumBudget p k) R : ℝ) / w -
      3 / 14 * first p k) (fun _ => rfl)
  have hq' := (total_bounds (h.equivalent hq) s hu).rescale h hq
    (i := fun k => 3 * √(k : ℝ) - (resourceAtGates k (totalBudget q k) S : ℝ) / u -
      3 / 14 * first q k) (fun _ => rfl)
  have hh := hq'.sub hp'
  rw [show (108 / 343 - 27 / 98 : ℝ) = 27 / 686 by norm_num,
    show (18 / 49 - 153 / 686 : ℝ) = 99 / 686 by norm_num] at hh
  apply hh.congr
  exact Eventually.of_forall fun k => by ring

/-- The movement of both bounds is `3/7` times the change in
surcharge in units of `g²/√k`. -/
theorem shifted (hp : Tendsto (fun k => p k / g k) atTop (𝓝 1))
    (hq : Tendsto (fun k => q k / g k) atTop (𝓝 1))
    (hc : Tendsto (fun k => (q k - p k) / first g k) atTop (𝓝 c)) :
    Band (fun k => ((resourceAtPremium k (premiumBudget p k) R : ℝ) / w -
      (resourceAtGates k (totalBudget q k) S : ℝ) / u) / second g k)
      (27 / 686 + 3 * c / 7) (99 / 686 + 3 * c / 7) := by
  apply ((adjusted h r hw s hu hp hq).shift (h.first_shift hq hp hc)).congr
  exact Eventually.of_forall fun k => by simp only [← add_div, sub_add_cancel]

/-- The total budget can give up a gate for each twelve units of
`g²/√k` and still buy a strictly larger simultaneous saving. -/
theorem discount :
    Band (fun k => ((resourceAtPremium k (premiumBudget g k) R : ℝ) / w -
      (resourceAtGates k (totalBudget (fun k => g k - first g k / 12) k) S : ℝ) / u) /
        second g k) (5 / 1372) (149 / 1372) := by
  have hp : Tendsto (fun k => g k / g k) atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [h.positive] with k hk
    exact (div_self hk.ne').symm
  have hc : Tendsto (fun k => (g k - first g k / 12 - g k) / first g k) atTop (𝓝 (-1 / 12)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [h.first_tends.eventually (eventually_gt_atTop 0)] with k hk
    field_simp
    ring
  convert shifted h r hw s hu hp (h.perturbation hc) hc using 1 <;> norm_num

end PauliReadout.Cubic
