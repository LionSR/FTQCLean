/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Readout.TotalGates.CubicTransfer

/-!
# One schedule saving all three resources against every competitor

A finite certificate combines a panel price with an integer
obstruction. Both comparison budgets must be feasible. Under
a discounted total budget the savings are still unbounded.
-/

open Filter Real Topology StabCode.Work StabCode.Work.CubicSurplus Symp.Checks.TripartiteLatin

namespace PauliReadout.Cubic

/-- A single direct circuit at total budget `G` beats even a
relaxed circuit at premium `e` by `d` units in all three resources.
The premium has at least one feasible direct circuit. -/
def Advantage (k e G d : ℕ) : Prop :=
  premium k ≤ e ∧ ∃ s, Direct (k + s) k s G s ∧
    ∀ {n A T}, Relaxed n k A (n + 2 * k + e) T → s + d ≤ min T (min A (n - k))

/-- Certify an integer saving without evaluating either infimum. -/
theorem Advantage.of_prices {k a b d e G : ℕ}
    (hab : a + d ≤ b + 1) (hb : 1 ≤ b)
    (hk : 65536 + 5500 * max a b ≤ k.sqrt)
    (hf : panelPrice k 1 ≤ e) (hg : panelGates k b ≤ G)
    (hp : 7 * a ^ 2 + (3 * e + 40 + 9 * a + shiftCost k.sqrt a - 23 * k.sqrt) ^ 2 <
      peakDemand k a) : Advantage k e G d := by
  have he := Direct.panel (k := k) (ρ := 1) (A := 3 * k.sqrt)
    (by decide) (by omega) le_rfl (by omega)
  refine ⟨(iff_spare.mp he.work_bound).1.trans hf, _,
    (Direct.panel_total hb (k := k) (by omega)).mono le_rfl le_rfl hg le_rfl, ?_⟩
  intro n A T hd
  by_contra! hn
  have hh := (hd.peak_square (ρ := a) (by omega) (by omega)).2
  rw [Nat.add_sub_cancel_left] at hh
  exact hp.not_ge hh

variable {g q : ℕ → ℝ} {a b c d : ℝ} (h : CubicSurplus g)
include h

private theorem trials (a b : ℝ) (hq : Tendsto (fun k => q k / g k) atTop (𝓝 1))
    (hc : Tendsto (fun k => (q k - g k) / first g k) atTop (𝓝 c)) :
    Tendsto (fun k => ((trial q b k : ℝ) - trial g a k) / second g k)
      atTop (𝓝 (b - a + 3 * c / 7)) := by
  have hp : Tendsto (fun k => g k / g k) atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [h.positive] with k hk
    exact (div_self hk.ne').symm
  have hq' := h.equivalent hq
  have ht := (((hq'.trial_second b).mul (second_ratio hq)).sub (h.trial_second a)).add
    (h.first_shift hq hp hc)
  rw [mul_one] at ht
  apply ht.congr'
  filter_upwards [hq'.above.eventually (eventually_gt_atTop 0)] with k hk
  rw [div_mul_div_cancel₀ (show second q k ≠ 0 from hk.ne')]
  ring

/-- Any discount smaller than `(9/98)g²/√k` leaves room for a
positive multiple of `g³/k` in all three resources. -/
theorem advantage (hc : Tendsto (fun k => (q k - g k) / first g k) atTop (𝓝 c))
    (hd : 0 < d) (hu : d < 27 / 686 + 3 * c / 7) :
    ∀ᶠ k in atTop, Advantage k (premiumBudget g k) (totalBudget q k) ⌊d * second g k⌋₊ := by
  obtain ⟨a, ha, ha'⟩ := exists_between (show 27 / 98 < 108 / 343 + 3 * c / 7 - d by linarith)
  obtain ⟨b, hb, hb'⟩ := exists_between (show a + d - 3 * c / 7 < 108 / 343 by linarith)
  have hq := h.perturbation hc
  have ht := (trials h a b hq hc).eventually_const_lt (show d < b - a + 3 * c / 7 by linarith)
  have hq' := h.equivalent hq
  filter_upwards [ht, premium_fits h (b := 0) (by norm_num), total_fits hq' hb',
    premium_excluded h ha, hq'.room b, h.above.eventually (eventually_gt_atTop 0)]
    with k ht he hg hl hk hp
  change 0 < second g k at hp
  have hv : ⌊d * second g k⌋₊ + trial g a k ≤ trial q b k := by
    have hf := Nat.floor_le (by positivity : 0 ≤ d * second g k)
    exact_mod_cast show (⌊d * second g k⌋₊ : ℝ) + trial g a k ≤ trial q b k by
      linarith only [(lt_div_iff₀ hp).mp ht, hf]
  refine ⟨(iff_spare.mp he.work_bound).1, _, hg, ?_⟩
  intro n A T hx
  have := hl hx
  omega

theorem discounted_advantage {d : ℝ} (hd : 0 < d) (hu : d < 5 / 1372) :
    ∀ᶠ k in atTop, Advantage k (premiumBudget g k)
      (totalBudget (fun k => g k - first g k / 12) k) ⌊d * second g k⌋₊ := by
  apply advantage h (c := -1 / 12) _ hd (by linarith)
  apply tendsto_const_nhds.congr'
  filter_upwards [h.first_tends.eventually (eventually_gt_atTop 0)] with k hk
  field_simp
  ring

end PauliReadout.Cubic
