/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Readout.TotalGates.Panels
import FTQCLean.Stabilizer.TotalGates.CubicPrice

/-!
# A strict separation between premium and total budgets

The trial saves `⌊(3/14)g²/√k + b g³/k⌋` from `3t+1`, where
`t = ⌊√k⌋`. A reduction in length finances one additional
interaction per site at a fixed total gate count. This shifts
both thresholds for `b` by `9/98`, more than the uncertainty
in either comparison.
-/

open Filter Real Topology Symp.Checks.TripartiteLatin StabCode.Work StabCode.Work.CubicSurplus

namespace PauliReadout.Cubic

/-- A surcharge above the leading premium. -/
noncomputable def premiumBudget (g : ℕ → ℝ) (k : ℕ) := ⌊23 / 3 * √(k : ℝ) + g k⌋₊

/-- The same surcharge above the leading total. -/
noncomputable def totalBudget (g : ℕ → ℝ) (k : ℕ) :=
  ⌊3 * (k : ℝ) + 32 / 3 * √(k : ℝ) + g k⌋₊

variable {g : ℕ → ℝ} (h : CubicSurplus g) {a b : ℝ}
include h

/-- Use `a=0` at fixed premium and `a=3` at fixed total cost. -/
private theorem bid (hb : 42 * b < 9 * (51 / 7 + a) / 7) :
    ∀ᶠ k in atTop, 3 * (panelPrice k (trial g b k) : ℝ) + 3 <
      23 * k.sqrt + 3 * g k + a * trial g b k := by
  have he : Tendsto (fun k => -overhead k (trial g b k) / first g k) atTop (𝓝 0) := by
    simpa only [neg_zero, neg_div] using (h.overhead_small b).neg
  filter_upwards [h.fits hb he, h.room b, (h.trial_tends b).eventually (eventually_ge_atTop 1)]
    with k hp hk hr
  linarith only [hp, panel (k := k) hr (by omega) (by omega)]

private theorem obstruction (hb : 9 * (9 + a) / 7 < 42 * b) :
    ∀ᶠ k in atTop, ∀ e : ℕ,
      let r := trial g b k
      23 * k.sqrt ≤ 3 * e →
      peakDemand k r ≤ 7 * r ^ 2 + (3 * e + 40 + 9 * r + shiftCost k.sqrt r - 23 * k.sqrt) ^ 2 →
      23 * (k.sqrt : ℝ) + 3 * g k + 32 + a * r < 3 * e := by
  filter_upwards [h.excludes hb (h.overhead_small b), h.room b] with k hd hk
  intro e r he hm
  let y := 3 * e + 40 + 9 * r + shiftCost k.sqrt r - 23 * k.sqrt
  have hy : (y : ℝ) + 23 * k.sqrt = 3 * e + 40 + 9 * r + (shiftCost k.sqrt r : ℝ) := by
    exact_mod_cast Nat.sub_add_cancel (show
      23 * k.sqrt ≤ 3 * e + 40 + 9 * r + shiftCost k.sqrt r by omega)
  have hl : (peakDemand k r : ℝ) ≤ 7 * (r : ℝ) ^ 2 + (y : ℝ) ^ 2 := by exact_mod_cast hm
  by_contra! hn
  have hh : (y : ℝ) ≤ 3 * g k + (9 + a) * r + overhead k r := by
    linarith only [hn, hy, shift (k := k) (ρ := r) (by omega)]
  have hs := pow_le_pow_left₀ (by positivity) hh 2
  exact hd.not_ge (by linarith only [hs, hl])

theorem premium_fits (hb : b < 153 / 686) :
    ∀ᶠ k in atTop,
      let s := 3 * k.sqrt + 1 - trial g b k
      Direct (k + s) k s (k + s + 2 * k + premiumBudget g k) s := by
  filter_upwards [bid h (a := 0) (b := b) (by linarith), h.room b,
    (h.trial_tends b).eventually (eventually_ge_atTop 1)] with k hp hk hr
  intro s
  have hu : panelPrice k (trial g b k) ≤ premiumBudget g k := by
    apply Nat.le_floor
    linarith only [hp, Real.nat_sqrt_le_real_sqrt (a := k)]
  exact (Direct.panel hr (k := k) (by omega) (A := s) le_rfl (by unfold s; omega)).mono
    le_rfl le_rfl (Nat.add_le_add_left hu _) le_rfl

theorem total_fits (hb : b < 108 / 343) :
    ∀ᶠ k in atTop,
      let s := 3 * k.sqrt + 1 - trial g b k
      Direct (k + s) k s (totalBudget g k) s := by
  filter_upwards [bid h (a := 3) (b := b) (by linarith), h.room b,
    (h.trial_tends b).eventually (eventually_ge_atTop 1)] with k hp hk hr
  intro s
  have hg : panelGates k (trial g b k) ≤ totalBudget g k := by
    apply Nat.le_floor
    rw [panelGates, Nat.cast_add, Nat.cast_add, Nat.cast_sub (by omega)]
    push_cast
    linarith only [hp, Real.nat_sqrt_le_real_sqrt (a := k)]
  exact (Direct.panel_total hr (by omega)).mono le_rfl le_rfl hg le_rfl

theorem premium_excluded (hb : 27 / 98 < b) :
    ∀ᶠ k in atTop, ∀ {n A T}, Relaxed n k A (n + 2 * k + premiumBudget g k) T →
      3 * k.sqrt + 1 - trial g b k < min T (min A (n - k)) := by
  filter_upwards [obstruction h (a := 0) (b := b) (by linarith), h.room b, h.positive]
    with k hh hk hg
  intro n A T hd
  by_contra! hn
  obtain ⟨ha, hb⟩ := hd.peak_square (ρ := trial g b k) (by omega) hn
  rw [Nat.add_sub_cancel_left] at ha hb
  have hx := hh _ ha hb
  rw [premiumBudget] at hx
  linarith only [hx, Nat.floor_le (by positivity : 0 ≤ 23 / 3 * √(k : ℝ) + g k),
    Real.real_sqrt_le_nat_sqrt_succ (a := k)]

theorem total_excluded (hb : 18 / 49 < b) :
    ∀ᶠ k in atTop, ∀ {n A T}, Relaxed n k A (totalBudget g k) T →
      3 * k.sqrt + 1 - trial g b k < min T (min A (n - k)) := by
  filter_upwards [obstruction h (a := 3) (b := b) (by linarith), h.room b, h.positive]
    with k hh hk hg
  intro n A T hd
  by_contra! hn
  let r := trial g b k
  let s := 3 * k.sqrt + 1 - r
  let e := totalBudget g k - (3 * k + s)
  obtain ⟨ha, hb⟩ := hd.total_peak_square (e := e) (ρ := r) (by unfold r; omega) hn
    (by unfold e s; omega)
  have he : 3 * (k : ℝ) + (3 * (k.sqrt : ℝ) + 1) + e = (totalBudget g k : ℝ) + r := by
    exact_mod_cast show 3 * k + (3 * k.sqrt + 1) + e = totalBudget g k + r by
      dsimp only [e, s, r] at ha ⊢
      omega
  have hx := hh e ha hb
  rw [totalBudget] at he
  unfold r at he
  linarith only [he, hx, Real.real_sqrt_le_nat_sqrt_succ (a := k),
    Nat.floor_le (by positivity : 0 ≤ 3 * (k : ℝ) + 32 / 3 * √(k : ℝ) + g k)]

end PauliReadout.Cubic
