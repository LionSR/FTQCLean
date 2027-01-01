/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Readout.TotalGates.Panels
import FTQCLean.Stabilizer.CheckCost.TotalGates.CubicPrice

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

section Tests

/-- Test the panel price with `a=3` at fixed total cost and
`a=0` at fixed premium. -/
structure UpperTest (g : ℕ → ℝ) (k r : ℕ) (a : ℝ) : Prop where
  pos : 1 ≤ r
  size : 65536 * (r + 2) ≤ k.sqrt
  price : √(peakDemand k r : ℝ) < 3 * g k + (51 / 7 + a) * r + -overhead k r

/-- Rule out a saving on even one of the resources. -/
structure LowerTest (g : ℕ → ℝ) (k r : ℕ) (a : ℝ) : Prop where
  pos : 0 < g k
  size : 65536 * (r + 2) ≤ k.sqrt
  price : (3 * g k + (9 + a) * r + overhead k r) ^ 2 + 7 * (r : ℝ) ^ 2 < peakDemand k r

variable {g : ℕ → ℝ} {k r : ℕ} {a : ℝ}

private theorem UpperTest.bid (h : UpperTest g k r a) :
    3 * (panelPrice k r : ℝ) + 3 < 23 * k.sqrt + 3 * g k + a * r := by
  have := h.size
  have := h.pos
  linarith only [h.price, panel (k := k) h.pos (by omega) (by omega)]

private theorem LowerTest.obstruction (h : LowerTest g k r a) (e : ℕ)
    (he : 23 * k.sqrt ≤ 3 * e)
    (hm : peakDemand k r ≤ 7 * r ^ 2 +
      (3 * e + 40 + 9 * r + shiftCost k.sqrt r - 23 * k.sqrt) ^ 2) :
    23 * (k.sqrt : ℝ) + 3 * g k + 32 + a * r < 3 * e := by
  have := h.size
  let y := 3 * e + 40 + 9 * r + shiftCost k.sqrt r - 23 * k.sqrt
  have hy : (y : ℝ) + 23 * k.sqrt = 3 * e + 40 + 9 * r + (shiftCost k.sqrt r : ℝ) := by
    exact_mod_cast Nat.sub_add_cancel (show
      23 * k.sqrt ≤ 3 * e + 40 + 9 * r + shiftCost k.sqrt r by omega)
  have hl : (peakDemand k r : ℝ) ≤ 7 * (r : ℝ) ^ 2 + (y : ℝ) ^ 2 := by exact_mod_cast hm
  by_contra! hn
  have hh : (y : ℝ) ≤ 3 * g k + (9 + a) * r + overhead k r := by
    linarith only [hn, hy, shift (k := k) (ρ := r) (by omega)]
  have hs := pow_le_pow_left₀ (by positivity) hh 2
  exact h.price.not_ge (by linarith only [hs, hl])

theorem UpperTest.premium (h : UpperTest g k r 0) :
    let s := 3 * k.sqrt + 1 - r
    Direct (k + s) k s (k + s + 2 * k + premiumBudget g k) s := by
  have hp := h.bid
  have hr := h.pos
  have hk := h.size
  intro s
  have hu : panelPrice k r ≤ premiumBudget g k := by
    apply Nat.le_floor
    linarith only [hp, Real.nat_sqrt_le_real_sqrt (a := k)]
  exact (Direct.panel hr (k := k) (by omega) (A := s) le_rfl (by unfold s; omega)).mono
    le_rfl le_rfl (Nat.add_le_add_left hu _) le_rfl

theorem UpperTest.total (h : UpperTest g k r 3) :
    let s := 3 * k.sqrt + 1 - r
    Direct (k + s) k s (totalBudget g k) s := by
  have hp := h.bid
  have hr := h.pos
  have hk := h.size
  intro s
  have hg : panelGates k r ≤ totalBudget g k := by
    apply Nat.le_floor
    rw [panelGates, Nat.cast_add, Nat.cast_add, Nat.cast_sub (by omega)]
    push_cast
    linarith only [hp, Real.nat_sqrt_le_real_sqrt (a := k)]
  exact (Direct.panel_total hr (by omega)).mono le_rfl le_rfl hg le_rfl

theorem LowerTest.premium (h : LowerTest g k r 0) :
    ∀ {n A T}, Relaxed n k A (n + 2 * k + premiumBudget g k) T →
      3 * k.sqrt + 1 - r < min T (min A (n - k)) := by
  have hh := h.obstruction
  have hg := h.pos
  have hk := h.size
  intro n A T hd
  by_contra! hn
  obtain ⟨ha, hb⟩ := hd.peak_square (ρ := r) (by omega) hn
  rw [Nat.add_sub_cancel_left] at ha hb
  have hx := hh _ ha hb
  rw [premiumBudget] at hx
  linarith only [hx, Nat.floor_le (by positivity : 0 ≤ 23 / 3 * √(k : ℝ) + g k),
    Real.real_sqrt_le_nat_sqrt_succ (a := k)]

theorem LowerTest.total (h : LowerTest g k r 3) :
    ∀ {n A T}, Relaxed n k A (totalBudget g k) T →
      3 * k.sqrt + 1 - r < min T (min A (n - k)) := by
  have hh := h.obstruction
  have hg := h.pos
  have hk := h.size
  intro n A T hd
  by_contra! hn
  let s := 3 * k.sqrt + 1 - r
  let e := totalBudget g k - (3 * k + s)
  obtain ⟨ha, hb⟩ := hd.total_peak_square (e := e) (ρ := r) (by omega) hn
    (by unfold e s; omega)
  have he : 3 * (k : ℝ) + (3 * (k.sqrt : ℝ) + 1) + e = (totalBudget g k : ℝ) + r := by
    exact_mod_cast show 3 * k + (3 * k.sqrt + 1) + e = totalBudget g k + r by
      dsimp only [e, s] at ha ⊢
      omega
  have hx := hh e ha hb
  rw [totalBudget] at he
  linarith only [he, hx, Real.real_sqrt_le_nat_sqrt_succ (a := k),
    Nat.floor_le (by positivity : 0 ≤ 3 * (k : ℝ) + 32 / 3 * √(k : ℝ) + g k)]

end Tests

variable {g : ℕ → ℝ} (h : CubicSurplus g) {a b : ℝ}
include h

private theorem upper_test (hb : 42 * b < 9 * (51 / 7 + a) / 7) :
    ∀ᶠ k in atTop, UpperTest g k (trial g b k) a := by
  have he : Tendsto (fun k => -overhead k (trial g b k) / first g k) atTop (𝓝 0) := by
    simpa only [neg_zero, neg_div] using (h.overhead_small b).neg
  filter_upwards [h.fits hb he, h.room b, (h.trial_tends b).eventually (eventually_ge_atTop 1)]
    with k hp hk hr
  exact ⟨hr, hk, hp⟩

private theorem lower_test (hb : 9 * (9 + a) / 7 < 42 * b) :
    ∀ᶠ k in atTop, LowerTest g k (trial g b k) a := by
  filter_upwards [h.excludes hb (h.overhead_small b), h.room b, h.positive] with k hd hk hg
  exact ⟨hg, hk, hd⟩

theorem premium_fits (hb : b < 153 / 686) :
    ∀ᶠ k in atTop,
      let s := 3 * k.sqrt + 1 - trial g b k
      Direct (k + s) k s (k + s + 2 * k + premiumBudget g k) s := by
  filter_upwards [upper_test h (a := 0) (b := b) (by linarith)] with k ht
  exact ht.premium

theorem total_fits (hb : b < 108 / 343) :
    ∀ᶠ k in atTop,
      let s := 3 * k.sqrt + 1 - trial g b k
      Direct (k + s) k s (totalBudget g k) s := by
  filter_upwards [upper_test h (a := 3) (b := b) (by linarith)] with k ht
  exact ht.total

theorem premium_excluded (hb : 27 / 98 < b) :
    ∀ᶠ k in atTop, ∀ {n A T}, Relaxed n k A (n + 2 * k + premiumBudget g k) T →
      3 * k.sqrt + 1 - trial g b k < min T (min A (n - k)) := by
  filter_upwards [lower_test h (a := 0) (b := b) (by linarith)] with k ht
  exact ht.premium

theorem total_excluded (hb : 18 / 49 < b) :
    ∀ᶠ k in atTop, ∀ {n A T}, Relaxed n k A (totalBudget g k) T →
      3 * k.sqrt + 1 - trial g b k < min T (min A (n - k)) := by
  filter_upwards [lower_test h (a := 3) (b := b) (by linarith)] with k ht
  exact ht.total

end PauliReadout.Cubic
