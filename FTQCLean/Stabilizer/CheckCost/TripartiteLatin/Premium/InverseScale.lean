/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.TripartiteLatin.Premium.FastRates

/-!
# Inverting the square-root price of a shorter deadline

For a budget `e` write `g = e - (23/3)√k`. Between the fourth-root
and square-root scales the natural unit of saving is `g²/√k`.
Test a saving of `⌊a g²/√k⌋`. The price of the saving, after
subtracting the leading term, is asymptotic to `(√(42a)/3) g`.
-/

open Filter Real Topology StabCode.Work

namespace Symp.Checks.TripartiteLatin

/-- Unit for measuring the savings bought by a premium. -/
noncomputable def savingsScale (k e : ℕ) := correction k e ^ 2 / √(k : ℝ)

/-- A budget above the oscillating fourth-root regime but
with the optimal coefficient of the square root. -/
structure IntermediateBudget (e : ℕ → ℕ) : Prop where
  above : Tendsto (fun k => correction k (e k) / √√(k : ℝ)) atTop atTop
  below : Tendsto (fun k => correction k (e k) / √(k : ℝ)) atTop (𝓝 0)

namespace IntermediateBudget

/-- Candidate saving, measured from `3⌊√k⌋`. -/
noncomputable def trial (e : ℕ → ℕ) (a : ℝ) (k : ℕ) :=
  ⌊a * savingsScale k (e k)⌋₊

variable {e : ℕ → ℕ} {a : ℝ} (h : IntermediateBudget e)
include h

theorem positive : ∀ᶠ k in atTop, 0 < correction k (e k) := by
  filter_upwards [h.above.eventually (eventually_gt_atTop 0), eventually_gt_atTop 0]
    with k he hk
  simpa only [zero_mul] using (lt_div_iff₀ (by positivity)).mp he

theorem scale_tends : Tendsto (fun k => savingsScale k (e k)) atTop atTop := by
  apply (h.above.atTop_mul_atTop₀ h.above).congr
  intro k
  rw [← sq, div_pow, Real.sq_sqrt (Real.sqrt_nonneg _)]
  rfl

theorem scale_small :
    Tendsto (fun k => savingsScale k (e k) / k.sqrt) atTop (𝓝 0) := by
  have hh := (h.below.pow 2).div FastWindow.floor_ratio one_ne_zero
  rw [zero_pow (by decide : 2 ≠ 0), zero_div] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop 0] with k hk
  unfold savingsScale
  rw [Pi.div_apply, div_pow, sq (√(k : ℝ))]
  field_simp

variable (ha : 0 < a)
include ha

theorem trial_tends : Tendsto (trial e a) atTop atTop :=
  tendsto_nat_floor_atTop.comp (h.scale_tends.const_mul_atTop ha)

theorem trial_ratio :
    Tendsto (fun k => (trial e a k : ℝ) / savingsScale k (e k)) atTop (𝓝 a) := by
  have hh := (tendsto_nat_floor_div_atTop.comp (h.scale_tends.const_mul_atTop ha)).mul_const a
  rw [one_mul] at hh
  apply hh.congr
  intro k
  change (trial e a k : ℝ) / (a * savingsScale k (e k)) * a = _
  field_simp

theorem trial_small :
    Tendsto (fun k => (trial e a k : ℝ) / k.sqrt) atTop (𝓝 0) := by
  have hh := (h.trial_ratio ha).mul h.scale_small
  rw [mul_zero] at hh
  apply hh.congr'
  filter_upwards [h.scale_tends.eventually (eventually_gt_atTop 0)] with k hp
  rw [← mul_div_assoc, div_mul_cancel₀ _ hp.ne']

theorem room : ∀ᶠ k in atTop, 65536 * (trial e a k + 2) ≤ k.sqrt :=
  FastWindow.eventually_room (h.trial_small ha)

/-- The coefficient crosses one at `a = 3/14`. -/
theorem price {f : ℕ → ℕ} (hf : ∀ᶠ k in atTop, FastWindow k (trial e a k) (f k)) :
    Tendsto (fun k => correction k (f k) / correction k (e k)) atTop
      (𝓝 (√(42 * a) / 3)) := by
  have hh := (FastWindow.growing hf (h.trial_small ha) (h.trial_tends ha)).mul
    (h.trial_ratio ha).sqrt
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 42), ← div_mul_eq_mul_div]
  apply hh.congr'
  filter_upwards [h.positive, (h.trial_tends ha).eventually (eventually_gt_atTop 0),
    eventually_gt_atTop 0] with k he hm hk
  rw [Real.sqrt_div (by positivity), savingsScale, Real.sqrt_div (sq_nonneg _),
    Real.sqrt_sq he.le]
  field_simp

end IntermediateBudget

end Symp.Checks.TripartiteLatin
