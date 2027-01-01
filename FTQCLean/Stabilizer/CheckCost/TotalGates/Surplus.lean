/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.TotalGates.Rates
import FTQCLean.Stabilizer.CheckCost.TotalGates.Shortening

/-!
# Measuring the surcharge above the absolute optimum

On any intermediate scale `g` the fourth-root oscillation and
the rounding of the reference length both disappear. Thus one can
measure the extra gates from the unknown exact minimum or from
the explicit leading terms `3k + (32/3)√k`.
-/

open Filter Real Topology Symp.Checks.TripartiteLatin

namespace StabCode.Work

/-- Extra gates growing faster than the fourth root and
slower than the square root of the payload. -/
structure GateSurplus (g : ℕ → ℝ) : Prop where
  above : Tendsto (fun k : ℕ => g k / √√(k : ℝ)) atTop atTop
  below : Tendsto (fun k : ℕ => g k / √(k : ℝ)) atTop (𝓝 0)

namespace GateSurplus

/-- The premium if the same gate count were used with `3⌊√k⌋` spares. -/
def reference (G : ℕ → ℕ) (k : ℕ) := G k - (3 * k + 3 * k.sqrt)

variable {g : ℕ → ℝ} {G : ℕ → ℕ} (h : GateSurplus g)
include h

theorem unbounded : Tendsto g atTop atTop := by
  apply (h.above.atTop_mul_atTop₀ TotalGates.fourth_tends).congr'
  filter_upwards [eventually_gt_atTop 0] with k hk
  exact div_mul_cancel₀ _ (by positivity)

theorem residual : Tendsto (fun k => totalCorrection k / g k) atTop (𝓝 0) := by
  have hu := h.above.const_div_atTop 4
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · filter_upwards [TotalGates.eventually_between, h.unbounded.eventually (eventually_gt_atTop 0)]
      with k hk hg
    exact div_nonneg ((Real.sqrt_nonneg _).trans hk.1) hg.le
  filter_upwards [TotalGates.eventually_between, h.unbounded.eventually (eventually_gt_atTop 0)]
    with k hk hg
  rw [div_div_eq_mul_div]
  exact div_le_div_of_nonneg_right hk.2 hg.le

theorem price_iff :
    Tendsto (fun k : ℕ => ((G k : ℝ) - (3 * k + 32 / 3 * √(k : ℝ))) / g k) atTop (𝓝 1) ↔
      Tendsto (fun k => ((G k : ℝ) - totalWork k) / g k) atTop (𝓝 1) := by
  constructor
  · intro hp
    have hh := hp.sub h.residual
    rw [sub_zero] at hh
    apply hh.congr
    intro k
    rw [← sub_div, totalCorrection]
    ring
  intro hp
  have hh := hp.add h.residual
  rw [add_zero] at hh
  apply hh.congr
  intro k
  rw [← add_div, totalCorrection]
  ring

variable (hp : Tendsto (fun k : ℕ => ((G k : ℝ) - (3 * k + 32 / 3 * √(k : ℝ))) / g k)
  atTop (𝓝 1))
include hp

theorem fixed_eq : ∀ᶠ k in atTop, fixedGates k (reference G k) = G k := by
  filter_upwards [hp.eventually (lt_mem_nhds zero_lt_one),
    h.unbounded.eventually (eventually_gt_atTop 0)] with k he hg
  have hh := (lt_div_iff₀ hg).mp he
  have hl : 3 * (k : ℝ) + 3 * (k.sqrt : ℝ) ≤ G k := by
    linarith only [hh, Real.nat_sqrt_le_real_sqrt (a := k), Real.sqrt_nonneg (k : ℝ)]
  have : 3 * k + 3 * k.sqrt ≤ G k := by exact_mod_cast hl
  exact Nat.add_sub_of_le this

theorem ratio :
    Tendsto (fun k => correction k (reference G k) / g k) atTop (𝓝 1) := by
  have hu := hp.add (h.unbounded.const_div_atTop 3)
  rw [add_zero] at hu
  have hh : ∀ᶠ k : ℕ in atTop,
      3 * (k : ℝ) + 3 * (k.sqrt : ℝ) + reference G k = G k :=
    (h.fixed_eq hp).mono fun _ he => by unfold fixedGates at he; exact_mod_cast he
  have hg := h.unbounded.eventually (eventually_gt_atTop 0)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hp hu ?_ ?_
  · filter_upwards [hh, hg] with k he hk
    apply div_le_div_of_nonneg_right _ hk.le
    unfold correction
    linarith only [he, Real.nat_sqrt_le_real_sqrt (a := k)]
  filter_upwards [hh, hg] with k he hk
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ hk.le
  unfold correction
  linarith only [he, Real.real_sqrt_le_nat_sqrt_succ (a := k)]

theorem intermediate : IntermediateBudget (reference G) := by
  constructor
  · apply ((h.ratio hp).pos_mul_atTop zero_lt_one h.above).congr'
    filter_upwards [h.unbounded.eventually (eventually_gt_atTop 0)] with k hk
    rw [← mul_div_assoc, div_mul_cancel₀ _ hk.ne']
  have hh := (h.ratio hp).mul h.below
  rw [mul_zero] at hh
  apply hh.congr'
  filter_upwards [h.unbounded.eventually (eventually_gt_atTop 0)] with k hk
  rw [← mul_div_assoc, div_mul_cancel₀ _ hk.ne']

theorem units :
    Tendsto (fun k => savingsScale k (reference G k) / (g k ^ 2 / √(k : ℝ)))
      atTop (𝓝 1) := by
  have hh := (h.ratio hp).pow 2
  rw [one_pow] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop 0] with k hk
  rw [div_pow, savingsScale]
  field_simp

end GateSurplus

end StabCode.Work
