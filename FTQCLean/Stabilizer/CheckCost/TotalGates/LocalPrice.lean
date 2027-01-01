/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.TotalGates.Whole

/-!
# Gate prices near the rounded readout optimum

Move the surcharge so that the new continuous prediction is
within `o(1)` of a prescribed cap plus a fixed offset. This
allows arbitrary bounded changes to the cap at each payload.
One resource unit corresponds to `(7/3)√k/g` gates.
-/

open Filter Real Topology StabCode.Work.CubicSurplus

namespace StabCode.Work.Whole

/-- Gate increments measured in units of a change of one layer. -/
noncomputable def slope (g : ℕ → ℝ) (k : ℕ) : ℝ := 3 / 7 * (g k / √(k : ℝ))

/-- The cap stays a bounded number of units from the prediction. -/
def Near (g : ℕ → ℝ) (s : ℕ → ℕ) : Prop :=
  ∃ M : ℝ, ∀ᶠ k in atTop, |(s k : ℝ) - center g k| ≤ M

/-- A surcharge targeting the prescribed cap plus `x`. -/
noncomputable def quote (g : ℕ → ℝ) (s : ℕ → ℕ) (x : ℝ) (k : ℕ) :=
  g k - ((s k : ℝ) - center g k + x) / slope g k

variable {g : ℕ → ℝ} {s : ℕ → ℕ} (h : GateSurplus g)

include h in
theorem slope_pos : ∀ᶠ k in atTop, 0 < slope g k := by
  filter_upwards [h.unbounded.eventually (eventually_gt_atTop 0), eventually_gt_atTop 0]
    with k hg hk
  unfold slope
  positivity

include h in
theorem slope_small : Tendsto (slope g) atTop (𝓝 0) := by
  have ht := h.below.const_mul (3 / 7)
  rw [mul_zero] at ht
  exact ht

namespace Near

variable (hs : Near g s) (x : ℝ)
include hs

include h in
theorem large : Tendsto s atTop atTop := by
  obtain ⟨M, hm⟩ := hs
  apply tendsto_atTop.2
  intro n
  filter_upwards [hm, (center_large h).eventually (eventually_ge_atTop (n + M))] with k hk hc
  exact_mod_cast show (n : ℝ) ≤ s k by linarith only [(abs_le.mp hk).1, hc]

theorem pred : Near g (fun k => s k - 1) := by
  obtain ⟨M, hm⟩ := hs
  refine ⟨M + 1, ?_⟩
  filter_upwards [hm] with k hk
  have ht : (s k : ℝ) ≤ ((s k - 1 : ℕ) : ℝ) + 1 := by
    exact_mod_cast show s k ≤ s k - 1 + 1 by omega
  have hu : ((s k - 1 : ℕ) : ℝ) ≤ s k := by exact_mod_cast Nat.sub_le _ _
  rw [abs_le] at hk ⊢
  constructor <;> linarith

private theorem bounded :
    IsBoundedUnder (· ≤ ·) atTop (norm ∘ fun k => (s k : ℝ) - center g k + x) := by
  obtain ⟨M, hm⟩ := hs
  refine ⟨M + |x|, eventually_map.mpr ?_⟩
  filter_upwards [hm] with k hk
  rw [Function.comp_apply, Real.norm_eq_abs]
  exact (abs_add_le _ _).trans (add_le_add_left hk _)

include h

theorem ratio : Tendsto (fun k => quote g s x k / g k) atTop (𝓝 1) := by
  have ht := (isBoundedUnder_le_mul_tendsto_zero (hs.bounded x)
    ((first_large h).const_div_atTop (7 / 3))).const_sub 1
  rw [sub_zero] at ht
  apply ht.congr'
  filter_upwards [h.unbounded.eventually (eventually_gt_atTop 0), eventually_gt_atTop 0]
    with k hg hk
  unfold quote slope first
  field_simp

theorem surplus : GateSurplus (quote g s x) := by
  have hr := hs.ratio h x
  have hb := hr.mul h.below
  rw [mul_zero] at hb
  refine ⟨(hr.pos_mul_atTop zero_lt_one h.above).congr' ?_, hb.congr' ?_⟩
  all_goals
    filter_upwards [h.unbounded.eventually (eventually_gt_atTop 0)] with k hk
    exact div_mul_div_cancel₀ hk.ne'

theorem cubic {z : ℝ} (hz : Tendsto (second g) atTop (𝓝 z)) :
    Tendsto (second (quote g s x)) atTop (𝓝 z) := by
  have ht := ((hs.ratio h x).pow 3).mul hz
  rw [one_pow, one_mul] at ht
  apply ht.congr'
  filter_upwards [h.unbounded.eventually (eventually_gt_atTop 0)] with k hk
  rw [div_pow, second, second, div_mul_div_cancel₀ (by positivity)]

theorem target :
    Tendsto (fun k => center (quote g s x) k - s k) atTop (𝓝 x) := by
  have ht := (hs.ratio h x).sub_const 1
  rw [sub_self] at ht
  have hh := ((isBoundedUnder_le_mul_tendsto_zero (hs.bounded x) ht).div_const 2).add_const x
  rw [zero_div, zero_add] at hh
  apply hh.congr'
  filter_upwards [h.unbounded.eventually (eventually_gt_atTop 0), eventually_gt_atTop 0]
    with k hg hk
  have he : quote g s x k - g k = -((s k : ℝ) - center g k + x) / slope g k := by
    rw [quote, sub_right_comm, sub_self, zero_sub, neg_div]
  have hx : center (quote g s x) k = center g k -
      3 / 14 * ((quote g s x k - g k) * (quote g s x k + g k) / √(k : ℝ)) := by
    unfold center first
    ring
  rw [hx, he, slope]
  field_simp
  ring

/-- Rounding the two budgets independently changes the answer by
at most one gate, negligible in units of the local slope. -/
theorem rounded_shift {b : ℕ → ℝ} (hb : ∀ k, 0 ≤ b k) :
    Tendsto (fun k => ((⌊b k + g k⌋₊ : ℝ) - ⌊b k + quote g s x k⌋₊) * slope g k -
      ((s k : ℝ) - center g k)) atTop (𝓝 x) := by
  have hl := (slope_small h).const_sub x
  have hu := (slope_small h).const_add x
  rw [sub_zero] at hl
  rw [add_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_
  all_goals
    filter_upwards [h.unbounded.eventually (eventually_gt_atTop 0),
      (hs.surplus h x).unbounded.eventually (eventually_gt_atTop 0), slope_pos h]
      with k hg hq hp
    have he : (g k - quote g s x k) * slope g k = (s k : ℝ) - center g k + x := by
      rw [quote, sub_sub_cancel, div_mul_cancel₀ _ hp.ne']
    have h₁ := Nat.floor_le (add_nonneg (hb k) hg.le)
    have h₂ := Nat.floor_le (add_nonneg (hb k) hq.le)
    have h₃ := Nat.lt_floor_add_one (b k + g k)
    have h₄ := Nat.lt_floor_add_one (b k + quote g s x k)
    linarith only [he, mul_le_mul_of_nonneg_right h₁ hp.le, mul_le_mul_of_nonneg_right h₂ hp.le,
      mul_le_mul_of_nonneg_right h₃.le hp.le, mul_le_mul_of_nonneg_right h₄.le hp.le]

end Near

end StabCode.Work.Whole
