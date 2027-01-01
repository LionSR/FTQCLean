/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.TripartiteLatin.Premium.FastWindow

/-!
# The gate price of a growing saving in depth

Write `t = ⌊√k⌋`. If `m/t → 0`, the correction to `(23/3)√k`
at depth `3t-m` is asymptotic to `√D/3`. If also `m → ∞`, the
position of `k` between squares disappears from the leading
term, which becomes `(√42/3)√m k^(1/4)`.
-/

open Filter Real Topology StabCode.Work

namespace Symp.Checks.TripartiteLatin.FastWindow

variable {f m : ℕ → ℕ}

theorem root_tends : Tendsto Nat.sqrt atTop atTop :=
  tendsto_atTop.2 fun t => (eventually_ge_atTop (t * t)).mono fun _ => Nat.le_sqrt.mpr

theorem floor_ratio :
    Tendsto (fun k : ℕ => (k.sqrt : ℝ) / √(k : ℝ)) atTop (𝓝 1) := by
  have ht : Tendsto (fun k : ℕ => √(k : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hl := (ht.const_div_atTop 1).const_sub 1
  rw [sub_zero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with k hk
    have hp : 0 < √(k : ℝ) := by positivity
    rw [le_div_iff₀ hp, sub_mul, div_mul_cancel₀ _ hp.ne']
    linarith only [Real.real_sqrt_le_nat_sqrt_succ (a := k)]
  filter_upwards [eventually_gt_atTop 0] with k hk
  exact (div_le_one (by positivity)).mpr Real.nat_sqrt_le_real_sqrt

theorem eventually_room (hm : Tendsto (fun k => (m k : ℝ) / k.sqrt) atTop (𝓝 0)) :
    ∀ᶠ k in atTop, 65536 * (m k + 2) ≤ k.sqrt := by
  filter_upwards [hm.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 131072)),
    root_tends.eventually (eventually_ge_atTop 262144)] with k hh hk
  have hp : 0 < (k.sqrt : ℝ) := by exact_mod_cast (show 0 < k.sqrt by omega)
  have hu : 131072 * (m k : ℝ) < k.sqrt := by linarith only [(div_lt_iff₀ hp).mp hh]
  have hx : 131072 * m k < k.sqrt := by exact_mod_cast hu
  omega

theorem demand_tends (m : ℕ → ℕ) :
    Tendsto (fun k => (fastDemand k (m k) : ℝ)) atTop atTop := by
  apply tendsto_natCast_atTop_atTop.comp
  refine tendsto_atTop_mono (f := Nat.sqrt) (fun k => ?_) root_tends
  exact (Nat.le_mul_of_pos_left k.sqrt (by omega)).trans (fastDemand_bounds k (m k)).1

private theorem small (hm : Tendsto (fun k => (m k : ℝ) / k.sqrt) atTop (𝓝 0)) :
    Tendsto (fun k => (m k : ℝ) / √(fastDemand k (m k) : ℝ)) atTop (𝓝 0) := by
  have hh := hm.sqrt
  rw [Real.sqrt_zero] at hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
    (.of_forall fun _ => by positivity) ?_
  filter_upwards [root_tends.eventually (eventually_gt_atTop 0),
    (demand_tends m).eventually (eventually_gt_atTop 0)] with k hk hd
  have hl : m k * k.sqrt ≤ fastDemand k (m k) :=
    (Nat.mul_le_mul_right _ (by omega)).trans (fastDemand_bounds k _).1
  have hu : (m k : ℝ) * k.sqrt ≤ fastDemand k (m k) := by exact_mod_cast hl
  rw [Real.le_sqrt (by positivity) (by positivity), div_pow, Real.sq_sqrt hd.le,
    div_le_div_iff₀ hd (by positivity), sq, mul_assoc]
  exact mul_le_mul_of_nonneg_left hu (by positivity)

/-- The leading correction uniformly for all sublinear savings. -/
theorem price (h : ∀ᶠ k in atTop, FastWindow k (m k) (f k))
    (hm : Tendsto (fun k => (m k : ℝ) / k.sqrt) atTop (𝓝 0)) :
    Tendsto (fun k => correction k (f k) / √(fastDemand k (m k) : ℝ)) atTop (𝓝 (1 / 3)) := by
  have hd : Tendsto (fun k => √(fastDemand k (m k) : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (demand_tends m)
  have hr : Tendsto (fun k => √√(fastDemand k (m k) : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp hd
  have hu := ((hr.const_div_atTop 24).add ((small hm).const_mul 4)).add (hd.const_div_atTop 131)
  rw [mul_zero, add_zero, add_zero] at hu
  rw [tendsto_iff_dist_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (.of_forall fun _ => dist_nonneg) ?_
  filter_upwards [h, hd.eventually (eventually_gt_atTop 0)] with k hh hp
  let x := √(fastDemand k (m k) : ℝ)
  have hx : 0 < x := hp
  have ht : 0 < √x := Real.sqrt_pos.mpr hx
  change dist (correction k (f k) / x) (1 / 3) ≤ 24 / √x + 4 * (m k / x) + 131 / x
  rw [Real.dist_eq, show correction k (f k) / x - 1 / 3 =
    (correction k (f k) - x / 3) / x by field_simp,
    abs_div, abs_of_pos hx, div_le_iff₀ hx]
  refine hh.error.trans (le_of_eq ?_)
  change 24 * √x + 4 * (m k : ℝ) + 131 = _
  rw [add_mul, add_mul, mul_assoc 4, div_mul_cancel₀ _ hx.ne', div_mul_cancel₀ _ hx.ne',
    div_mul_eq_mul_div, div_eq_iff ht.ne' |>.mpr (show 24 * x = 24 * √x * √x by
      rw [mul_assoc, Real.mul_self_sqrt hx.le])]

private theorem demand_ratio (hg : Tendsto m atTop atTop) :
    Tendsto (fun k => (fastDemand k (m k) : ℝ) / (m k * √(k : ℝ))) atTop (𝓝 42) := by
  have ht : Tendsto (fun k => (m k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hg
  have hl := floor_ratio.const_mul 42
  have hu := ((ht.const_div_atTop 224).const_add 42).mul floor_ratio
  rw [mul_one] at hl
  rw [add_zero, mul_one] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_
  · filter_upwards [ht.eventually (eventually_gt_atTop 0), eventually_gt_atTop 0] with k hp hk
    have hb : (98 + 42 * (m k : ℝ)) * k.sqrt ≤ fastDemand k (m k) :=
      by exact_mod_cast (fastDemand_bounds k (m k)).1
    field_simp
    nlinarith only [hb, Nat.cast_nonneg (α := ℝ) k.sqrt]
  filter_upwards [ht.eventually (eventually_gt_atTop 0), eventually_gt_atTop 0] with k hp hk
  have hb : (fastDemand k (m k) : ℝ) ≤ (224 + 42 * (m k : ℝ)) * k.sqrt :=
    by exact_mod_cast (fastDemand_bounds k (m k)).2
  field_simp
  linarith only [hb]

/-- When the number of layers saved diverges, the coefficient
is independent of where the payload lies between squares. -/
theorem growing (h : ∀ᶠ k in atTop, FastWindow k (m k) (f k))
    (hm : Tendsto (fun k => (m k : ℝ) / k.sqrt) atTop (𝓝 0))
    (hg : Tendsto m atTop atTop) :
    Tendsto (fun k => correction k (f k) / (√(m k : ℝ) * √√(k : ℝ))) atTop (𝓝 (√42 / 3)) := by
  have ht := (price h hm).mul (demand_ratio hg).sqrt
  rw [one_div, inv_mul_eq_div] at ht
  apply ht.congr'
  filter_upwards [(demand_tends m).eventually (eventually_gt_atTop 0)] with k hd
  have hp := (Real.sqrt_pos.mpr hd).ne'
  rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity : 0 ≤ (m k : ℝ)),
    ← mul_div_assoc, div_mul_cancel₀ _ hp]

end Symp.Checks.TripartiteLatin.FastWindow
