/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.TotalGates.Minimum
import FTQCLean.Stabilizer.CheckCost.TripartiteLatin.Premium.Cluster

/-!
# The square-root and fourth-root terms in total work

The absolute optimum has leading terms `3k + (32/3)√k`.
The residual is positive and of order `k^(1/4)`. Its normalized
lower envelope is sharp even when the length is free.
-/

open Filter Real Topology Asymptotics Symp.Checks.TripartiteLatin

namespace StabCode.Work

/-- Residual of the minimum total interaction count. -/
noncomputable def totalCorrection (k : ℕ) :=
  (totalWork k : ℝ) - (3 * k + 32 / 3 * √(k : ℝ))

/-- Normalize the residual by the fourth root of the payload. -/
noncomputable def totalScaled (k : ℕ) := totalCorrection k / √√(k : ℝ)

namespace TotalGates

variable {k : ℕ}

theorem eventually_room : ∀ᶠ k : ℕ in atTop, 56 ≤ k.sqrt.sqrt.sqrt :=
  (eventually_ge_atTop (56 ^ 8)).mono fun _ h =>
    Nat.le_sqrt.mpr (Nat.le_sqrt.mpr (Nat.le_sqrt.mpr h))

theorem fourth_tends : Tendsto (fun k : ℕ => √√(k : ℝ)) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)

theorem lower (hp : 56 ≤ k.sqrt.sqrt.sqrt) :
    correction k (premium k) - 2 ≤ totalCorrection k := by
  have h : 3 * (k : ℝ) + (3 * (k.sqrt : ℝ) + 1) + premium k ≤ totalWork k :=
    by exact_mod_cast totalWork_lower hp
  unfold totalCorrection correction
  linarith only [h, Real.real_sqrt_le_nat_sqrt_succ (a := k)]

theorem upper {e : ℕ} (h : Fits k (3 * k.sqrt + 4) e) :
    totalCorrection k ≤ correction k e + 4 := by
  have ht : (totalWork k : ℝ) ≤ 3 * (k : ℝ) + (3 * (k.sqrt : ℝ) + 4) + e :=
    by exact_mod_cast h.total
  unfold totalCorrection correction
  linarith only [ht, Real.nat_sqrt_le_real_sqrt (a := k)]

theorem scaled_lower :
    ∀ᶠ k : ℕ in atTop, √14 / 3 - 183 / √√(k : ℝ) ≤ totalScaled k := by
  filter_upwards [eventually_room, eventually_gt_atTop 0] with k hp hk
  have hx : 0 < √√(k : ℝ) := by positivity
  rw [totalScaled, le_div_iff₀ hx, sub_mul, div_mul_cancel₀ _ hx.ne']
  linarith only [lower hp, correction_lower (le_refl (premium k))]

theorem scaled_upper :
    ∀ᶠ k : ℕ in atTop, totalScaled k ≤ 29 * √6 / 18 + 24 / √√√(k : ℝ) + 170 / √√(k : ℝ) := by
  filter_upwards [eventually_large, eventually_gt_atTop 0] with k hp hk
  have hx : 0 < √√(k : ℝ) := by positivity
  have hu : 0 < √√√(k : ℝ) := by positivity
  have he : 24 / √√√(k : ℝ) * √√(k : ℝ) = 24 * √√√(k : ℝ) := by
    conv_lhs => rhs; rw [← Real.sq_sqrt hx.le, sq]
    rw [← mul_assoc, div_mul_cancel₀ _ hu.ne']
  rw [totalScaled, div_le_iff₀ hx, add_mul, div_mul_cancel₀ _ hx.ne', add_mul, he]
  linarith only [upper (Fits.economy hp), economy_correction hp le_rfl]

theorem lower_limit : Tendsto (fun k : ℕ => √14 / 3 - 183 / √√(k : ℝ))
    atTop (𝓝 (√14 / 3)) := by
  simpa using (fourth_tends.const_div_atTop 183).const_sub (√14 / 3)

theorem bounded_below : IsBoundedUnder (· ≥ ·) atTop totalScaled :=
  lower_limit.isBoundedUnder_ge.mono_ge scaled_lower

theorem bounded_above : IsBoundedUnder (· ≤ ·) atTop totalScaled :=
  (scaled_upper_limit (29 * √6 / 18) 24 170).isBoundedUnder_le.mono_le scaled_upper

theorem eventually_between :
    ∀ᶠ k : ℕ in atTop, √√(k : ℝ) ≤ totalCorrection k ∧
      totalCorrection k ≤ 4 * √√(k : ℝ) := by
  have hl : (1 : ℝ) < √14 / 3 := by
    rw [lt_div_iff₀ (by norm_num), Real.lt_sqrt (by norm_num)]
    norm_num
  have hu : 29 * √6 / 18 < 4 := by
    have : √6 < 49 / 20 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    linarith
  filter_upwards [lower_limit.eventually (lt_mem_nhds hl), scaled_lower, scaled_upper,
    (scaled_upper_limit _ 24 170).eventually (gt_mem_nhds hu),
    eventually_gt_atTop 0] with k ha hb hc hd hk
  have hp : 0 < √√(k : ℝ) := by positivity
  exact ⟨(one_lt_div hp).mp (ha.trans_le hb) |>.le, (div_lt_iff₀ hp).mp (hc.trans_lt hd) |>.le⟩

end TotalGates

open TotalGates

theorem totalWork_theta :
    totalCorrection =Θ[atTop] (fun k : ℕ => √√(k : ℝ)) := by
  constructor
  · refine IsBigO.of_bound 4 ?_
    filter_upwards [eventually_between] with k hk
    have hp := (Real.sqrt_nonneg _).trans hk.1
    simpa only [Real.norm_eq_abs, abs_of_nonneg hp, abs_of_nonneg (Real.sqrt_nonneg _)] using hk.2
  refine IsBigO.of_bound 1 ?_
  filter_upwards [eventually_between] with k hk
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), one_mul]
  exact hk.1.trans (le_abs_self _)

theorem totalWork_limit :
    Tendsto (fun k : ℕ => ((totalWork k : ℝ) - 3 * k) / √(k : ℝ)) atTop (𝓝 (32 / 3)) := by
  have hu := (fourth_tends.const_div_atTop 4).const_add (32 / 3)
  rw [add_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · filter_upwards [eventually_between, eventually_gt_atTop 0] with k hk ht
    rw [le_div_iff₀ (by positivity)]
    unfold totalCorrection at hk
    linarith only [hk.1, Real.sqrt_nonneg √(k : ℝ)]
  filter_upwards [eventually_between, eventually_gt_atTop 0] with k hk ht
  have hp : 0 < √√(k : ℝ) := by positivity
  have he : 4 / √√(k : ℝ) * √(k : ℝ) = 4 * √√(k : ℝ) := by
    conv_lhs => rhs; rw [← Real.sq_sqrt (Real.sqrt_nonneg _), sq]
    rw [← mul_assoc, div_mul_cancel₀ _ hp.ne']
  rw [div_le_iff₀ (by positivity), add_mul, he]
  unfold totalCorrection at hk
  linarith only [hk.2]

end StabCode.Work
