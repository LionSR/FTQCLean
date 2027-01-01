/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Analysis.ClusterInterval
import FTQCLean.Stabilizer.CheckCost.TripartiteLatin.Premium.Unrestricted

/-!
# The unrestricted optimal premium has a whole interval of limit points

A code with one more logical qubit is still feasible when the
payload is reduced by one. This limits a downward jump to two
gates. After normalization no downward crossing can skip a
fixed interval, even if the optimizing length changes abruptly.
-/

open Filter Real Topology Symp.Checks.TripartiteLatin

namespace StabCode.Work

theorem premium_drop (k : ℕ) : premium k ≤ premium (k + 1) + 2 := by
  have := ((optimum (k + 1)).mono (Nat.le_succ k) le_rfl).lower
  omega

private theorem step {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ a + 1) : √b ≤ √a + 1 := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  linarith only [hb, Real.sq_sqrt ha, Real.sqrt_nonneg a]

theorem root_step (k : ℕ) : √((k + 1 : ℕ) : ℝ) ≤ √(k : ℝ) + 1 :=
  step (by positivity) (by push_cast; exact le_rfl)

/-- After fourth-root normalization, a function with bounded
downward jumps cannot skip an interval on its way down. -/
theorem fourth_crossing {f : ℕ → ℝ} {C : ℝ} (hd : ∀ k, f k ≤ f (k + 1) + C)
    (x ε : ℝ) (he : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, x < f k / √√(k : ℝ) → x - ε < f (k + 1) / √√((k + 1 : ℕ) : ℝ) := by
  have ht : Tendsto (fun k : ℕ => √√(k : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [ht.eventually (eventually_gt_atTop ((C + |x|) / ε)),
    eventually_gt_atTop 0] with k hk hp hx
  have hr := step (Real.sqrt_nonneg _) (root_step k)
  have hu : √√(k : ℝ) ≤ √√((k + 1 : ℕ) : ℝ) := by gcongr; omega
  have hw : x * √√((k + 1 : ℕ) : ℝ) ≤ x * √√(k : ℝ) + |x| := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr (le_abs_self x)) (sub_nonneg.mpr hu),
      mul_le_mul_of_nonneg_left hr (abs_nonneg x)]
  have hy := (div_lt_iff₀ he).mp hk
  rw [lt_div_iff₀ (by positivity)] at hx ⊢
  linarith only [hd k, hx, hw, hy, mul_le_mul_of_nonneg_left hu he.le]

private theorem crossing (x ε : ℝ) (he : 0 < ε) :
    ∀ᶠ k in atTop, x < scaled premium k → x - ε < scaled premium (k + 1) := by
  apply fourth_crossing (f := fun k => correction k (premium k)) (C := 10) _ x ε he
  intro k
  have hd : (premium k : ℝ) ≤ premium (k + 1) + (2 : ℝ) := by exact_mod_cast premium_drop k
  unfold correction
  linarith only [hd, root_step k]

theorem premium_scaled_bounded_below : IsBoundedUnder (· ≥ ·) atTop (scaled premium) := by
  have hh := ((scaled_upper_limit (√14 / 3) 0 (-181)).isBoundedUnder_ge)
  apply hh.mono_ge
  filter_upwards [eventually_gt_atTop 0] with k hk
  have hp : 0 < √√(k : ℝ) := by positivity
  rw [scaled, zero_div, add_zero, le_div_iff₀ hp, add_mul, div_mul_cancel₀ _ hp.ne']
  exact correction_lower (le_refl (premium k))

/-- The cluster set is an interval even though the exact upper
endpoint has not been determined. -/
theorem premium_spectrum (x : ℝ) :
    MapClusterPt x atTop (scaled premium) ↔
      √14 / 3 ≤ x ∧ x ≤ limsup (scaled premium) atTop := by
  have hu : IsBoundedUnder (· ≤ ·) atTop (scaled premium) :=
    economy_scaled_bound (eventually_large.mono fun _ hk => (Fits.economy hk).premium_le)
  rw [mapClusterPt_iff_of_crossings premium_scaled_bounded_below hu x (crossing x),
    premium_oscillation.1]

/-- Every coefficient from `√14/3` to `√98/6` is attained
as a subsequential limit of the minimum over all lengths. -/
theorem premium_cluster {x : ℝ} (hl : √14 / 3 ≤ x) (hu : x ≤ √98 / 6) :
    MapClusterPt x atTop (scaled premium) :=
  (premium_spectrum x).mpr ⟨hl, hu.trans premium_oscillation.2.1⟩

end StabCode.Work
