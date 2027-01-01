/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.Redundancy.DensityWindow

/-!
# Every constant in the final unit of rate rounding is sharp

For the optimal rate-`1-1/a` one-error block, normalize length by
dividing by `a`, then subtract `log₂(3a) + log₂ log₂(3a)`. The set
of limit points is exactly the closed interval `[0,1]`. Any proposed
uniformly smaller interval therefore misses arbitrarily large
instances. For interior points we give explicit sampling sequences.
-/

open Filter Real
open scoped Topology

namespace StabCode.SingleDensity

variable {A : ℕ → ℕ} {c x : ℝ}

private theorem log_fill {a r : ℕ} (ha : 2 ≤ a) (hr : 1 ≤ r) :
    logb 2 (fill a r) = address a + logb 2 r - r := by
  rw [fill, logb_div (by positivity) (by positivity), logb_mul (by positivity) (by positivity),
    logb_pow, logb_self_eq_one (by norm_num), mul_one, address]

/-- The residual tends to minus the logarithm of the asymptotic
fraction of addresses used, away from the two transition points. -/
theorem residual_limit (ha : Tendsto A atTop atTop)
    (h : Tendsto (fun r => fill (A r) r) atTop (𝓝 c)) (hl : 1 / 2 < c) (hu : c < 1) :
    Tendsto (residual ∘ A) atTop (𝓝 (-logb 2 c)) := by
  have hlog := h.logb (b := 2) (by linarith)
  have hratio : Tendsto (fun r : ℕ => address (A r) / r) atTop (𝓝 1) := by
    have hh := (hlog.div_atTop tendsto_natCast_atTop_atTop).sub
      (logb_ratio.comp tendsto_natCast_atTop_atTop)
    have ht := hh.add_const 1
    rw [sub_zero, zero_add] at ht
    apply ht.congr'
    filter_upwards [eventually_ge_atTop 1, ha.eventually (eventually_ge_atTop 2)] with r hr hm
    have hn : (r : ℝ) ≠ 0 := by positivity
    simp only [Function.comp_apply, log_fill hm hr]
    field_simp
    ring
  have ht := hlog.neg.sub (hratio.logb (b := 2) one_ne_zero)
  rw [logb_one, sub_zero] at ht
  apply ht.congr'
  filter_upwards [window_eventually ha h hl hu, eventually_ge_atTop 1,
    ha.eventually (eventually_ge_atTop 2)] with r he hr hm
  have hx : 0 < address (A r) := by linarith [address_ge hm]
  have hn : (A r : ℝ) ≠ 0 := by positivity
  rw [Function.comp_apply, residual, unitLength, he, Nat.cast_mul, mul_div_cancel_right₀ _ hn,
    log_fill hm hr, logb_div hx.ne' (by positivity)]
  ring

theorem interior (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    MapClusterPt x atTop residual := by
  obtain ⟨h₀, h₁⟩ := hx
  let c := (2 : ℝ) ^ (-x)
  have hc : 0 < c := by unfold c; positivity
  have hl : 1 / 2 < c := by
    have hh := rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
      (by linarith : (-1 : ℝ) < -x)
    simpa only [c, Real.rpow_neg_one, one_div] using hh
  have hu : c < 1 := by
    have hh := rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
      (by linarith : -x < 0)
    simpa [c] using hh
  have hh := residual_limit (sample_grows hc) (sample_fill hc) hl hu
  rw [show -logb 2 c = x by
    unfold c
    rw [logb_rpow (by norm_num) (by norm_num), neg_neg]] at hh
  exact MapClusterPt.of_comp (sample_grows hc) hh.mapClusterPt

/-- **Exact third-order range for the optimal length.** -/
theorem cluster_iff :
    MapClusterPt x atTop residual ↔ x ∈ Set.Icc (0 : ℝ) 1 := by
  constructor
  · intro h
    constructor
    · by_contra! hx
      have ht := h.frequently (p := fun y => y < 0) (gt_mem_nhds hx)
      obtain ⟨a, ha, hu⟩ := (ht.and_eventually (eventually_ge_atTop 2)).exists
      exact ha.not_ge (residual_bounds hu).1
    by_contra! hx
    obtain ⟨y, hy, hy'⟩ := exists_between hx
    have ht := h.frequently (p := fun z => y < z) (lt_mem_nhds hy')
    have hw := remainder_limit.eventually (gt_mem_nhds (by linarith : 0 < y - 1))
    obtain ⟨a, ha, hu, hv⟩ := (ht.and_eventually ((eventually_ge_atTop 2).and hw)).exists
    change remainder a < y - 1 at hv
    change y < residual a at ha
    linarith [(residual_bounds hu).2]
  have hs : IsClosed {z | MapClusterPt z atTop residual} := isClosed_setOfPred_clusterPt
  have he : Set.Ioo (0 : ℝ) 1 ⊆ {z | MapClusterPt z atTop residual} := fun _ h => interior h
  rw [← closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
  exact fun h => closure_minimal he hs h

end StabCode.SingleDensity
