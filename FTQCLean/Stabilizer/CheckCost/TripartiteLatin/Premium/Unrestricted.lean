/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.FourthRoot.Position
import FTQCLean.Stabilizer.CheckCost.TripartiteLatin.Premium.Rates

/-!
# Oscillation of the unconstrained premium

The low-price panels attain `√14/3` in the limit. At
`k = (6u)² + u`, the unit cut and the edge count force
at least `√98/6` in the same normalization, even when
all physical lengths and clock budgets are allowed.
-/

open Filter Real Topology Symp.Checks.TripartiteLatin

namespace StabCode.Work

variable {f : ℕ → ℕ} {e k : ℕ}

/-- A second, larger fourth-root term on a prescribed sequence
of payloads. -/
theorem correction_position (hk : 2 ^ 21 ≤ k.sqrt) (hu : 6 * k = 6 * k.sqrt ^ 2 + k.sqrt)
    (he : premium k ≤ e) :
    √98 / 6 * √√(k : ℝ) - 130 ≤ correction k e := by
  let d := slack k (premium k)
  have h : 98 * k.sqrt ≤ 4 * d ^ 2 := by
    have hp := premium_position hk
    have := Nat.sub_add_cancel (Nat.sqrt_le' k)
    unfold d
    omega
  have hl : 23 * (k.sqrt : ℝ) + d ≤ 3 * (e : ℝ) + 360 := by
    have := premium_parity_lower k
    exact_mod_cast (show 23 * k.sqrt + d ≤ 3 * e + 360 by unfold d slack; omega)
  have hh := Real.real_sqrt_le_nat_sqrt_succ (a := k)
  have hd : 98 * (k.sqrt : ℝ) ≤ 4 * (d : ℝ) ^ 2 := by exact_mod_cast h
  have hv : √98 * √√(k : ℝ) ≤ 2 * (d : ℝ) + 10 := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 98)]
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    linarith only [hh, hd, Nat.cast_nonneg (α := ℝ) d]
  unfold correction
  linarith only [hl, hv, hh]

private theorem position_tends :
    Tendsto (fun u : ℕ => (6 * u) ^ 2 + u) atTop atTop :=
  tendsto_atTop_mono (f := id) (fun _ => Nat.le_add_left _ _) tendsto_id

private theorem position_lower (hl : ∀ᶠ k in atTop, premium k ≤ f k) :
    ∀ᶠ u : ℕ in atTop, let k : ℕ := (6 * u) ^ 2 + u
      √98 / 6 - 130 / √√(k : ℝ) ≤ scaled f k := by
  filter_upwards [position_tends.eventually hl, eventually_ge_atTop (2 ^ 21)] with u he hu
  let k : ℕ := (6 * u) ^ 2 + u
  have hx : k.sqrt = 6 * u := by
    have ha : 6 * u ≤ k.sqrt := Nat.le_sqrt'.mpr (Nat.le_add_right _ _)
    have hb : k.sqrt < 6 * u + 1 := Nat.sqrt_lt'.mpr (by unfold k; nlinarith)
    omega
  have hk : 2 ^ 21 ≤ k.sqrt := by omega
  have ht : 6 * k = 6 * k.sqrt ^ 2 + k.sqrt := by rw [hx]; unfold k; ring
  have hs : 0 < k := by have := Nat.sqrt_le_self k; omega
  have hp : 0 < √√(k : ℝ) := by positivity
  change √98 / 6 - 130 / √√(k : ℝ) ≤ scaled f k
  rw [scaled, le_div_iff₀ hp, sub_mul, div_mul_cancel₀ _ hp.ne']
  exact correction_position hk ht he

theorem economy_scaled_bound (hh : ∀ᶠ k in atTop, f k ≤ economy k) :
    IsBoundedUnder (· ≤ ·) atTop (scaled f) := by
  apply (scaled_upper_limit (29 * √6 / 18)).isBoundedUnder_le.mono_le
  filter_upwards [hh, eventually_large, eventually_gt_atTop 0] with k he hk ht
  exact scaled_upper_step ht (economy_correction hk he)

/-- A lower bound on the upper envelope valid also for
resource-constrained prices under the economical budget. -/
theorem position_limsup (hl : ∀ᶠ k in atTop, premium k ≤ f k)
    (hh : ∀ᶠ k in atTop, f k ≤ economy k) :
    √98 / 6 ≤ limsup (scaled f) atTop := by
  have ht : Tendsto (fun k : ℕ => √√(k : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hx := (ht.const_div_atTop 130).const_sub (√98 / 6)
  rw [sub_zero] at hx
  apply le_limsup_of_le (economy_scaled_bound hh)
  intro a ha
  refine le_of_tendsto (hx.comp position_tends) ?_
  filter_upwards [position_lower hl, position_tends.eventually ha] with u hu hb
  exact hu.trans hb

/-- **The unrestricted fourth-root correction oscillates.**
The upper envelope is strictly above the lower one. -/
theorem premium_oscillation :
    liminf (scaled premium) atTop = √14 / 3 ∧
    √98 / 6 ≤ limsup (scaled premium) atTop ∧ limsup (scaled premium) atTop ≤ 29 * √6 / 18 :=
  ⟨premium_fourth_liminf, position_limsup (.of_forall fun _ => le_rfl)
    (eventually_large.mono fun _ hk => (Fits.economy hk).premium_le), premium_fourth_limsup⟩

theorem coefficients_differ : √14 / 3 < √98 / 6 := by
  have h : 2 * √14 < √98 := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 * √14),
      mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 14)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

theorem premium_fourth_no_limit (x : ℝ) : ¬ Tendsto (scaled premium) atTop (𝓝 x) := by
  intro ht
  obtain ⟨hl, hu, _⟩ := premium_oscillation
  rw [ht.liminf_eq] at hl
  rw [ht.limsup_eq, hl] at hu
  exact coefficients_differ.not_ge hu

end StabCode.Work
