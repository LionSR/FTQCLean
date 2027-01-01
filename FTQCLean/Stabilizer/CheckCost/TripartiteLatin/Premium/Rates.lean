/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.TripartiteLatin.Panels.Budget
import FTQCLean.Stabilizer.CheckCost.TripartiteLatin.Premium.Envelope

/-!
# Uniform upper bounds on the normalized fourth-root term

The constants for the two check budgets are `37√30/45` and
`29√6/18`. The remaining eighth-root term comes from the two
small corrections on the same alphabet.
-/

open Filter Real Topology StabCode.Work

namespace Symp.Checks.TripartiteLatin

theorem eventually_large : ∀ᶠ k : ℕ in atTop, 65536 ≤ k.sqrt :=
  (eventually_ge_atTop (65536 * 65536)).mono fun _ => Nat.le_sqrt.mpr

variable {k b e : ℕ}

private theorem root_step {x y : ℝ} (hy : 0 ≤ y) (h : x ≤ y + 1) :
    √x ≤ √y + 1 :=
  (Real.sqrt_le_iff.mpr ⟨by positivity, by
    nlinarith only [Real.sq_sqrt hy, h, Real.sqrt_nonneg y]⟩)

private theorem estimate {a : ℝ} (ha : 0 ≤ a) (hu : a ≤ 5)
    (hb : b ≤ k.sqrt + 1) (hp : e ≤ price k b)
    (ht : ((tariff k b - 1 : ℕ) : ℝ) ^ 2 ≤ 9 * a ^ 2 * (b : ℝ)) :
    correction k e ≤ a * √√(k : ℝ) + 24 * √√√(k : ℝ) + 166 := by
  have hl : 3 * (e : ℝ) ≤ 23 * (b : ℝ) + ((tariff k b - 1 : ℕ) : ℝ) +
      72 * (b.sqrt.sqrt : ℝ) + 388 := by
    exact_mod_cast (show 3 * e ≤ 23 * b + (tariff k b - 1) + 72 * b.sqrt.sqrt + 388 by
      unfold price at hp
      omega)
  have hv : (b : ℝ) ≤ √(k : ℝ) + 1 :=
    (show (b : ℝ) ≤ (k.sqrt : ℝ) + 1 by exact_mod_cast hb).trans
      (by linarith only [Real.nat_sqrt_le_real_sqrt (a := k)])
  have hx := root_step (by positivity) hv
  have hy := root_step (by positivity) hx
  have hw := (Real.nat_sqrt_le_real_sqrt (a := b.sqrt)).trans
    (Real.sqrt_le_sqrt (Real.nat_sqrt_le_real_sqrt (a := b)))
  have hf : ((tariff k b - 1 : ℕ) : ℝ) ≤ 3 * a * √(b : ℝ) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    nlinarith only [ht]
  unfold correction
  linarith only [hl, hv, hy, hw, hf, hu, mul_le_mul_of_nonneg_left hx ha]

theorem tight_correction (hk : 65536 ≤ k.sqrt) (he : e ≤ tight k) :
    correction k e ≤ 37 * √30 / 45 * √√(k : ℝ) + 24 * √√√(k : ℝ) + 166 := by
  apply estimate (by positivity) _ (Nat.le_succ k.sqrt) he
  · have h : 15 * ((tariff k k.sqrt - 1 : ℕ) : ℝ) ^ 2 ≤ 2738 * (k.sqrt : ℝ) :=
      by exact_mod_cast (exact_range hk).tariff_sq.1
    rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 30)]
    linarith only [h]
  have h : √30 ≤ 6 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  linarith

theorem economy_correction (hk : 65536 ≤ k.sqrt) (he : e ≤ economy k) :
    correction k e ≤ 29 * √6 / 18 * √√(k : ℝ) + 24 * √√√(k : ℝ) + 166 := by
  apply estimate (by positivity) _ (width_bound k).2 he
  · obtain ⟨r, hq⟩ := economy_range hk
    have h : 6 * ((tariff k (width k) - 1 : ℕ) : ℝ) ^ 2 ≤ 841 * (width k : ℝ) :=
      by exact_mod_cast r.tariff_sq.2 hq
    rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)]
    linarith only [h]
  have h : √6 ≤ 3 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  linarith

end Symp.Checks.TripartiteLatin

open Symp.Checks.TripartiteLatin

namespace StabCode.Work

variable {f : ℕ → ℕ} {a : ℝ}

theorem scaled_upper_limit (a : ℝ) (u : ℝ := 24) (v : ℝ := 166) :
    Tendsto (fun k : ℕ => a + u / √√√(k : ℝ) + v / √√(k : ℝ)) atTop (𝓝 a) := by
  have ht : Tendsto (fun k : ℕ => √√(k : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hu : Tendsto (fun k : ℕ => √√√(k : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp ht
  simpa using ((hu.const_div_atTop u).const_add a).add (ht.const_div_atTop v)

theorem scaled_upper_step {u v : ℝ} {k : ℕ} (ht : 0 < k)
    (hk : correction k (f k) ≤ a * √√(k : ℝ) + u * √√√(k : ℝ) + v) :
    scaled f k ≤ a + u / √√√(k : ℝ) + v / √√(k : ℝ) := by
  have hv : 0 < √√(k : ℝ) := by positivity
  have hu : 0 < √√√(k : ℝ) := by positivity
  rw [scaled, div_le_iff₀ hv, add_mul, div_mul_cancel₀ _ hv.ne', add_mul]
  have hx : u / √√√(k : ℝ) * √√(k : ℝ) = u * √√√(k : ℝ) := by
    conv_lhs => rhs; rw [← Real.sq_sqrt hv.le, sq]
    rw [← mul_assoc, div_mul_cancel₀ _ hu.ne']
  rwa [hx]

theorem scaled_limsup (hl : ∀ᶠ k in atTop, premium k ≤ f k)
    (hh : ∀ᶠ k in atTop, correction k (f k) ≤ a * √√(k : ℝ) + 24 * √√√(k : ℝ) + 166) :
    limsup (scaled f) atTop ≤ a := by
  have hb : ∀ᶠ k in atTop, (-181 : ℝ) ≤ scaled f k := by
    filter_upwards [hl, eventually_ge_atTop 1] with k hk ht
    have hu : (1 : ℝ) ≤ k := by exact_mod_cast ht
    have hp : 1 ≤ √√(k : ℝ) := Real.one_le_sqrt.mpr (Real.one_le_sqrt.mpr hu)
    rw [scaled, le_div_iff₀ (by linarith only [hp] : 0 < √√(k : ℝ))]
    linarith only [hp, correction_lower hk, show 0 ≤ √14 / 3 * √√(k : ℝ) by positivity]
  have hs : ∀ᶠ k in atTop, scaled f k ≤ a + 24 / √√√(k : ℝ) + 166 / √√(k : ℝ) := by
    filter_upwards [hh, eventually_gt_atTop 0] with k hk ht
    exact scaled_upper_step ht hk
  exact (limsup_le_limsup hs (isCoboundedUnder_le_of_eventually_le atTop hb)
    (scaled_upper_limit a).isBoundedUnder_le).trans (scaled_upper_limit a).limsup_eq.le

/-- **Worst-case upper coefficient over all lengths.**
The same bound will hold with the three resource caps. -/
theorem premium_fourth_limsup :
    limsup (scaled premium) atTop ≤ 29 * √6 / 18 :=
  scaled_limsup (Eventually.of_forall fun _ => le_rfl)
    (eventually_large.mono fun _ hk => economy_correction hk (Fits.economy hk).premium_le)

end StabCode.Work
