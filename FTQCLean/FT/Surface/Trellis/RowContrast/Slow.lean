/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Trellis.RowContrast.VanishingGap

/-!
# Any fixed fractional shortfall forces vanishing advantage

When w times the binary channel exponent is at most a fixed
fraction below log d, the log(w+1) term cannot absorb that gap.
The resulting limit allows the horizon to grow without bound.
-/

open Finset

namespace SurfaceComputation.ToggleLaw

variable {p : ℝ} {w : ℕ}

open Filter
open scoped Topology

private theorem absorb {a δ u : ℝ} (ha : 0 < a) (hd : 0 < δ) (hu : 0 ≤ u)
    (h : w * a ≤ (1 - δ) * u) :
    Real.log (w + 1) ≤ Real.log (2 / (a * δ) + 1) + δ / 2 * u := by
  let z := δ / 2 * u
  have v : 0 ≤ z := by unfold z; positivity
  have t : (w : ℝ) ≤ 2 / (a * δ) * z := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    unfold z
    nlinarith only [mul_le_mul_of_nonneg_right h hd.le, mul_nonneg (sq_nonneg δ) hu]
  have e : (w + 1 : ℝ) ≤ (2 / (a * δ) + 1) * Real.exp z := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp z) (by positivity))
    linarith only [t, v, show 0 ≤ 2 / (a * δ) by positivity]
  rw [← Real.log_exp (δ / 2 * u), ← Real.log_mul (by positivity) (by positivity)]
  exact Real.log_le_log (by positivity) e

theorem slow (hp : 0 < p) (hu : p < 1 / 2) (width : ℕ → ℕ) {δ : ℝ} (hd : 0 < δ)
    (h : ∀ᶠ m in atTop, (width m : ℝ) * (-Real.log (coefficient p)) ≤
      (1 - δ) * Real.log (m + 1 : ℝ)) :
    Tendsto (fun m => contrast p (Fin (width m)) ^ (m + 1)) atTop (𝓝 0) := by
  have a := coefficient_range hp hu
  have pos := neg_pos.mpr (Real.log_neg a.1 a.2)
  have grow : Tendsto (fun m : ℕ => Real.log (m + 1 : ℝ)) atTop atTop := by
    have g : Tendsto (fun m : ℕ => ((m + 1 : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
    exact Real.tendsto_log_atTop.comp (by simpa using g)
  apply margin_limit hp hu
  rw [tendsto_atTop]
  intro b
  have q := (grow.const_mul_atTop (half_pos hd)).eventually
    (eventually_ge_atTop (b + Real.log (2 / (-Real.log (coefficient p) * δ) + 1)))
  refine (h.and q).mono fun m e => ?_
  have r := absorb pos hd (Real.log_nonneg (by simp)) e.1
  unfold margin
  linarith only [e.1, e.2, r]

end SurfaceComputation.ToggleLaw
