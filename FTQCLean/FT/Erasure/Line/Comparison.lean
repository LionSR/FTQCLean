/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Erasure.Line.Approximation

/-!
# Comparing stabilized capacities at different spatial resolutions

A common coarse flag suffices in all columns. In particular, a code at
resolution d can be used at any fine resolution w with an explicit
comparison of the trigger probabilities. This gives almost monotonicity
along increasing widths at fixed normalized density.
-/

open Filter PatternLoss Real
open scoped Topology

namespace HazardLoss.Line

variable {w d ℓ : ℕ} {p u θ δ : ℝ}

/-- Exact comparison by a common coarse loss process. -/
theorem stabilizerRate_cells (hd : 0 < d) (hl : 0 < ℓ) (hlw : ℓ ≤ w)
    (hspan : w ≤ (d - 1) * ℓ + 1) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hpu : 1 - (1 - p) ^ ℓ ≤ u) (hu' : u ≤ 1) :
    stabilizerRate d u ≤ stabilizerRate w p := by
  have hw := hl.trans_le hlw
  have hu := (sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr hp') (sub_le_self _ hp))).trans hpu
  by_contra! h
  obtain ⟨R, hl', hr⟩ := exists_between h
  have hR := (stabilizerRate_bounds hw hp hp').1.trans hl'.le
  have hw' : ∀ᶠ _ : ℕ in atTop, 0 < w := Eventually.of_forall fun _ => hw
  have hsize := tendsto_const_div_atTop_nhds_zero_nat (w : ℝ)
  obtain ⟨W, hW⟩ := (Uniform.of_coarse hd hu hu' hR hr).sparse
    (w := fun _ => w) (p := fun _ => p) (R := R) hw' (fun _ => hp) (fun _ => hp') hsize
    (Eventually.of_forall fun _ => ⟨le_rfl, ℓ, hl, hlw, hspan, hpu⟩)
  exact hl'.not_ge ((stabilizer_limit hw hp hp').2.2 (hW.stabilizerAchievable
    (fun _ => faultWeight_nonneg (fun _ => hp) (fun _ => hp')) (fun _ => sum_faultWeight _)
    (tendsto_sqrt_atTop.comp (widths_tendsto (w := fun _ => w) hw' hsize))))

theorem rate_zero_of_coverage (hw : 0 < w) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (h : 1 ≤ (w + 1 : ℝ) * p) : stabilizerRate w p = 0 := by
  have h₁ := le_survivalBound hw hp hp' (stabilizer_limit hw hp hp').2.1.achievable
  have h₂ := h₁.trans (survivalBound_le w hp hp')
  rw [max_eq_right (sub_nonpos.mpr h), mul_zero] at h₂
  exact le_antisymm h₂ (stabilizerRate_bounds hw hp hp').1

/-- A change in normalized density costs at most twice its magnitude. -/
theorem stabilizerRate_dist (hw : 0 < w) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hu : 0 ≤ u) (hu' : u ≤ 1) :
    |stabilizerRate w p - stabilizerRate w u| ≤ 2 * |w * p - w * u| := by
  rcases le_total p u with h | h
  · obtain ⟨ha, hb⟩ := stabilizerRate_order hw hp h hu'
    rw [abs_of_nonneg (sub_nonneg.mpr ha), abs_of_nonpos (sub_nonpos.mpr
      (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg w)))]
    linarith only [hb]
  obtain ⟨ha, hb⟩ := stabilizerRate_order hw hu h hp'
  rw [abs_of_nonpos (sub_nonpos.mpr ha), abs_of_nonneg (sub_nonneg.mpr
    (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg w)))]
  linarith only [hb]

theorem rate_density (hw : 0 < w) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) :
    0 ≤ θ / w ∧ θ / w ≤ 1 ∧ (w : ℝ) * (θ / w) = θ := by
  have hw' : (1 : ℝ) ≤ w := by exact_mod_cast hw
  exact ⟨by positivity, (div_le_one (by positivity)).mpr (hθ'.trans hw'),
    mul_div_cancel₀ _ (by positivity)⟩

/-- At fixed density the rate at sufficiently large width is at least
the rate at any sufficiently fine reference width up to 4δ. -/
theorem rate_resolution (hd : 2 ≤ d) (hw : 0 < w) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (hδ : 0 < δ) (h₁ : 1 ≤ (d - 1 : ℝ) * δ) (h₂ : (d : ℝ) ≤ w * δ) :
    stabilizerRate d (θ / d) ≤ stabilizerRate w (θ / w) + 4 * δ := by
  have hd₀ : 0 < d := by omega
  obtain ⟨hp, hp', he⟩ := rate_density hw hθ hθ'
  obtain ⟨hx, hx', he'⟩ := rate_density hd₀ hθ hθ'
  obtain ⟨ℓ, hl, hlw, hs, hc⟩ := coarse_cell hd hw hp hp' (he.le.trans hθ') hδ h₁ h₂
  let u := 1 - (1 - θ / w) ^ ℓ
  have hu : u ≤ 1 := sub_le_self _ (pow_nonneg (sub_nonneg.mpr hp') _)
  rcases le_total u (θ / d) with h | h
  · exact (stabilizerRate_cells hd₀ hl hlw hs hp hp' h hx').trans
      (le_add_of_nonneg_right (by positivity))
  have hm := stabilizerRate_cells hd₀ hl hlw hs hp hp' (le_refl u) hu
  have hb := (stabilizerRate_order hd₀ hx h hu).2
  change d * u ≤ _ at hc
  linarith only [he, he', hb, hm, hc]

end HazardLoss.Line
