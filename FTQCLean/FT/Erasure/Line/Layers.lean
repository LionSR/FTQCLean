/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Erasure.Pattern.SurvivorProfile
import FTQCLean.FT.Erasure.Line.Capacity
import FTQCLean.FT.Erasure.Line.Critical

/-!
# Two independent layers on a line

Between the pairing and covering thresholds, realize each trigger
as the union of two independent triggers. Both layers can be paired
disjointly, even though for sufficiently long arrays the combined
process cannot. Their sitewise survivor bounds multiply.
-/

open Finset PatternLoss

namespace HazardLoss.Line

variable {n w : ℕ} {p u v : ℝ}

private theorem paired_profile (n : ℕ) (hw : 0 < w) (hp : 0 ≤ p) (ha : 2 * w * p ≤ 1) :
    SurvivorProfile (lost (window n w)) (faultWeight (fun _ => p))
      (fun i => 1 - 2 * rate (window n w) (fun _ => p) i) := by
  obtain ⟨Q, _⟩ := paired n hw hp ha
  have he : siteRate (lost (window n w)) (faultWeight (fun _ => p)) =
      rate (window n w) (fun _ => p) := funext (loss_prob _ _)
  rw [← he]
  exact SurvivorProfile.of_pairing Q (sum_faultWeight _)

private theorem site_interval (hp : 0 ≤ p) (hp' : p ≤ 1) (i : Fin n) :
    2 * (1 - p) ^ w - 1 ≤ 1 - 2 * rate (window n w) (fun _ => p) i ∧
    1 - 2 * rate (window n w) (fun _ => p) i ≤ 1 := by
  rw [rate_uniform _ p rfl]
  have h := pow_le_pow_of_le_one (sub_nonneg.2 hp') (sub_le_self _ hp) (card_incident (w := w) i)
  have h' : (1 - p) ^ #(incident (window n w) i) ≤ 1 :=
    pow_le_one₀ (sub_nonneg.2 hp') (sub_le_self _ hp)
  constructor <;> linarith

/-- **Two-layer bound.** Superimpose any two layers in the pairing
regime. The finite correction is still at most two boundary strips. -/
theorem commonBound_layers (n : ℕ) (hw : 0 < w) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (ha : 2 * w * u ≤ 1) (hb : 2 * w * v ≤ 1) :
    CommonBound (lost (window n w)) (faultWeight (fun _ => 1 - (1 - u) * (1 - v)))
      (2 * ((w - 1 : ℕ) : ℝ) + ((2 * (1 - u) ^ w - 1) * (2 * (1 - v) ^ w - 1)) * n) := by
  have h := profile_union _ (paired_profile n hw hu ha) (paired_profile n hw hv hb)
  refine h.commonBound.mono ?_
  have hu' := (rates hw hu ha).lt.le
  have hv' := (rates hw hv hb).lt.le
  let r (p : ℝ) := rate (window n w) (fun _ => p)
  have he (i : Fin n) :
      (1 - 2 * r u i) * (1 - 2 * r v i) ≤
        (2 * (1 - u) ^ w - 1) * (2 * (1 - v) ^ w - 1) +
          2 * (1 - (1 - u) ^ w - r u i) + 2 * (1 - (1 - v) ^ w - r v i) := by
    obtain ⟨hx, hx'⟩ := site_interval (w := w) hu hu' i
    obtain ⟨hy, hy'⟩ := site_interval (w := w) hv hv' i
    unfold r
    linarith only [mul_le_of_le_one_right (sub_nonneg.2 hx) hy',
      mul_le_of_le_one_right (sub_nonneg.2 hy) (hx.trans hx')]
  have hs := sum_le_sum (s := univ) fun i _ => he i
  simp only [r, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul] at hs
  have hh := mul_le_mul_of_nonneg_left (add_le_add ha hb)
    (sub_nonneg.2 (show 1 ≤ (w : ℝ) by exact_mod_cast hw))
  rw [Nat.cast_sub hw, Nat.cast_one]
  linarith only [hs, hh, (boundary n w hu hu').1, (boundary n w hv hv').1]

/-- Upper bound in logical-site units per site. In the intermediate
regime the first layer is at the pairing threshold. The second layer
supplies exactly the remaining triggers. Take the best of this layer
bound, the survival comparison and the near-critical renewal bound. -/
noncomputable def ceiling (w : ℕ) (p : ℝ) : ℝ :=
  if 2 * w * p ≤ 1 then 2 * (1 - p) ^ w - 1
  else if 1 ≤ (w + 1 : ℝ) * p then 0
  else
    let u := 1 / (2 * w : ℝ)
    let v := (p - u) / (1 - u)
    min (min ((2 * (1 - u) ^ w - 1) * (2 * (1 - v) ^ w - 1)) (survivalBound w p))
      (criticalBound w p)

private theorem factor_nonneg (hw : 0 < w) (hp : 0 ≤ p) (ha : 2 * w * p ≤ 1) :
    0 ≤ 2 * (1 - p) ^ w - 1 := by
  have h := one_add_mul_le_pow (show -2 ≤ -p by linarith [(rates hw hp ha).lt]) w
  rw [← sub_eq_add_neg] at h
  linarith

/-- The bulk bound with at most two end strips of finite overhead. -/
theorem ceiling_spec (hw : 0 < w) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    0 ≤ ceiling w p ∧ ∀ n, CommonBound (lost (window n w)) (faultWeight (fun _ => p))
      (2 * ((w - 1 : ℕ) : ℝ) + ceiling w p * n) := by
  unfold ceiling
  by_cases ha : 2 * w * p ≤ 1
  · simp only [ha, ↓reduceIte]
    refine ⟨factor_nonneg hw hp ha, fun n => ?_⟩
    have h := commonBound_layers n hw hp (le_refl 0) ha (by simp)
    norm_num at h
    exact h
  simp only [ha, ↓reduceIte]
  by_cases hb : 1 ≤ (w + 1 : ℝ) * p
  · simp only [hb, ↓reduceIte, zero_mul, add_zero]
    exact ⟨le_rfl, fun n => commonBound n hw hp' hb⟩
  simp only [hb, ↓reduceIte]
  let u := 1 / (2 * w : ℝ)
  let v := (p - u) / (1 - u)
  have hu : 0 ≤ u := by unfold u; positivity
  have hu₁ : 2 * w * u = 1 := mul_div_cancel₀ _ (by positivity)
  have hu₂ : 0 < 1 - u := by linarith only [(rates hw hu hu₁.le).lt]
  have hu₃ : u ≤ p := le_of_not_gt fun h => ha
    ((mul_le_mul_of_nonneg_left h.le (by positivity : 0 ≤ 2 * (w : ℝ))).trans_eq hu₁)
  have hv := div_nonneg (sub_nonneg.2 hu₃) hu₂.le
  have hv₁ : 2 * w * v ≤ 1 := by
    unfold v
    rw [← mul_div_assoc, div_le_iff₀ hu₂]
    linarith only [hu₁, hu₃, hp, lt_of_not_ge hb]
  have he : 1 - (1 - u) * (1 - v) = p := by
    unfold v
    field_simp
    ring
  have hw₂ : 2 ≤ w := by
    by_contra! he
    rw [show w = 1 by omega, Nat.cast_one] at ha hb
    linarith
  refine ⟨le_min (le_min (mul_nonneg (factor_nonneg hw hu hu₁.le)
    (factor_nonneg hw hv hv₁)) (survivalBound_nonneg _ _)) (criticalBound_nonneg _ _),
    fun n => ?_⟩
  have h := commonBound_layers n hw hu hv hu₁.le hv₁
  rw [he] at h
  rw [min_def]
  split
  · rw [min_def]
    split
    · exact h
    exact commonBound_survival n hw hp hp'
  exact commonBound_critical n hw₂ hp hp'

/-- At width two and p = 7/25 the two-layer term beats both the
pairing threshold value 1/8 and the covering comparison. -/
theorem ceiling_example : ceiling 2 (7 / 25) = 527 / 5000 ∧
    ceiling 2 (7 / 25) < min (1 / 8) (survivalBound 2 (7 / 25)) := by
  have he : 527 / 5000 ≤ criticalBound 2 (7 / 25) := by
    have hs : Real.sqrt (4 / 25) = 2 / 5 := by
      rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)]
      norm_num
    norm_num [criticalBound, hs, Renewal.tail, max_def]
    linarith only [Real.add_one_le_exp (-(5 / 48))]
  norm_num [ceiling, survivalBound, max_def, min_eq_left he]

end HazardLoss.Line
