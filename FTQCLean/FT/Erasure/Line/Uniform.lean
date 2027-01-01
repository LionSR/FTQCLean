/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Erasure.Line.Lift

/-!
# Width-uniform sparse coding below stabilizer capacity

For fixed rate and gap, choose a single reference process among all
large widths with a trigger density close to the supremum compatible
with the rate. It serves all sufficiently large widths. Finitely many
remaining widths need only one reference each. A final rate grid gives
one set of resources for every width, trigger probability and rate.
-/

open Filter Finset Real PatternLoss

namespace HazardLoss.Line

variable {d w : ℕ} {x p R δ : ℝ}

/-- At fixed width the stabilizer rate lies in the unit interval. -/
theorem stabilizerRate_bounds (hw : 0 < w) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    0 ≤ stabilizerRate w p ∧ stabilizerRate w p ≤ 1 := by
  have h := (stabilizer_limit hw hp hp').1
  exact ⟨ge_of_tendsto h (Eventually.of_forall fun _ => score_nonneg _ _ _),
    le_of_tendsto h (Eventually.of_forall fun n => score_le n w hp hp')⟩

theorem density_of_stabilizerRate_pos (hw : 0 < w) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (h : 0 < stabilizerRate w p) : w * p ≤ 1 := by
  have hm := le_survivalBound hw hp hp' (stabilizer_limit hw hp hp').2.1.achievable
  have he := hm.trans (survivalBound_le w hp hp')
  by_contra! ht
  rw [max_eq_right (by linarith only [ht, hp] : 1 - (w + 1 : ℝ) * p ≤ 0)] at he
  linarith only [h, he]

/-- Rounding the cells costs at most δ in density for each of the two
scales, if d−1 ≥ 1/δ and w ≥ d/δ. -/
theorem coarse_cell (hd : 2 ≤ d) (hw : 0 < w) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hθ : w * p ≤ 1) (hδ : 0 < δ) (h₁ : 1 ≤ (d - 1 : ℝ) * δ) (h₂ : (d : ℝ) ≤ w * δ) :
    ∃ ℓ : ℕ, 0 < ℓ ∧ ℓ ≤ w ∧ w ≤ (d - 1) * ℓ + 1 ∧
      d * (1 - (1 - p) ^ ℓ) ≤ w * p + 2 * δ := by
  let k := (w - 1) / (d - 1)
  have hk : k ≤ w - 1 := Nat.div_le_self _ _
  have hspan : w - 1 < k * (d - 1) + (d - 1) := Nat.lt_div_mul_add (by omega)
  refine ⟨k + 1, Nat.succ_pos _, by omega, by rw [mul_comm, Nat.succ_mul]; omega, ?_⟩
  have hd' : (1 : ℝ) < d := by exact_mod_cast (show 1 < d by omega)
  have hm : (k : ℝ) * (d - 1 : ℝ) ≤ w := by
    rw [← Nat.cast_one (R := ℝ), ← Nat.cast_sub (by omega : 1 ≤ d)]
    exact_mod_cast (Nat.div_mul_le_self (w - 1) (d - 1)).trans (Nat.sub_le _ _)
  have hkp : (k : ℝ) * p ≤ δ := by
    apply le_of_mul_le_mul_left _ (sub_pos.mpr hd')
    linarith only [mul_le_mul_of_nonneg_right hm hp, hθ, h₁]
  have hdp : d * p ≤ δ := by
    linarith only [mul_le_mul_of_nonneg_right h₂ hp, mul_le_mul_of_nonneg_right hθ hδ.le]
  have hprob : 1 - (1 - p) ^ (k + 1) ≤ ((k : ℝ) + 1) * p := by
    have h := one_add_mul_le_pow (show -2 ≤ -p by linarith only [hp']) (k + 1)
    rw [Nat.cast_succ, ← sub_eq_add_neg] at h
    linarith only [h]
  linarith only [mul_le_mul_of_nonneg_left hprob (Nat.cast_nonneg d),
    mul_le_mul_of_nonneg_right hm hp, hkp, hdp]

namespace Uniform

/-- A reference with rate slack 9δ can tolerate a density increase of 3δ. -/
theorem of_reserve (hd : 0 < d) (hx : 0 ≤ x) (hx' : x ≤ 1) (hR : 0 ≤ R) (hδ : 0 < δ)
    (hs : R + 9 * δ ≤ stabilizerRate d x) :
    Uniform fun w p t => t ≤ R ∧
      ∃ ℓ : ℕ, 0 < ℓ ∧ ℓ ≤ w ∧ w ≤ (d - 1) * ℓ + 1 ∧
        d * (1 - (1 - p) ^ ℓ) ≤ d * x + 3 * δ := by
  let u := min 1 (x + 3 * δ / d)
  have hxu : x ≤ u := le_min hx' (le_add_of_nonneg_right (by positivity))
  have hu : u ≤ 1 := min_le_left _ _
  have hcost := (stabilizerRate_order hd hx hxu hu).2
  have hud : u - x ≤ 3 * δ / d := sub_le_iff_le_add'.mpr (min_le_right _ _)
  have hR' : R < stabilizerRate d u := by
    linarith only [hs, hcost, (le_div_iff₀ (by positivity)).mp hud, hδ]
  refine (of_coarse hd (hx.trans hxu) hu hR hR').subset ?_
  rintro w p t _ _ hp' ⟨ht, ℓ, hl, hlw, hspan, h⟩
  refine ⟨ht, ℓ, hl, hlw, hspan, le_min (sub_le_self _ (pow_nonneg (sub_nonneg.mpr hp') _)) ?_⟩
  rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
  linarith only [h]

/-- Among the eligible widths in A, take one sample within δ of the
largest trigger density. No maximizing process has to exist. -/
private theorem reference (A : ℕ → Prop) (hR : 0 ≤ R) (hδ : 0 < δ) :
    (∀ w p, 0 < w → 0 ≤ p → p ≤ 1 → A w → R + 9 * δ ≤ stabilizerRate w p → False) ∨
    ∃ d x, 0 < d ∧ A d ∧ 0 ≤ x ∧ x ≤ 1 ∧ R + 9 * δ ≤ stabilizerRate d x ∧
      ∀ w p, 0 < w → 0 ≤ p → p ≤ 1 → A w → R + 9 * δ ≤ stabilizerRate w p →
        w * p ≤ d * x + δ := by
  let B : Set ℝ := {t | ∃ d x, 0 < d ∧ A d ∧ 0 ≤ x ∧ x ≤ 1 ∧
    R + 9 * δ ≤ stabilizerRate d x ∧ (d : ℝ) * x = t}
  by_cases hB : B.Nonempty
  · have hb : BddAbove B := by
      refine ⟨1, ?_⟩
      rintro _ ⟨d, x, hd, _, hx, hx', hs, rfl⟩
      exact density_of_stabilizerRate_pos hd hx hx' (by linarith only [hs, hR, hδ])
    obtain ⟨_, ⟨d, x, hd, ha, hx, hx', hs, rfl⟩, ht⟩ :=
      exists_lt_of_lt_csSup hB (sub_lt_self (sSup B) hδ)
    refine Or.inr ⟨d, x, hd, ha, hx, hx', hs, ?_⟩
    intro w p hw hp hp' haw hw'
    refine (le_csSup hb (show (w : ℝ) * p ∈ B from ⟨w, p, hw, haw, hp, hp', hw', rfl⟩)).trans ?_
    linarith only [ht]
  exact Or.inl fun w p hw hp hp' ha hs => hB ⟨_, w, p, hw, ha, hp, hp', hs, rfl⟩

private theorem at_width (i : ℕ) (hR : 0 ≤ R) (hδ : 0 < δ) :
    Uniform fun w p t => w = i ∧ t ≤ R ∧ R + 9 * δ ≤ stabilizerRate w p := by
  rcases reference (fun w => w = i) hR hδ with h | ⟨d, x, hd, rfl, hx, hx', hs, hsup⟩
  · exact ⟨0, 0, 1, zero_lt_one, fun _ w p _ hw hp hp' _ h' =>
      (h w p hw hp hp' h'.1 h'.2.2).elim⟩
  refine (of_reserve hd hx hx' hR hδ hs).subset ?_
  rintro w p t hw hp hp' ⟨rfl, ht, h⟩
  refine ⟨ht, 1, by decide, hw, by omega, ?_⟩
  rw [pow_one, sub_sub_cancel]
  linarith only [hδ, hsup w p hw hp hp' rfl h]

private theorem large_widths (hR : 0 ≤ R) (hδ : 0 < δ) :
    ∃ M : ℕ, Uniform fun w p t => M ≤ w ∧ t ≤ R ∧ R + 9 * δ ≤ stabilizerRate w p := by
  obtain ⟨D, hD⟩ := exists_nat_gt (1 / δ + 1)
  have hdens {d : ℕ} (hd : D ≤ d) : 2 ≤ d ∧ 1 ≤ (d - 1 : ℝ) * δ := by
    have hd' := hD.trans_le (Nat.cast_le.mpr hd)
    have h₁ : (1 : ℝ) < d := by linarith only [hd', show 0 < 1 / δ by positivity]
    exact ⟨by exact_mod_cast h₁, (div_le_iff₀ hδ).mp (by linarith only [hd'])⟩
  rcases reference (fun w => D ≤ w) hR hδ with h | ⟨d, x, hd, hD', hx, hx', hs, hsup⟩
  · exact ⟨D, 0, 0, 1, zero_lt_one, fun _ w p _ hw hp hp' _ h' =>
      (h w p hw hp hp' h'.1 h'.2.2).elim⟩
  obtain ⟨M, hM⟩ := exists_nat_gt ((d : ℝ) / δ)
  refine ⟨max D M, (of_reserve hd hx hx' hR hδ hs).subset ?_⟩
  rintro w p t hw hp hp' ⟨hm, ht, h⟩
  obtain ⟨hd₂, hδd⟩ := hdens hD'
  have hδw := (div_le_iff₀ hδ).mp (hM.le.trans (Nat.cast_le.mpr (max_le_iff.mp hm).2))
  have hθ := density_of_stabilizerRate_pos hw hp hp' (by linarith only [h, hR, hδ])
  obtain ⟨ℓ, hl, hlw, hspan, he⟩ := coarse_cell hd₂ hw hp hp' hθ hδ hδd hδw
  exact ⟨ht, ℓ, hl, hlw, hspan, by
    linarith only [he, hsup w p hw hp hp' (max_le_iff.mp hm).1 h]⟩

theorem at_rate (hR : 0 ≤ R) (hδ : 0 < δ) :
    Uniform fun w p t => t ≤ R ∧ R + 9 * δ ≤ stabilizerRate w p := by
  obtain ⟨M, hM⟩ := large_widths hR hδ
  have hf := finite (N := M) (fun i _ => at_width i hR hδ)
  refine (hf.union hM).subset ?_
  intro w p t _ _ _ h
  exact (lt_or_ge w M).elim (fun hw => Or.inl ⟨w, hw, rfl, h⟩) fun hw => Or.inr ⟨hw, h⟩

/-- **Uniform sparse approximation.** Once the gap is fixed, the two
check bounds, the length threshold in pulse widths, and the distance
and reliability constant work simultaneously for every line process. -/
theorem below (hδ : 0 < δ) :
    Uniform fun w p t => 0 ≤ t ∧ t + δ ≤ stabilizerRate w p := by
  let a := δ / 10
  have ha : 0 < a := by unfold a; positivity
  have hf := finite (N := ⌈1 / a⌉₊ + 1)
    (fun i _ => at_rate (R := i * a) (by positivity) ha)
  refine hf.subset ?_
  rintro w p t hw hp hp' ⟨ht, hs⟩
  have ht' : t ≤ 1 := by linarith only [hs, hδ, (stabilizerRate_bounds hw hp hp').2]
  have hi : ⌈t / a⌉₊ ≤ ⌈1 / a⌉₊ := Nat.ceil_mono (div_le_div_of_nonneg_right ht' ha.le)
  refine ⟨⌈t / a⌉₊, Nat.lt_succ_of_le hi, (div_le_iff₀ ha).mp (Nat.le_ceil _), ?_⟩
  have hk := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (div_nonneg ht ha.le)) ha
  rw [add_mul, div_mul_cancel₀ _ ha.ne', one_mul] at hk
  linarith only [hk, hs, show δ = 10 * a by unfold a; ring]

end Uniform
end HazardLoss.Line
