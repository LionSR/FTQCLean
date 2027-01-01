/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.TripartiteLatin.Premium.FastRates

/-!
# All limiting prices for a fixed saving in depth

For any fixed `m ≥ 0` the normalized correction visits the
whole interval from `√(98+42m)/3` to `√(224+42m)/3` in the
limit. The position `α` in the square interval gives an
explicit sequence realizing each coefficient.
-/

open Filter Real Topology StabCode.Work

namespace Symp.Checks.TripartiteLatin.FastWindow

variable {f : ℕ → ℕ} {m : ℕ}

private noncomputable def factor (f : ℕ → ℕ) (m k : ℕ) :=
  correction k (f k) / √(fastDemand k m : ℝ) * √((k.sqrt : ℝ) / √(k : ℝ))

private theorem factor_limit (h : ∀ᶠ k in atTop, FastWindow k m (f k)) :
    Tendsto (factor f m) atTop (𝓝 (1 / 3)) := by
  have hm : Tendsto (fun k : ℕ => (m : ℝ) / k.sqrt) atTop (𝓝 0) :=
    (tendsto_natCast_atTop_atTop.comp root_tends).const_div_atTop _
  have ht := (price (m := fun _ => m) h hm).mul floor_ratio.sqrt
  rw [Real.sqrt_one, mul_one] at ht
  exact ht

private theorem factor_eq {k : ℕ} (hk : 0 < k.sqrt) :
    scaled f k = factor f m k * √((fastDemand k m : ℝ) / k.sqrt) := by
  have hd : 0 < fastDemand k m :=
    (Nat.mul_pos (by omega : 0 < 98 + 42 * m) hk).trans_le (fastDemand_bounds _ _).1
  unfold scaled factor
  rw [Real.sqrt_div (by positivity), Real.sqrt_div (by positivity)]
  field_simp

private theorem bounds (h : ∀ᶠ k in atTop, FastWindow k m (f k)) :
    ∀ᶠ k in atTop, factor f m k * √(98 + 42 * (m : ℝ)) ≤ scaled f k ∧
      scaled f k ≤ factor f m k * √(224 + 42 * (m : ℝ)) := by
  filter_upwards [root_tends.eventually (eventually_gt_atTop 0),
    (factor_limit h).eventually_const_lt (by norm_num : (0 : ℝ) < 1 / 3)] with k hk hp
  rw [factor_eq (m := m) hk]
  have hx : 0 < (k.sqrt : ℝ) := by positivity
  constructor
  · apply mul_le_mul_of_nonneg_left _ hp.le
    apply Real.sqrt_le_sqrt
    rw [le_div_iff₀ hx]
    exact_mod_cast (fastDemand_bounds k m).1
  apply mul_le_mul_of_nonneg_left _ hp.le
  apply Real.sqrt_le_sqrt
  rw [div_le_iff₀ hx]
  exact_mod_cast (fastDemand_bounds k m).2

private theorem positions (α : ℝ) :
    Tendsto (fun t : ℕ => t ^ 2 + ⌊α * t⌋₊) atTop atTop :=
  tendsto_atTop_mono (f := id) (fun t => (Nat.le_self_pow (by decide : 2 ≠ 0) t).trans
    (Nat.le_add_right _ _)) tendsto_id

private theorem position_root {α : ℝ} (ha : α ≤ 2) (t : ℕ) :
    (t ^ 2 + ⌊α * t⌋₊).sqrt = t := by
  have he : ⌊α * t⌋₊ ≤ 2 * t := by
    rw [← Nat.floor_natCast (R := ℝ) (2 * t)]
    apply Nat.floor_mono
    push_cast
    exact mul_le_mul_of_nonneg_right ha (by positivity)
  have hl : t ≤ (t ^ 2 + ⌊α * t⌋₊).sqrt := Nat.le_sqrt'.mpr (Nat.le_add_right _ _)
  have hu : (t ^ 2 + ⌊α * t⌋₊).sqrt < t + 1 := Nat.sqrt_lt'.mpr (by nlinarith)
  omega

private theorem floor_limit {α : ℝ} (ha : 0 ≤ α) :
    Tendsto (fun t : ℕ => (⌊α * t⌋₊ : ℝ) / t) atTop (𝓝 α) := by
  have ht : Tendsto (fun t : ℕ => (t : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hl := (ht.const_div_atTop 1).const_sub α
  rw [sub_zero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with t hp
    have hx : 0 < (t : ℝ) := by positivity
    rw [le_div_iff₀ hx, sub_mul, div_mul_cancel₀ _ hx.ne']
    linarith only [Nat.lt_floor_add_one (α * t)]
  filter_upwards [eventually_gt_atTop 0] with t hp
  exact (div_le_iff₀ (by positivity)).mpr (Nat.floor_le (by positivity))

/-- Dependence on the relative position between consecutive squares. -/
theorem at_position (h : ∀ᶠ k in atTop, FastWindow k m (f k)) {α : ℝ}
    (ha : 0 ≤ α) (hb : α ≤ 2) :
    Tendsto (fun t : ℕ => scaled f (t ^ 2 + ⌊α * t⌋₊)) atTop
      (𝓝 (√(98 + 42 * (m : ℝ) + 63 * α) / 3)) := by
  have hh := (((floor_limit ha).const_mul 63).const_add (98 + 42 * (m : ℝ))).sqrt
  have hx := ((factor_limit h).comp (positions α)).mul hh
  rw [one_div, inv_mul_eq_div] at hx
  apply hx.congr'
  filter_upwards [eventually_gt_atTop 0] with t ht
  have hu : 0 < (t ^ 2 + ⌊α * t⌋₊).sqrt := by rwa [position_root hb]
  rw [factor_eq (m := m) hu, Function.comp_apply, fastDemand, position_root hb,
    Nat.add_sub_cancel_left]
  congr 2
  push_cast
  field_simp
  ring

private theorem attained (h : ∀ᶠ k in atTop, FastWindow k m (f k)) {x : ℝ}
    (hl : √(98 + 42 * (m : ℝ)) / 3 ≤ x) (hu : x ≤ √(224 + 42 * (m : ℝ)) / 3) :
    MapClusterPt x atTop (scaled f) := by
  let α := ((3 * x) ^ 2 - (98 + 42 * (m : ℝ))) / 63
  have hp : 0 ≤ 3 * x := by linarith only [hl, Real.sqrt_nonneg (98 + 42 * (m : ℝ))]
  have ha : 0 ≤ α := by
    have := (Real.sqrt_le_iff.mp (show √(98 + 42 * (m : ℝ)) ≤ 3 * x by linarith)).2
    unfold α
    linarith
  have hb : α ≤ 2 := by
    have := (Real.le_sqrt hp (by positivity : 0 ≤ 224 + 42 * (m : ℝ))).mp (by linarith)
    unfold α
    linarith
  have he : 98 + 42 * (m : ℝ) + 63 * α = (3 * x) ^ 2 := by unfold α; ring
  have ht := at_position h ha hb
  rw [he, Real.sqrt_sq hp, mul_div_cancel_left₀ _ (by norm_num : (3 : ℝ) ≠ 0)] at ht
  exact MapClusterPt.of_comp (positions α) ht.mapClusterPt

private theorem bounded (h : ∀ᶠ k in atTop, FastWindow k m (f k)) :
    IsBoundedUnder (· ≥ ·) atTop (scaled f) ∧ IsBoundedUnder (· ≤ ·) atTop (scaled f) := by
  have hl := ((factor_limit h).mul_const √(98 + 42 * (m : ℝ))).isBoundedUnder_ge
  have hu := ((factor_limit h).mul_const √(224 + 42 * (m : ℝ))).isBoundedUnder_le
  exact ⟨hl.mono_ge ((bounds h).mono fun _ => And.left),
    hu.mono_le ((bounds h).mono fun _ => And.right)⟩

theorem oscillation (h : ∀ᶠ k in atTop, FastWindow k m (f k)) :
    liminf (scaled f) atTop = √(98 + 42 * (m : ℝ)) / 3 ∧
    limsup (scaled f) atTop = √(224 + 42 * (m : ℝ)) / 3 := by
  have hl := (factor_limit h).mul_const √(98 + 42 * (m : ℝ))
  have hu := (factor_limit h).mul_const √(224 + 42 * (m : ℝ))
  rw [one_div, inv_mul_eq_div] at hl hu
  have hb : √(98 + 42 * (m : ℝ)) / 3 ≤ √(224 + 42 * (m : ℝ)) / 3 := by
    gcongr
    norm_num
  obtain ⟨ll, uu⟩ := bounded h
  refine ⟨le_antisymm ((attained h le_rfl hb).liminf_le ll) ?_,
    le_antisymm ?_ ((attained h hb le_rfl).le_limsup uu)⟩
  · exact hl.liminf_eq.symm.le.trans (liminf_le_liminf ((bounds h).mono fun _ => And.left)
      hl.isBoundedUnder_ge uu.isCoboundedUnder_ge)
  exact (limsup_le_limsup ((bounds h).mono fun _ => And.right)
    ll.isCoboundedUnder_le hu.isBoundedUnder_le).trans hu.limsup_eq.le

/-- No gaps between the limiting coefficients. -/
theorem spectrum (h : ∀ᶠ k in atTop, FastWindow k m (f k)) (x : ℝ) :
    MapClusterPt x atTop (scaled f) ↔
      √(98 + 42 * (m : ℝ)) / 3 ≤ x ∧ x ≤ √(224 + 42 * (m : ℝ)) / 3 := by
  obtain ⟨hl, hu⟩ := oscillation h
  obtain ⟨ll, uu⟩ := bounded h
  exact ⟨fun hx => ⟨hl.ge.trans (hx.liminf_le ll), (hx.le_limsup uu).trans hu.le⟩,
    fun hx => attained h hx.1 hx.2⟩

end Symp.Checks.TripartiteLatin.FastWindow
