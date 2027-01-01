/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.TripartiteLatin.Premium.LastThird

/-!
# Oscillation of the normalized premium under a tight cap

At square payloads the coefficient is `√56/3`. Immediately
before the next square it tends to `√182/3`. In particular
the normalized price cannot converge.
-/

open Filter Real Topology StabCode.Work

namespace Symp.Checks.TripartiteLatin.Window

variable {f : ℕ → ℕ}

private theorem lower_limit (a : ℝ) :
    Tendsto (fun k : ℕ => a - 30 / √√(k : ℝ)) atTop (𝓝 a) := by
  have ht : Tendsto (fun k : ℕ => √√(k : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  simpa using (ht.const_div_atTop 30).const_sub a

private theorem scale_bound {k a : ℕ} (h : Window k (f k)) (hk : 0 < k)
    (ha : a ≤ 182) (hl : a * k.sqrt ≤ capDemand k 1) :
    √(a : ℝ) / 3 - 30 / √√(k : ℝ) ≤ scaled f k := by
  have hp : 0 < √√(k : ℝ) := by positivity
  rw [scaled, le_div_iff₀ hp, sub_mul, div_mul_cancel₀ _ hp.ne']
  exact h.factor_lower ha hl

private theorem lower_all (h : ∀ᶠ k in atTop, Window k (f k)) :
    ∀ᶠ k : ℕ in atTop, √56 / 3 - 30 / √√(k : ℝ) ≤ scaled f k := by
  filter_upwards [h, eventually_gt_atTop 0] with k hh hk
  have hu : 56 * k.sqrt ≤ capDemand k 1 := by unfold capDemand; norm_num
  simpa using hh.scale_bound (f := f) hk (by decide) hu

private theorem square_upper {t : ℕ} (h : Window (t ^ 2) (f (t ^ 2))) (ht : 0 < t) :
    scaled f (t ^ 2) ≤ √56 / 3 + 24 / √√√((t ^ 2 : ℕ) : ℝ) + 166 / √√((t ^ 2 : ℕ) : ℝ) := by
  apply scaled_upper_step (by positivity)
  have hs : (t ^ 2).sqrt = t := by rw [sq, Nat.sqrt_eq]
  have hd : capDemand (t ^ 2) 1 = 56 * (t ^ 2).sqrt := by simp [capDemand, hs]
  have hh := h.correction_le (by rw [hs]; omega)
  rw [hd, Nat.cast_mul, Nat.cast_ofNat, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 56)] at hh
  have hu := Real.sqrt_le_sqrt (Real.nat_sqrt_le_real_sqrt (a := t ^ 2))
  linarith only [hh, mul_le_mul_of_nonneg_left hu (Real.sqrt_nonneg 56)]

theorem squares (h : ∀ᶠ k in atTop, Window k (f k)) :
    Tendsto (fun t : ℕ => scaled f (t ^ 2)) atTop (𝓝 (√56 / 3)) := by
  have ht : Tendsto (fun t : ℕ => t ^ 2) atTop atTop :=
    tendsto_atTop_mono (f := id) (fun _ => Nat.le_self_pow (by decide : 2 ≠ 0) _) tendsto_id
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ((lower_limit _).comp ht)
    ((scaled_upper_limit _).comp ht) (ht.eventually (lower_all h)) ?_
  filter_upwards [ht.eventually h, eventually_gt_atTop 0] with t hh hp
  exact square_upper hh hp

theorem lower_envelope (h : ∀ᶠ k in atTop, Window k (f k)) :
    liminf (scaled f) atTop = √56 / 3 := by
  have ht : Tendsto (fun t : ℕ => t ^ 2) atTop atTop :=
    tendsto_atTop_mono (f := id) (fun _ => Nat.le_self_pow (by decide : 2 ≠ 0) _) tendsto_id
  have hh : ∀ a, (∀ᶠ k in atTop, a ≤ scaled f k) → a ≤ √56 / 3 :=
    fun _ ha => ge_of_tendsto (squares h) (ht.eventually ha)
  have hl := (lower_limit (√56 / 3)).isBoundedUnder_ge
  refine le_antisymm (liminf_le_of_le (hl.mono_ge (lower_all h)) hh) ?_
  exact (lower_limit _).liminf_eq.symm.le.trans
    (liminf_le_liminf (lower_all h) hl ⟨_, hh⟩)

private theorem upper_all (h : ∀ᶠ k in atTop, Window k (f k)) :
    ∀ᶠ k : ℕ in atTop, scaled f k ≤
      √182 / 3 + 48 / √√√(k : ℝ) + 156 / √√(k : ℝ) := by
  have hs : ∀ᶠ k : ℕ in atTop, 262144 ≤ k.sqrt :=
    (eventually_ge_atTop (262144 * 262144)).mono fun _ => Nat.le_sqrt.mpr
  filter_upwards [h, hs, eventually_gt_atTop 0] with k hh hk ht
  exact scaled_upper_step ht (hh.worst hk)

private theorem end_tends : Tendsto (fun t : ℕ => t ^ 2 + 2 * t) atTop atTop :=
  tendsto_atTop_mono (f := id) (fun t => show t ≤ t ^ 2 + 2 * t by omega) tendsto_id

/-- The price just below the next square realizes the upper envelope. -/
theorem before_squares (h : ∀ᶠ k in atTop, Window k (f k)) :
    Tendsto (fun t : ℕ => scaled f (t ^ 2 + 2 * t)) atTop (𝓝 (√182 / 3)) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ((lower_limit _).comp end_tends)
    ((scaled_upper_limit _ 48 156).comp end_tends) ?_ (end_tends.eventually (upper_all h))
  filter_upwards [end_tends.eventually h, end_tends.eventually (eventually_gt_atTop 0)]
    with t hh hp
  have hs : (t ^ 2 + 2 * t).sqrt = t := by
    have hl : t ≤ (t ^ 2 + 2 * t).sqrt := Nat.le_sqrt'.mpr (Nat.le_add_right _ _)
    have hw : (t ^ 2 + 2 * t).sqrt < t + 1 := Nat.sqrt_lt'.mpr (by nlinarith)
    omega
  have hd : 182 * (t ^ 2 + 2 * t).sqrt ≤ capDemand (t ^ 2 + 2 * t) 1 := by
    unfold capDemand
    rw [hs]
    norm_num
    omega
  simpa using scale_bound (f := f) hh hp (by decide) hd

theorem upper_envelope (h : ∀ᶠ k in atTop, Window k (f k)) :
    limsup (scaled f) atTop = √182 / 3 := by
  have hb := (scaled_upper_limit (√182 / 3) 48 156).isBoundedUnder_le
  have hl := (lower_limit _).isBoundedUnder_ge.mono_ge (lower_all h)
  refine le_antisymm ((limsup_le_limsup (upper_all h) hl.isCoboundedUnder_le hb).trans
    (scaled_upper_limit _ 48 156).limsup_eq.le) ?_
  exact le_limsup_of_le (hb.mono_le (upper_all h)) fun _ ha =>
    le_of_tendsto (before_squares h) (end_tends.eventually ha)

theorem no_limit (h : ∀ᶠ k in atTop, Window k (f k)) (a : ℝ) :
    ¬Tendsto (scaled f) atTop (𝓝 a) := by
  intro ht
  have hl := lower_envelope h
  have hu := upper_envelope h
  rw [ht.liminf_eq] at hl
  rw [ht.limsup_eq] at hu
  have hh : √56 < √182 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

end Symp.Checks.TripartiteLatin.Window
