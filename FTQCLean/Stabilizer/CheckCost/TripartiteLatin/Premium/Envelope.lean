/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.TripartiteLatin.Panels.Design
import FTQCLean.Stabilizer.CheckCost.FourthRoot.Rates
import Mathlib.Topology.Order.LiminfLimsup

/-!
# The sharp lower envelope of the gate premium

Normalizing the correction by the fourth root, the universal
lower bound matches the single-panel family on an unbounded
sequence. In particular the coefficient in that lower bound
cannot be increased by changing its additive constant.
-/

open Filter Real StabCode.Work
open scoped Topology

namespace Symp.Checks.TripartiteLatin.Sharp

theorem unbounded : Tendsto logical atTop atTop := by
  refine tendsto_atTop_mono (f := id) ?_ tendsto_id
  intro v
  have h := logical_eq v
  have := Nat.le_self_pow (by decide : 2 ≠ 0) (width v)
  unfold width at *
  change v ≤ _
  have := Nat.le_self_pow (by decide : 2 ≠ 0) v
  omega

theorem width_le {v : ℕ} (hv : 1 ≤ v) : width v ≤ (logical v).sqrt + 1 := by
  have hl : width v - 1 ≤ (logical v).sqrt := Nat.le_sqrt.mpr (by
    have he := Nat.sub_add_cancel (show 1 ≤ width v by unfold width; omega)
    have hu : 2 * (42 * v ^ 2 + 6 * v) ≤ width v := by unfold width; omega
    nlinarith only [logical_eq v, hu, he, congrArg (· ^ 2) he, Nat.zero_le (width v - 1)])
  omega

/-- Even before taking limits, the certified work price
is within 176 gates of the optimum at every such payload. -/
theorem gap {v : ℕ} (hv : 1 ≤ v) :
    cost v ≤ StabCode.Work.premium (logical v) + 176 := by
  have hb := width_le hv
  have ht : 126 * v ^ 2 + 12 * v ≤ (logical v).sqrt + 1 := hb
  have hp : 42 * v + 1 ≤ (14 * (logical v).sqrt - 1).sqrt :=
    Nat.le_sqrt.mpr (Nat.le_sub_of_add_le (by nlinarith only [hv, ht]))
  have hl := premium_fourth_lower (logical v)
  have := cost_eq hv
  split at hl <;> omega

/-- A finite realization of the lower envelope, with no
positive additive term, already from `v = 3` onwards. -/
theorem upper {e v : ℕ} (hv : 3 ≤ v) (he : e ≤ cost v) :
    correction (logical v) e ≤ √14 / 3 * √√(logical v : ℝ) := by
  have h₀ : (3 : ℝ) ≤ v := by exact_mod_cast hv
  have hb : (width v : ℝ) = 126 * (v : ℝ) ^ 2 + 12 * v := by unfold width; push_cast; rfl
  have hk : (logical v : ℝ) + 2 * (42 * (v : ℝ) ^ 2 + 6 * v) = (width v : ℝ) ^ 2 + 1 :=
    by exact_mod_cast logical_eq v
  have hc : 3 * (e : ℝ) + 6 ≤ 23 * (width v : ℝ) + 42 * v := by
    exact_mod_cast (show 3 * e + 6 ≤ 23 * width v + 42 * v by
      have := cost_eq (show 1 ≤ v by omega)
      omega)
  have hl : (width v : ℝ) - 17 / 50 ≤ √(logical v : ℝ) := by
    apply Real.le_sqrt_of_sq_le
    nlinarith only [hk, hb, h₀, mul_nonneg (sub_nonneg.mpr h₀) (Nat.cast_nonneg (α := ℝ) v)]
  have hp : 42 * (v : ℝ) + 19 / 10 ≤ √14 * √√(logical v : ℝ) := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 14)]
    apply Real.le_sqrt_of_sq_le
    nlinarith only [h₀, hl, hb]
  unfold correction
  linarith only [hl, hp, hc]

end Symp.Checks.TripartiteLatin.Sharp

open Symp.Checks.TripartiteLatin

namespace StabCode.Work

/-- Premium above the leading-order price, in fourth-root units. -/
noncomputable def scaled (f : ℕ → ℕ) (k : ℕ) := correction k (f k) / √√(k : ℝ)

variable {f : ℕ → ℕ}

private theorem scaled_lower (h : ∀ᶠ k in atTop, premium k ≤ f k) :
    ∀ᶠ k : ℕ in atTop, √14 / 3 - 181 / √√(k : ℝ) ≤ scaled f k := by
  filter_upwards [h, eventually_gt_atTop 0] with k hk h₀
  have hp : 0 < √√(k : ℝ) := by positivity
  rw [scaled, le_div_iff₀ hp, sub_mul, div_mul_cancel₀ _ hp.ne']
  exact correction_lower hk

private theorem lower_limit : Tendsto (fun k : ℕ => √14 / 3 - 181 / √√(k : ℝ))
    atTop (𝓝 (√14 / 3)) := by
  have ht : Tendsto (fun k : ℕ => √√(k : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  simpa using (ht.const_div_atTop 181).const_sub (√14 / 3)

private theorem scaled_upper (hs : ∀ᶠ v in atTop, f (Sharp.logical v) ≤ Sharp.cost v) :
    ∀ᶠ v in atTop, scaled f (Sharp.logical v) ≤ √14 / 3 := by
  filter_upwards [hs, eventually_ge_atTop 3, Sharp.unbounded.eventually (eventually_gt_atTop 0)]
    with v he hv hk
  exact (div_le_iff₀ (by positivity : 0 < √√(Sharp.logical v : ℝ))).mpr (Sharp.upper hv he)

/-- Convergence on the single-panel subsequence for any
optimization that admits these blocks. -/
theorem scaled_single (h : ∀ᶠ k in atTop, premium k ≤ f k)
    (hs : ∀ᶠ v in atTop, f (Sharp.logical v) ≤ Sharp.cost v) :
    Tendsto (scaled f ∘ Sharp.logical) atTop (𝓝 (√14 / 3)) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' (lower_limit.comp Sharp.unbounded)
    tendsto_const_nhds (Sharp.unbounded.eventually (scaled_lower h)) (scaled_upper hs)

/-- The coefficient survives any further restrictions
that still admit the single-panel subsequence. -/
theorem scaled_liminf (h : ∀ᶠ k in atTop, premium k ≤ f k)
    (hs : ∀ᶠ v in atTop, f (Sharp.logical v) ≤ Sharp.cost v) :
    liminf (scaled f) atTop = √14 / 3 := by
  have hh : ∀ a, (∀ᶠ k in atTop, a ≤ scaled f k) → a ≤ √14 / 3 :=
    fun _ ha => ge_of_tendsto (scaled_single h hs) (Sharp.unbounded.eventually ha)
  have hl := lower_limit.isBoundedUnder_ge
  refine le_antisymm (liminf_le_of_le (hl.mono_ge (scaled_lower h)) hh) ?_
  exact lower_limit.liminf_eq.symm.le.trans (liminf_le_liminf (scaled_lower h) hl ⟨_, hh⟩)

/-- **Sharp fourth-root lower envelope over all lengths.** -/
theorem premium_fourth_liminf :
    liminf (fun k : ℕ => ((premium k : ℝ) - 23 / 3 * √(k : ℝ)) / √√(k : ℝ)) atTop =
      √14 / 3 :=
  scaled_liminf (f := premium) (Eventually.of_forall fun _ => le_rfl)
    ((eventually_ge_atTop 1).mono fun _ => Sharp.premium)

end StabCode.Work
