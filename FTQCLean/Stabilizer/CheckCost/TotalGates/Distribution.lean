/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.FourthRoot.Distribution
import FTQCLean.Stabilizer.CheckCost.TotalGates.Rates
import FTQCLean.Stabilizer.CheckCost.TotalGates.Thirds

/-!
# How frequently optimal gate counts exceed a given level

The distribution of the certificate gives a lower density
for the two optimal costs together. To compare against a
strict threshold with no additive loss, apply the finite
inequalities at any slightly higher level.
-/

open Filter Real Topology

namespace StabCode.Work

variable {x y : ℝ} {k : ℕ}

/-- The finite normalized lower bounds are simultaneous. Each
optimization may use its own register, checks and schedule. -/
theorem thirds_cost (hk : 65536 ≤ k.sqrt) (hx : 0 ≤ x) (hh : highDemand x k) :
    √x / 6 * √√(k : ℝ) - 68 ≤ correction k (premium k) ∧
    √x / 6 * √√(k : ℝ) - 69 ≤ totalCorrection k := by
  have ht := Real.real_sqrt_le_nat_sqrt_succ (a := k)
  obtain ⟨hb, hu⟩ := demand_bounds k
  have hr := root_square k
  have hp : 25 ≤ positionRoot k := by
    by_contra! hn
    have := Nat.pow_lt_pow_left hn (by decide : 2 ≠ 0)
    omega
  have hl : 25 ≤ (positionRoot k : ℝ) := by exact_mod_cast hp
  have hd : (positionDemand k : ℝ) ≤ 4 * (positionRoot k : ℝ) ^ 2 := by exact_mod_cast hr
  have hy : x ≤ 98 := by
    have hh' : (positionDemand k : ℝ) ≤ 98 * k.sqrt := by exact_mod_cast hu
    exact le_of_mul_le_mul_right (hh.trans hh') (by positivity)
  have hs : √x * √√(k : ℝ) ≤ 2 * (positionRoot k : ℝ) + 1 := by
    rw [← Real.sqrt_mul hx]
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    unfold highDemand at hh
    linarith only [mul_le_mul_of_nonneg_left ht hx, hd, hh, hl, hy]
  have he : 23 * (k.sqrt : ℝ) + positionRoot k ≤ 3 * (premium k : ℝ) + 180 :=
    by exact_mod_cast premium_thirds_lower hk
  have hg : 9 * (k : ℝ) + 32 * (k.sqrt : ℝ) + positionRoot k ≤ 3 * (totalWork k : ℝ) + 174 :=
    by exact_mod_cast totalWork_thirds hk
  unfold correction totalCorrection
  constructor <;> linarith only [ht, hs, he, hg]

/-- Both optimal fourth-root coefficients strictly exceed `√x/6`. -/
abbrev highGateCost (x : ℝ) (k : ℕ) : Prop :=
  √x / 6 < scaled premium k ∧ √x / 6 < totalScaled k

/-- Fraction of the first `N` payloads meeting the two strict inequalities. -/
noncomputable def gateFraction (x : ℝ) (N : ℕ) := (Nat.count (highGateCost x) N : ℝ) / N

namespace Thirds

theorem fraction_nonneg (x : ℝ) (N : ℕ) : 0 ≤ gateFraction x N := by
  unfold gateFraction
  positivity

theorem fraction_le (x : ℝ) (N : ℕ) : gateFraction x N ≤ 1 := by
  rcases Nat.eq_zero_or_pos N with rfl | hn
  · simp [gateFraction]
  rw [gateFraction, div_le_iff₀ (by positivity), one_mul]
  exact Nat.cast_le.mpr (Nat.count_le _)

private theorem eventually_high (hx : 0 ≤ x) (hy : x < y) :
    ∀ᶠ k : ℕ in atTop, highDemand y k → highGateCost x k := by
  have hp : 0 < √y / 6 - √x / 6 := by linarith only [Real.sqrt_lt_sqrt hx hy]
  have ht := TotalGates.fourth_tends.const_mul_atTop hp
  filter_upwards [ht.eventually (eventually_gt_atTop 69),
    eventually_ge_atTop (65536 ^ 2)] with k hk ht hh
  obtain ⟨ha, hb⟩ := thirds_cost (Nat.le_sqrt'.mpr ht) (hx.trans hy.le) hh
  have h₀ : 0 < k := by omega
  have hs : 0 < √√(k : ℝ) := by positivity
  rw [highGateCost, scaled, totalScaled, lt_div_iff₀ hs, lt_div_iff₀ hs]
  constructor <;> linarith only [hk, ha, hb]

private theorem lower_of_lt (hx : 56 ≤ x) (hy : x < y) (hu : y ≤ 98) :
    (98 - y) / 42 ≤ liminf (gateFraction x) atTop := by
  obtain ⟨M, hM⟩ := eventually_atTop.mp (eventually_high (by linarith) hy)
  have hh := (density (hx.trans hy.le) hu).sub
    (tendsto_natCast_atTop_atTop.const_div_atTop (M : ℝ))
  rw [sub_zero] at hh
  rw [← hh.liminf_eq]
  have hb := isBoundedUnder_of_eventually_le (f := atTop) (u := gateFraction x)
    (Eventually.of_forall (fraction_le x))
  apply liminf_le_liminf _ hh.isBoundedUnder_ge hb.isCoboundedUnder_ge
  filter_upwards [eventually_ge_atTop M] with N hn
  have he : Nat.count (highDemand y) N ≤ M + Nat.count (highGateCost x) N := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [Nat.count_add, Nat.count_add (highGateCost x)]
    have ht : Nat.count (fun i => highDemand y (M + i)) n ≤
        Nat.count (fun i => highGateCost x (M + i)) n :=
      Nat.count_mono_left fun i _ => hM _ (Nat.le_add_right _ _)
    have := Nat.count_le (highDemand y) (n := M)
    omega
  rw [gateFraction, ← sub_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [sub_le_iff_le_add', ← Nat.cast_add]
  exact Nat.cast_le.mpr he

end Thirds

/-- **Lower density for both prices.** For every `56 ≤ x ≤ 98`,
at least a fraction `(98 - x)/42` in the limit inferior pay
strictly more than `√x/6` fourth roots above each leading term. -/
theorem gateFraction_liminf (hl : 56 ≤ x) :
    (98 - x) / 42 ≤ liminf (gateFraction x) atTop := by
  apply le_of_forall_lt_imp_le_of_dense
  intro b hb
  rcases le_or_gt b 0 with h | h
  · have hh := isBoundedUnder_of_eventually_le (f := atTop) (u := gateFraction x)
      (Eventually.of_forall (Thirds.fraction_le x))
    exact h.trans (le_liminf_of_le hh.isCoboundedUnder_ge
      (Eventually.of_forall (Thirds.fraction_nonneg x)))
  have := Thirds.lower_of_lt (y := 98 - 42 * b) hl (by linarith) (by linarith)
  linarith

/-- The median lower bound, with no finite-price offsets. -/
theorem gateFraction_half : 1 / 2 ≤ liminf (gateFraction 77) atTop := by
  convert gateFraction_liminf (x := 77) (by norm_num) using 1
  norm_num

/-- Almost every payload has both coefficients strictly above
the sharp lower envelope `√56/6 = √14/3`. -/
theorem gateFraction_one : Tendsto (gateFraction 56) atTop (𝓝 1) := by
  have hl : ∀ᶠ N in atTop, 0 ≤ gateFraction 56 N :=
    Eventually.of_forall (Thirds.fraction_nonneg _)
  have hu : ∀ᶠ N in atTop, gateFraction 56 N ≤ 1 :=
    Eventually.of_forall (Thirds.fraction_le _)
  have hb := isBoundedUnder_of_eventually_le hu
  have hh := isBoundedUnder_of_eventually_ge hl
  refine tendsto_of_le_liminf_of_limsup_le ?_ (limsup_le_of_le hh.isCoboundedUnder_le hu) hb hh
  convert gateFraction_liminf (x := 56) le_rfl using 1
  norm_num

end StabCode.Work
