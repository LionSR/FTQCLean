/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.FourthRoot.Lower
import FTQCLean.Stabilizer.PairedLatin.Rates

/-!
# The optimal premium has a positive fourth-root correction

The same conclusion holds for any intermediate price between
the all-length optimum and the explicit paired Latin budget.
In particular, the bounds survive the deadline for that budget.
-/

open Filter Real Asymptotics Symp.Checks.PairedLatin

namespace StabCode.Work

/-- The real-valued gap from the leading term. -/
noncomputable def correction (k e : ℕ) := (e : ℝ) - 23 / 3 * √(k : ℝ)

variable {k e : ℕ}

theorem correction_lower (h : premium k ≤ e) :
    √2 / 6 * √√(k : ℝ) - 162 ≤ correction k e := by
  have hl : 46 * (k.sqrt : ℝ) + ((2 * k.sqrt).sqrt : ℝ) ≤ 6 * (e : ℝ) + 920 := by
    exact_mod_cast (premium_fourth_lower k).trans (by omega : 6 * premium k + 920 ≤ 6 * e + 920)
  have hh := Real.real_sqrt_le_nat_sqrt_succ (a := k)
  have hv : √2 * √√(k : ℝ) ≤ ((2 * k.sqrt).sqrt : ℝ) + 3 := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have hu := Real.real_sqrt_le_nat_sqrt_succ (a := 2 * k.sqrt)
    push_cast at hu
    refine (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hh (by norm_num : (0 : ℝ) ≤ 2))).trans ?_
    rw [mul_add, mul_one]
    have ht : √(2 * (k.sqrt : ℝ) + 2) ≤ √(2 * (k.sqrt : ℝ)) + 2 := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      linarith only [Real.sq_sqrt (by positivity : 0 ≤ 2 * (k.sqrt : ℝ)),
        Real.sqrt_nonneg (2 * (k.sqrt : ℝ))]
    linarith only [ht, hu]
  unfold correction
  linarith

theorem correction_upper (h : e ≤ cost k) : correction k e ≤ 72 * √√(k : ℝ) + 111 := by
  have hu : 3 * (e : ℝ) ≤ 23 * (k.sqrt : ℝ) + 216 * (k.sqrt.sqrt : ℝ) + 333 := by
    exact_mod_cast (Nat.mul_le_mul_left 3 h).trans (cost_bounds k).2
  have hh := Real.nat_sqrt_le_real_sqrt (a := k)
  have hv := (Real.nat_sqrt_le_real_sqrt (a := k.sqrt)).trans (Real.sqrt_le_sqrt hh)
  unfold correction
  linarith

theorem eventually_correction {f : ℕ → ℕ} (h : ∀ᶠ k in atTop, premium k ≤ f k ∧ f k ≤ cost k) :
    ∀ᶠ k : ℕ in atTop, √√(k : ℝ) / 6 ≤ correction k (f k) ∧
      correction k (f k) ≤ 73 * √√(k : ℝ) := by
  have ht : Tendsto (fun k : ℕ => √√(k : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [h, ht.eventually (eventually_ge_atTop 2500)] with k hk hx
  have h₂ : (7 : ℝ) / 5 ≤ √2 :=
    (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  have hh := mul_le_mul_of_nonneg_right h₂ (Real.sqrt_nonneg √(k : ℝ))
  constructor
  · linarith only [hh, hx, correction_lower hk.1]
  linarith only [hx, correction_upper hk.2]

theorem correction_theta {f : ℕ → ℕ} (h : ∀ᶠ k in atTop, premium k ≤ f k ∧ f k ≤ cost k) :
    (fun k => correction k (f k)) =Θ[atTop] (fun k => √√(k : ℝ)) := by
  have he := eventually_correction h
  constructor
  · refine IsBigO.of_bound 73 ?_
    filter_upwards [he] with k hk
    have hp : 0 ≤ correction k (f k) := le_trans (by positivity) hk.1
    simpa only [Real.norm_eq_abs, abs_of_nonneg hp, abs_of_nonneg (Real.sqrt_nonneg _)] using hk.2
  refine IsBigO.of_bound 6 ?_
  filter_upwards [he] with k hk
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  linarith only [hk.1, le_abs_self (correction k (f k))]

/-- **Optimal order of the second term**, over all stabilizer
lengths. The correction is eventually positive. -/
theorem premium_fourth_theta :
    (fun k => (premium k : ℝ) - 23 / 3 * √(k : ℝ)) =Θ[atTop] (fun k => √√(k : ℝ)) :=
  correction_theta (f := premium)
    (Eventually.of_forall fun k => ⟨le_rfl, (Fits.paired k).premium_le⟩)

end StabCode.Work
