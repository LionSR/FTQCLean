/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.TripartiteLatin.Premium.Separation
import FTQCLean.Stabilizer.CheckCost.TripartiteLatin.Premium.Rates
import FTQCLean.Stabilizer.CheckCost.TripartiteLatin.Premium.Saving

/-!
# A position-dependent fourth-root term

A cap of `3⌊√k⌋+1` on any single resource forces a term with
square `56⌊√k⌋ + 63(k - ⌊√k⌋²)` in three times the premium.
Throughout the first third of every interval between squares
the shared-panel construction matches it up to eighth-root
order, including all rounding costs.
-/

open Filter Real Topology StabCode.Work

namespace Symp.Checks.TripartiteLatin

/-- The finite inequalities at the tight resource cap. -/
structure Window (k e : ℕ) : Prop where
  lower : 23 * k.sqrt + (capDemand k 1 - 1).sqrt + 1 ≤ 3 * e + 48
  upper : e ≤ tight k
  next_width : 262144 ≤ k.sqrt → 3 * k.sqrt ^ 2 + 4 * k.sqrt ≤ 3 * k →
    e ≤ batchPrice k (k.sqrt + 1) 3

namespace Window

variable {k e : ℕ} (h : Window k e)
include h

theorem gap (hq : 3 * k ≤ 3 * k.sqrt ^ 2 + 2 * k.sqrt) :
    tight k ≤ e + 24 * k.sqrt.sqrt.sqrt + 145 := by
  have hx : (capDemand k 1).sqrt ≤ (capDemand k 1 - 1).sqrt + 1 := by
    have hh : capDemand k 1 - 1 < ((capDemand k 1 - 1).sqrt + 1) ^ 2 :=
      Nat.lt_succ_sqrt' _
    by_contra! hn
    have ht := Nat.pow_lt_pow_left hn (by decide : 2 ≠ 0)
    have := Nat.sqrt_le' (capDemand k 1)
    omega
  have := h.lower
  unfold tight price
  rw [tariff_eq hq]
  omega

theorem correction_ge :
    √(capDemand k 1 : ℝ) / 3 - 25 ≤ correction k e := by
  let r := (capDemand k 1 - 1).sqrt + 1
  have ht : 23 * (k.sqrt : ℝ) + r ≤ 3 * (e : ℝ) + 48 :=
    by exact_mod_cast h.lower
  have hu : capDemand k 1 ≤ r ^ 2 := by
    have : capDemand k 1 - 1 < r ^ 2 := Nat.lt_succ_sqrt' _
    omega
  have hh : √(capDemand k 1 : ℝ) ≤ r :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by exact_mod_cast hu⟩
  unfold correction
  linarith only [ht, hh, Real.real_sqrt_le_nat_sqrt_succ (a := k)]

theorem correction_le (hq : 3 * k ≤ 3 * k.sqrt ^ 2 + 2 * k.sqrt) :
    correction k e ≤ √(capDemand k 1 : ℝ) / 3 + 24 * √√√(k : ℝ) + 129 := by
  have hu : 3 * (e : ℝ) ≤ 23 * (k.sqrt : ℝ) + ((capDemand k 1).sqrt : ℝ) +
      72 * (k.sqrt.sqrt.sqrt : ℝ) + 387 := by
    have := h.upper
    unfold tight price at this
    rw [tariff_eq hq] at this
    exact_mod_cast (show 3 * e ≤ 23 * k.sqrt + (capDemand k 1).sqrt +
      72 * k.sqrt.sqrt.sqrt + 387 by omega)
  have hl := Real.nat_sqrt_le_real_sqrt (a := k)
  have hv := (Real.nat_sqrt_le_real_sqrt (a := k.sqrt)).trans (Real.sqrt_le_sqrt hl)
  have hw := (Real.nat_sqrt_le_real_sqrt (a := k.sqrt.sqrt)).trans (Real.sqrt_le_sqrt hv)
  unfold correction
  linarith only [hu, hl, hw, Real.nat_sqrt_le_real_sqrt (a := capDemand k 1)]

theorem factor_lower {a : ℕ} (ha : a ≤ 182) (hl : a * k.sqrt ≤ capDemand k 1) :
    √(a : ℝ) / 3 * √√(k : ℝ) - 30 ≤ correction k e := by
  have hp : √(a : ℝ) * √√(k : ℝ) ≤ √(capDemand k 1 : ℝ) + 14 := by
    rw [← Real.sqrt_mul (by positivity)]
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    have hh := mul_le_mul_of_nonneg_left (Real.real_sqrt_le_nat_sqrt_succ (a := k))
      (Nat.cast_nonneg (α := ℝ) a)
    have hf : (a : ℝ) * k.sqrt ≤ capDemand k 1 := by exact_mod_cast hl
    have ht : (a : ℝ) ≤ 182 := by exact_mod_cast ha
    nlinarith only [hh, hf, ht, Real.sqrt_nonneg (capDemand k 1 : ℝ),
      Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (capDemand k 1))]
  linarith only [h.correction_ge, hp]

end Window

end Symp.Checks.TripartiteLatin
