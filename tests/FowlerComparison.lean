/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.FowlerCircuit.PassageSizing
import FTQCLean.FT.Surface.FowlerCircuit.RefinedThreshold

/-!
# Minimum distances in the previous length-sum bounds

One million rounds, target `2^(-40)`, physical error `p = 1/1000`.
This checks the old sufficient formulas themselves. A distance at which
a formula misses the target can still be adequate in the actual model.
-/

open FowlerCircuit.Sizing

namespace FowlerCircuit.Comparison

/-- The old estimate `5 (T+2) d ρ^d / (1-ρ)` of `RefinedThreshold`
and `BlossomDecoder` at the stated duration and target. -/
def Previous (ρ : ℝ) (d : ℕ) : Prop :=
  2 ≤ d ∧ 5 * 1000001 * d * ρ ^ d / (1 - ρ) ≤ 1 / 2 ^ 40

def Check (u v d : ℕ) : Prop :=
  2 ≤ d ∧ 5 * 1000001 * 2 ^ 40 * v * d * u ^ d ≤ (v - u) * v ^ d

instance (u v d : ℕ) : Decidable (Check u v d) := by unfold Check; infer_instance

variable {u v d : ℕ} {ρ τ : ℝ}

theorem check_iff (huv : u < v) : Check u v d ↔ Previous ((u : ℝ) / v) d := by
  have hv : (0 : ℝ) < v := by exact_mod_cast (show 0 < v by omega)
  have h1 : (u : ℝ) / v < 1 := (div_lt_one hv).mpr (by exact_mod_cast huv)
  rw [Previous,div_le_div_iff₀ (by linarith) (by positivity),one_mul,
    div_pow,← mul_div_assoc,div_mul_eq_mul_div,
    show 1 - (u : ℝ) / v = (v - (u : ℝ)) / v by field_simp,
    div_le_div_iff₀ (by positivity) hv,← Nat.cast_sub huv.le]
  rw [show 5 * 1000001 * (d : ℝ) * (u : ℝ) ^ d * 2 ^ 40 * v =
      5 * 1000001 * 2 ^ 40 * v * d * (u : ℝ) ^ d by ring]
  unfold Check
  norm_cast

theorem Previous.mono (h : Previous τ d) (h0 : 0 ≤ ρ) (hρ : ρ ≤ τ) (hτ : τ < 1) :
    Previous ρ d := by
  refine ⟨h.1, le_trans ?_ h.2⟩
  have hτ0 := h0.trans hρ
  gcongr

theorem previous_iff (h0 : 0 < ρ) (h1 : ρ < 1) :
    Previous ρ d ↔ ExponentialSizing.Fits (5 * 1000001 * 2 ^ 40 / (1 - ρ)) ρ⁻¹ d := by
  rw [Previous, ExponentialSizing.Fits, inv_pow, ← one_div, div_mul_eq_mul_div,
    div_le_div_iff₀ (sub_pos.mpr h1) (by positivity),
    div_le_div_iff₀ (sub_pos.mpr h1) (by positivity)]
  ring_nf

/-- Bracket the irrational rate from both sides. Two integer comparisons
then prove the exact minimum. -/
theorem least {a b : ℕ} (ha : 0 < a) (hb : b < v) (hl : (a : ℝ) / v ≤ ρ)
    (hu : ρ ≤ (b : ℝ) / v) (hit : Check b v d) (miss : ¬Check a v (d - 1)) :
    IsLeast {j | Previous ρ j} d := by
  have hv : (0 : ℝ) < v := by exact_mod_cast (show 0 < v by omega)
  have h0 : 0 < ρ := lt_of_lt_of_le (by positivity) hl
  have hb1 : (b : ℝ) / v < 1 := (div_lt_one hv).mpr (by exact_mod_cast hb)
  have h1 := hu.trans_lt hb1
  have hab : a ≤ b := by exact_mod_cast (div_le_div_iff_of_pos_right hv).mp (hl.trans hu)
  have hprev : ¬Previous ρ (d - 1) :=
    fun h => miss ((check_iff (hab.trans_lt hb)).mpr (h.mono (by positivity) hl h1))
  refine ⟨((check_iff hb).mp hit).mono h0.le hu hb1, fun j hj => ?_⟩
  refine ExponentialSizing.minimal ?_ ((one_lt_inv₀ h0).mpr h1)
    (mt (previous_iff h0 h1).mpr hprev) ((previous_iff h0 h1).mp hj)
  rw [le_div_iff₀ (sub_pos.mpr h1)]
  linarith

/-- Rate-dependent weights, eight steps. -/
example : IsLeast {d | Previous (Real.sqrt (1 / 1000 * 960)) d} 2693 := by
  apply least (a := 97979589) (b := 97979590) (v := 100000000) (by decide) (by decide)
  · exact Real.le_sqrt_of_sq_le (by norm_num)
  · rw [Real.sqrt_le_iff]; norm_num
  · decide +kernel
  · decide +kernel

/-- Rate-dependent weights, six steps. -/
example : IsLeast {d | Previous (Real.sqrt (1 / 1000 * 740)) d} 339 := by
  apply least (a := 86023252) (b := 86023253) (v := 100000000) (by decide) (by decide)
  · exact Real.le_sqrt_of_sq_le (by norm_num)
  · rw [Real.sqrt_le_iff]; norm_num
  · decide +kernel
  · decide +kernel

/-- Same integer decoder as the new result, previous eight-step bound. -/
example : IsLeast {d | Previous (9991 / 10000) d} 68072 := by
  apply least (a := 9991) (b := 9991) (v := 10000) (by decide) (by decide)
    (by norm_num) (by norm_num) <;> decide +kernel

/-- Same integer decoder as the new result, previous six-step bound. -/
example : IsLeast {d | Previous (999 / 1000) d} 61048 := by
  apply least (a := 999) (b := 999) (v := 1000) (by decide) (by decide)
    (by norm_num) (by norm_num) <;> decide +kernel

example : positions 2693 = 28998225 ∧ positions 339 = 458329 ∧
    439 * positions 129 ≤ positions 2693 ∧ 27 * positions 65 ≤ positions 339 := by
  decide +kernel

end FowlerCircuit.Comparison
