/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.ExtractionLimits.SyndromeMoment
import FTQCLean.Stabilizer.Hilbert.Preparation.SpreadEnergy

/-!
# Mean check violations versus Schmidt rank

A columnwise rank cap and small total check error compete for the
same forced cut ebits. We use the syndrome moment only at data
radius zero, so no uniform check weight bound enters this estimate.
-/

open Matrix Finset Real ManyBody
open scoped Matrix.Norms.Frobenius

namespace Pauli

variable {ι J I : Type} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J] [Fintype I]
  {C : StabCode ι} {G : J → Pauli ι} {μ η : ℝ}

theorem syndromeCost_hamming (hG : C.IsGeneratedBy G) (z : J → F2)
    (Y : Matrix (ι → F2) I ℂ) :
    syndromeCost G (fun s => hammingDist z s) Y =
      ∑ j, ‖measProj (G j) (z j + 1) * Y‖ ^ 2 := by
  rw [syndromeCost_cols]
  simp only [frobenius_sq_cols, col_mul_eq_mulVec_col]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  refine Eq.trans ?_ (checkEnergy_eq_sum hG.isHermitian hG.commute
    (WithLp.toLp 2 (Y.col i)) z)
  exact sum_congr rfl fun _ _ => mul_comm _ _

omit [DecidableEq J] in
/-- For every report, including inconsistent reports, a shortfall of
Schmidt rank forces a measurable sum of wrong-check probabilities. -/
theorem cutEbits_le_check_energy (hG : C.IsGeneratedBy G) (z : J → F2)
    (hμ : 0 ≤ μ) (hη : exp η * (1 + exp (-μ)) ^ 2 ≤ 2)
    {Y : Matrix (ι → F2) I ℂ} (hY : Y ≠ 0) (D : Finset ι) (m : ℕ)
    (hr : ∀ i, cutRank D (Y.col i) ≤ 2 ^ m) :
    C.cutEbits D * η ≤ m * log 2 +
      ∑ j, μ * (‖measProj (G j) (z j + 1) * Y‖ ^ 2 / ‖Y‖ ^ 2) := by
  classical
  let c := fun s => μ * (hammingDist z s : ℝ)
  have hc (s) : ∃ i j : ℕ, s ∈ faultWindow G z i j ∧
      exp (-(c s)) ≤ (0 : ℝ) ^ i * exp (-μ) ^ j := by
    refine ⟨0, hammingDist z s, ?_, ?_⟩
    · rw [faultWindow_no_data]
      exact mem_energyWindow.mpr le_rfl
    rw [pow_zero, one_mul, ← exp_natCast_mul]
    exact le_of_eq (congrArg exp (by unfold c; ring))
  have hh := syndromeCost_tilt hG (fun j => card_le_univ (G j).support)
    hc le_rfl zero_le_one (exp_pos _).le (exp_le_one_iff.mpr (neg_nonpos.mpr hμ))
    (by simpa only [mul_zero, add_zero, one_pow, mul_one] using hη) Y D m hr
  have he := (mul_le_mul_of_nonneg_left (syndromeCost_exp_le hG c Y)
    (exp_pos _).le).trans hh
  have hs : syndromeCost G c Y =
      μ * ∑ j, ‖measProj (G j) (z j + 1) * Y‖ ^ 2 := by
    rw [← syndromeCost_hamming hG]
    simp only [syndromeCost, c, Finset.mul_sum, mul_assoc]
  rw [← mul_assoc, ← exp_add, mul_le_mul_iff_left₀ (by positivity),
    show (2 : ℝ) ^ m = exp (m * log 2) by
      rw [exp_natCast_mul, exp_log (by norm_num : (0 : ℝ) < 2)],
    exp_le_exp, ← sub_eq_add_neg, sub_le_iff_le_add, hs] at he
  rw [← Finset.mul_sum, ← Finset.sum_div, ← mul_div_assoc]
  exact he

end Pauli
