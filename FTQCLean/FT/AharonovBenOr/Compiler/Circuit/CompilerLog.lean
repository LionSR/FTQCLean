/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Compiler.Circuit.CompilerScale

/-!
# Logarithmic accuracy after source compilation

The inner logarithm is paid for using the original circuit size and error.
The factor of four reserves both signed and stochastic error budgets.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F S : Ports} {G H K : Alphabet Q} {J O : Type}
    {s t w d m k r b : ℕ} {μ η ε δ q : ℝ}

open PhysicalClock Program

namespace Entrance

variable {v : ℕ}

theorem digits_upper (v : ℕ) (hp : 0 < ε) (he : ε ≤ 1) :
    (digits v ε : ℝ) ≤ Real.log (2 * ((v : ℝ) + 1) / ε) + 2 := by
  have hs : 0 < (v : ℝ) + 1 := by positivity
  have ht : ε / ((v : ℝ) + 1) ≤ 1 := (div_le_one hs).mpr
    (he.trans (le_add_of_nonneg_left (Nat.cast_nonneg _)))
  unfold digits bits tolerance sourceTolerance
  rw [min_eq_left ht, div_div_eq_mul_div, Nat.cast_add, Nat.cast_one]
  linarith [Nat.ceil_lt_add_one (Real.log_nonneg (show 1 ≤ 2 * ((v : ℝ) + 1) / ε from
    (one_le_div hp).mpr (by linarith [Nat.cast_nonneg (α := ℝ) v])))]

theorem ratio_bound (hm : m ≤ v * scale w d v ε) (hp : 0 < ε) :
    ((m : ℝ) + 1) / (ε / 2 / 2) ≤
      (4 * price w : ℝ) * (((v : ℝ) + 1) / ε) * (digits v ε : ℝ) ^ d := by
  have h := price_scale w d v ε
  have h₀ : 1 ≤ scale w d v ε := (price_pos w).trans_le h
  have hx : m + 1 ≤ (v + 1) * scale w d v ε := by
    rw [Nat.add_mul, Nat.one_mul]
    exact Nat.add_le_add hm h₀
  have hx' : (m : ℝ) + 1 ≤ ((v : ℝ) + 1) * (price w * (digits v ε : ℝ) ^ d) := by
    unfold scale at hx
    exact_mod_cast hx
  apply le_trans (div_le_div_of_nonneg_right hx' (by positivity : 0 ≤ ε / 2 / 2))
  exact le_of_eq (by ring)

def coefficient (w d : ℕ) : ℝ :=
  1 + (4 * price w + 1 + d) / Real.log 2

theorem coefficient_one (w d : ℕ) : 1 ≤ coefficient w d := by
  unfold coefficient
  have h : 0 < Real.log 2 := Real.log_pos (by norm_num)
  exact le_add_of_nonneg_right (by positivity)

theorem log_bound (hm : m ≤ v * scale w d v ε) (hp : 0 < ε) :
    logTarget m (ε / 2 / 2) ≤ coefficient w d * digits v ε := by
  have hd := digits_one v ε
  have hd' : 0 < (digits v ε : ℝ) := by linarith
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hw : 0 < (price w : ℝ) := by exact_mod_cast price_pos w
  apply max_le
  · exact one_le_mul_of_one_le_of_one_le (coefficient_one _ _) hd
  rw [show Real.log (1 / 2) = -Real.log 2 by rw [one_div, Real.log_inv],
    div_neg_eq_neg_div, ← neg_div, ← Real.log_inv, inv_div, div_le_iff₀ h₂]
  apply le_trans (Real.log_le_log (by positivity) (ratio_bound hm hp))
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow]
  have ha : Real.log (4 * price w) ≤ 4 * price w * (digits v ε : ℝ) := by
    apply (Real.log_le_sub_one_of_pos (by positivity : 0 < 4 * (price w : ℝ))).trans
    nlinarith
  have hb : (d : ℝ) * Real.log (digits v ε) ≤ d * (digits v ε : ℝ) :=
    mul_le_mul_of_nonneg_left (by linarith [Real.log_le_sub_one_of_pos hd']) (Nat.cast_nonneg _)
  unfold coefficient
  field_simp
  nlinarith [digits_log (v := v) hp]

end Entrance

end

end FTQCLean.AharonovBenOr.LevelReduction
