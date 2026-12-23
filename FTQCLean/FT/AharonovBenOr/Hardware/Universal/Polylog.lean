/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Hardware.Universal.Deployment
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Putting the three overheads in the form of Theorem 14

For all accuracies up to one half the logarithm is exactly log(v/ε).
For coarser accuracy we cap the denominator to keep the bound valid
even with a single source location.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F S : Ports} {G H K : Alphabet Q} {J O : Type}
    {s t w d m k r b : ℕ} {μ η ε δ q : ℝ}

theorem Net.events_pos (u : Net G J A B) : 0 < u.events.length := by
  induction u with
  | gate => exact Nat.zero_lt_succ _
  | thenDo _ _ hu _ => rw [events, List.length_append]; exact Nat.add_pos_left hu _
  | both _ _ hu _ => rw [events, List.length_append]; exact Nat.add_pos_left hu _
  | wires _ _ _ hu => exact hu

namespace Entrance

def logSize (v : ℕ) (ε : ℝ) : ℝ := Real.log (v / min ε (1 / 2))

theorem digits_scale {v : ℕ} (hv : 0 < v) (hp : 0 < ε) :
    (digits v (min ε 1) : ℝ) ≤ 7 * logSize v ε := by
  have hv' : 1 ≤ (v : ℝ) := by exact_mod_cast hv
  let e := min ε (1 / 2)
  have he : 0 < e := by unfold e; positivity
  have he' : e ≤ min ε 1 :=
    min_le_min le_rfl (by norm_num)
  have h₂ : Real.log 2 ≤ Real.log (v / e) :=
    Real.log_le_log (by norm_num) ((le_div_iff₀ he).mpr (by
      unfold e
      linarith [min_le_right ε ((1 : ℝ) / 2)]))
  have hl : 2 * ((v : ℝ) + 1) / min ε 1 ≤ 2 * 2 * (v / e) := by
    rw [← mul_div_assoc]
    exact div_le_div₀ (by positivity) (by linarith) he he'
  refine (digits_upper v (lt_min hp zero_lt_one) (min_le_right _ _)).trans ?_
  have hx := Real.log_le_log (by positivity) hl
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_mul (by norm_num)
    (by norm_num)] at hx
  change _ ≤ 7 * Real.log (v / e)
  linarith [Real.log_two_gt_d9]

structure Polylog where
  factor : ℝ
  degree : ℕ
  pos : 0 < factor
  degree_pos : 0 < degree

def Polylog.cost (C : Polylog) (v : ℕ) (ε : ℝ) : ℝ :=
  C.factor * logSize v ε ^ C.degree

def power (d b : ℕ) := ⌈(d : ℝ) + Real.logb 2 b⌉₊ + 1

def priceFactor (w d b : ℕ) : ℝ :=
  price w * ((b : ℝ) ^ 2 * coefficient w d ^ Real.logb 2 b)

theorem priceFactor_nonneg (w d b : ℕ) : 0 ≤ priceFactor w d b := by
  have hc := zero_le_one.trans (coefficient_one w d)
  unfold priceFactor
  positivity

def charge (w d b a : ℕ) : Polylog where
  factor := (priceFactor w d b * a + 1) * 7 ^ power d b
  degree := power d b
  pos := by
    have hp := priceFactor_nonneg w d b
    positivity
  degree_pos := Nat.succ_pos _

end Entrance

end

end FTQCLean.AharonovBenOr.LevelReduction
