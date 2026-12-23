/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Compiler.FinitePrecision.Universal
import FTQCLean.FT.AharonovBenOr.Compiler.Program.SynthesisLength
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Choosing the synthesis precision for a channel budget
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.Program

noncomputable section

open PolynomialDensity FinitePrecision

variable {Q : Ports} {G : Alphabet Q} {X : Type} [Fintype X] [DecidableEq X]
  {L : Layout Q X} {S : Set (Matrix.unitaryGroup X ℂ)} {w k d : ℕ} {ε : ℝ}

local notation "Mat" => Matrix X X ℂ
local notation "Un" => Matrix.unitaryGroup X ℂ

def request (ε : ℝ) := 2 * Program.bits ε

theorem request_bound (hp : 0 < ε) :
    2 * FinitePrecision.radius (request ε) ≤ ε := by
  have hl : Real.log (2 / ε) ≤ Real.log (2 ^ request ε) := by
    rw [Real.log_pow, request, Program.bits, Nat.cast_mul, Nat.cast_ofNat]
    have hc := Nat.le_ceil (Real.log (2 / ε))
    push_cast
    nlinarith [Real.log_two_gt_d9,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) ⌈Real.log (2 / ε)⌉₊)
        (sub_nonneg.mpr Real.log_two_gt_d9.le)]
  have he := (Real.log_le_log_iff (by positivity) (by positivity)).mp hl
  rw [FinitePrecision.radius, ← div_eq_mul_inv, div_le_iff₀ (by positivity), mul_comm]
  exact (div_le_iff₀ hp).mp he

def multiplier (r d : ℕ) := r * 3 ^ d + 1

theorem request_length (r d : ℕ) (ε : ℝ) :
    r * (request ε + 1) ^ d + 1 ≤ budget (multiplier r d) d ε := by
  have h : request ε + 1 ≤ 3 * Program.bits ε := by
    have := bits_pos ε
    unfold request
    omega
  have hh := Nat.pow_le_pow_left h d
  rw [mul_pow] at hh
  rw [budget, multiplier, Nat.succ_mul, Nat.mul_assoc]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ hh) (pow_pos (bits_pos _) _)

end

end FTQCLean.AharonovBenOr.LevelReduction.Program
