/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gates.Prime.Fourier

/-!
# The rational trace for a two-coordinate field Fourier gate

Exchanging states with distinct first coordinates and the same
zero second coordinate gives trace parameter 4/p minus 2.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.PrimeGates

noncomputable section

variable {p : ℕ} [Fact p.Prime]

local notation "F" => ZMod p
local notation "D" => ZMod p × ZMod p
local notation "T" => (ZMod p × ZMod p) × ZMod p

open Equiv

open PolynomialDensity ClosedSubgroupTangent LevelReduction

local notation "U₂" => Matrix.unitaryGroup (ZMod p × ZMod p) ℂ
local notation "U₃" => Matrix.unitaryGroup ((ZMod p × ZMod p) × ZMod p) ℂ
local notation "M₂" => Matrix (ZMod p × ZMod p) (ZMod p × ZMod p) ℂ

def traceNumerator (p : ℕ) : ℤ := 4 - 2 * (p : ℤ)

theorem residue (hp : 3 < p) : (traceNumerator p : F) ≠ 0 := by
  have ht : (↑(2 : ℕ) : F) ≠ 0 := fun h =>
    (Nat.not_dvd_of_pos_of_lt (by decide) (by omega : 2 < p))
      ((ZMod.natCast_eq_zero_iff _ _).mp h)
  rw [traceNumerator, Int.cast_sub, Int.cast_mul, Int.cast_natCast,
    ZMod.natCast_self, mul_zero, sub_zero]
  have he : ((4 : ℤ) : F) = (↑(2 : ℕ) : F) * ↑(2 : ℕ) := by norm_num
  rw [he]
  exact mul_ne_zero ht ht

local notation "A" => ((0, 0) : ZMod p × ZMod p)
local notation "B" => ((1, 0) : ZMod p × ZMod p)
local notation "U" => Subtype.val (fourier (1 : (ZMod p)ˣ))

theorem fourier_trace :
    (p : ℂ) * (gap A B (U *ᵥ direction A B) * gap A B (Uᴴ *ᵥ direction A B) - 2) =
      traceNumerator p := by
  have hc : star (amplitude p) = amplitude p := by simp [amplitude]
  simp only [gap_mul, Matrix.conjTranspose_apply, entry, zero_ne_one, one_ne_zero, ite_true,
    ite_false, hc, star_zero, traceNumerator]
  push_cast
  linear_combination 4 * amplitude_square (p := p)

theorem plane_large (hp : 3 < p) : 4 < Fintype.card D := by
  rw [Fintype.card_prod, ZMod.card]
  exact lt_of_lt_of_le (by decide : 4 < 4 * 4) (Nat.mul_le_mul hp hp)

end

end FTQCLean.AharonovBenOr.PrimeGates
