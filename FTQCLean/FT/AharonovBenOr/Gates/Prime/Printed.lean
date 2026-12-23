/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gates.Prime.Hardware

/-!
# A check on the third instruction of section 4.2

On (0,1) the printed operation produces (0,-1), whereas
undoing addition would leave the second entry equal to one.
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

local notation "W" => Fin 5 → ZMod p
local notation "U₅" => Matrix.unitaryGroup (Fin 5 → ZMod p) ℂ

open ReversibleArithmetic TwoBlockSumBoundary.PolynomialFrame
open PolynomialMachine (cell twoCells threeCells registers)

local notation "Q" => fieldPorts p
local notation "C₁" => cell p
local notation "C₂" => Layout.pair (cell p) (cell p)
local notation "C₃" => Layout.pair (Layout.pair (cell p) (cell p)) (cell p)

theorem reflected_ne_inverse (hp : 2 < p) :
    FieldGate.reflected p ≠ (controlledAdd (id : F → F)).symm := by
  intro h
  have he := congrArg (fun e : Perm D => (e (0, 1)).2) h
  change (0 : F) - 1 = 1 - 0 at he
  rw [zero_sub, sub_zero] at he
  have ht : (↑(2 : ℕ) : F) = 0 := by
    rw [Nat.cast_ofNat, ← one_add_one_eq_two, ← neg_eq_iff_add_eq_zero]
    exact he
  exact (Nat.not_dvd_of_pos_of_lt (by decide) hp)
    ((ZMod.natCast_eq_zero_iff _ _).mp ht)

theorem real_binary : (root 2).im = 0 := by
  have he : star (root 2) = root 2 := by
    rw [root, GenPauli.star_addChar]
    exact congrArg (QuditPauli.phaseChar 2) (by decide : -(1 : ZMod 2) = 1)
  have hi := congrArg Complex.im he
  simp only [Complex.star_def, Complex.conj_im] at hi
  linarith

end

end FTQCLean.AharonovBenOr.PrimeGates
