/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Program.Gates

/-!
# Finiteness and use of the polynomial gate alphabet

The finite enumeration supplies maxima for timing, child count and
workspace. Every symbol has at least one live input or output.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame

open LevelReduction ReversibleArithmetic PolynomialMachine RecoveryFaultSets

noncomputable section

variable {p : ℕ} [Fact p.Prime] {I J X Y Z : Type}

local notation "κ" => ZMod p
local notation "Σp" => fieldPorts p
local notation "G₁" => polynomialAlphabet p
local notation "C₁" => cell p
local notation "∅ₚ" => vacuum p
local notation "Wₚ" => registers p

variable [Fintype I] [DecidableEq I] (f : PolynomialFrame I p)

local notation "Wd" => (I → ZMod p)
local notation "Letters" => Layout.many I (cell p)
local notation "Low" => reedSolomon f.points (f.degree + 1)
local notation "High" => reedSolomon f.points (2 * f.degree + 1)

def gateOf (p : ℕ) [Fact p.Prime] (x : Fin 13 × ZMod p × (ZMod p)ˣ) :
    (polynomialAlphabet p).Symbol :=
  match x.1.val with
  | 0 => Sum.inl ⟨_, FieldGate.idle⟩
  | 1 => Sum.inl ⟨_, FieldGate.shift x.2.1⟩
  | 2 => Sum.inl ⟨_, FieldGate.scale x.2.2⟩
  | 3 => Sum.inl ⟨_, FieldGate.plus⟩
  | 4 => Sum.inl ⟨_, FieldGate.minus⟩
  | 5 => Sum.inl ⟨_, FieldGate.reflect⟩
  | 6 => Sum.inl ⟨_, FieldGate.swap⟩
  | 7 => Sum.inl ⟨_, FieldGate.phase x.2.1⟩
  | 8 => Sum.inl ⟨_, FieldGate.coupled x.2.1⟩
  | 9 => Sum.inr (Extra.fourier x.2.2)
  | 10 => Sum.inr Extra.toffoli
  | 11 => Sum.inr Extra.blank
  | _ => Sum.inr Extra.discard

theorem gateOf_surjective (p : ℕ) [Fact p.Prime] : Function.Surjective (gateOf p) := by
  rintro (⟨b, g⟩ | g)
  · cases g with
    | idle => exact ⟨(0, 0, 1), rfl⟩
    | shift a => exact ⟨(1, a, 1), rfl⟩
    | scale a => exact ⟨(2, 0, a), rfl⟩
    | plus => exact ⟨(3, 0, 1), rfl⟩
    | minus => exact ⟨(4, 0, 1), rfl⟩
    | reflect => exact ⟨(5, 0, 1), rfl⟩
    | swap => exact ⟨(6, 0, 1), rfl⟩
    | phase a => exact ⟨(7, a, 1), rfl⟩
    | coupled a => exact ⟨(8, a, 1), rfl⟩
  cases g with
  | fourier a => exact ⟨(9, 0, a), rfl⟩
  | toffoli => exact ⟨(10, 0, 1), rfl⟩
  | blank => exact ⟨(11, 0, 1), rfl⟩
  | discard => exact ⟨(12, 0, 1), rfl⟩

instance polynomialSymbols : Fintype (polynomialAlphabet p).Symbol := by
  classical
  exact Fintype.ofSurjective (gateOf p) (gateOf_surjective p)

theorem polynomial_used (g : (polynomialAlphabet p).Symbol) :
    1 ≤ max (Fintype.card ((polynomialAlphabet p).input g))
      (Fintype.card ((polynomialAlphabet p).output g)) := by
  rcases g with ⟨b, g⟩ | g
  · change 1 ≤ max (Fintype.card (width b)) (Fintype.card (width b))
    cases b <;> decide
  cases g with
  | fourier => exact (show 1 ≤ Fintype.card Unit by decide).trans (le_max_left _ _)
  | toffoli => exact (show 1 ≤ Fintype.card three by decide).trans (le_max_left _ _)
  | blank => exact (show 1 ≤ Fintype.card Unit by decide).trans (le_max_right _ _)
  | discard => exact (show 1 ≤ Fintype.card Unit by decide).trans (le_max_left _ _)

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
