/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.FreshFourierFault

/-! # Active Fourier replacement and the remaining phase radius -/

open Matrix
open FTQCLean.AharonovBenOr.FactoryFreshFourierFault
open FTQCLean.AharonovBenOr.RecoveryFaultLocations

private instance : Fact (Nat.Prime 11) := ⟨by decide⟩

local notation "W7" => (Fin 7 → ZMod 11)

-- A native inverse gate followed by an arbitrary one-site operator
-- is an actual replacement with exactly that output residual.
example (B : Matrix (ZMod 11) (ZMod 11) ℂ) :
    inverseResidual (1 : (ZMod 11)ˣ) (B * FourierDirection.inverse.factor 1) = B :=
  inverseResidual_comp_ideal 1 B

-- The two phase contributions can cancel when charged to one site.
example :
    hammingNorm ((Pi.single 4 4 : W7) + Pi.single (4 : Fin 7) 7) = 0 := by
  decide

-- Distinct old and new phase sites cannot be charged as a single
-- one-phase error, even though each operator is physically one-site.
example :
    ¬ 2 * hammingNorm ((Pi.single 4 4 : W7) + Pi.single (5 : Fin 7) 7) ≤ 2 := by
  decide

example (a : ZMod 11) :
    2 * hammingNorm ((Pi.single 4 a : W7) + Pi.single (4 : Fin 7) 7) ≤ 2 :=
  forward_phaseBudget (by decide) 4 4 7 (Or.inl rfl) a

private def node (j : Fin 7) : ZMod 11 := (j.val + 1 : ℕ)

private def weight : W7 := ![7, 1, 2, 9, 10, 4, 1]

private def badShift : W7 := (Pi.single 4 2 : W7) + Pi.single 5 10

private def prePhase : W7 := (Pi.single 4 2 : W7) + Pi.single 5 4

example : ∀ j, badShift j * weight j = -prePhase j := by decide

private def expectedLeader : W7 := Pi.single 6 3

private def checkWord (w : W7) : ZMod 11 × ZMod 11 :=
  (∑ j, weight j * node j * w j, ∑ j, weight j * (node j)^2 * w j)

private def residualPoly (x : ZMod 11) : ZMod 11 :=
  (x - 1) * (x - 2) * (x - 3) * (x - 4)

-- An exact arithmetic obstruction to assigning a radius-one argument
-- to distinct phase sites. Among one-site shifts, only this leader
-- matches both checks of the combined rotated shift.
example : checkWord badShift = checkWord expectedLeader := by decide

example : ∀ i : Fin 7, ∀ b : ZMod 11,
    checkWord (Pi.single i b) = checkWord badShift → Pi.single i b = expectedLeader := by
  decide

-- Subtracting that leader gives a degree-four codeword with nonzero
-- constant term. This is a label calculation, not a native circuit
-- proof that the scenario occurs after all earlier measurements.
example : badShift - expectedLeader = fun j => residualPoly (node j) := by decide

example : residualPoly 0 = 2 := by decide

-- These are the three pairings with the original degree-two
-- polynomial basis. Only the logical constant term sees the phase.
example : (∑ j, weight j * residualPoly (node j)) = 2 := by decide
example : (∑ j, weight j * residualPoly (node j) * node j) = 0 := by decide
example : (∑ j, weight j * residualPoly (node j) * (node j) ^ 2) = 0 := by decide
