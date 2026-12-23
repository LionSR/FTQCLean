/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gates.Prime.Single

/-!
# Two charged spectators and five distinct wire addresses

The port bijection and the basis permutation are related by
the wiring law for every external word, including states with
nonzero values on the three unused registers of a pair word.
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

def twoPositions : (Unit ⊕ Unit) ≃ Fin 2 where
  toFun := Sum.elim (fun _ => 0) (fun _ => 1)
  invFun i := if i = 0 then .inl () else .inr ()
  left_inv := by intro i; cases i <;> rfl
  right_inv := by decide

def ordering : (((Unit ⊕ Unit) ⊕ Unit) ⊕ Fin 2) ≃ Fin 2 ⊕ Rest :=
  (Equiv.sumAssoc _ _ _).trans (twoPositions.sumCongr (Equiv.refl _))

variable (p)

def twoView : Wiring (registers p (Fin 2)) C₂ where
  ports := twoPositions
  basis := finTwoArrowEquiv _
  law x i := by cases i <;> rfl

def addresses (e : Slot) :
    Wiring (Script.bus Q (Ports.of (Fin 5))) (Layout.pair C₃ (registers p (Fin 2))) where
  ports := ordering.trans e.symm
  basis := active F e
  law x i := by rcases i with ((a | a) | a) | a <;> rfl

def stay :=
  let u := single (.idle : FieldGate p false)
  (u.par u rfl).route (twoView p) (twoView p)

def spectators := ((stay p).seq (stay p)).seq (stay p)

variable {p}

theorem stay_exact : (stay p).Exact 1 := by
  have h := ((idle_exact (p := p)).par idle_exact rfl).route (twoView p) (twoView p)
  rw [Matrix.one_kronecker_one, Matrix.submatrix_one_equiv] at h
  exact h

theorem spectators_exact : (spectators p).Exact 1 := by
  have h := ((stay_exact (p := p)).seq stay_exact).seq stay_exact
  rw [Matrix.one_mul, Matrix.one_mul] at h
  exact h

end

end FTQCLean.AharonovBenOr.PrimeGates
