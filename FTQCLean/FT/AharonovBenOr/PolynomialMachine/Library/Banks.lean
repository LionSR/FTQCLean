/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Script.RepairStage
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Script.BankPlan
import FTQCLean.FT.AharonovBenOr.Gadget.Rectangle.PolynomialPacking

/-!
# Concrete banks for one, two and three simultaneous inputs

Every copy of the physical recovery runs at the same duration.
There are two passes on each live input. The restriction on the
budget is met by the thirteen-site example.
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

variable [Nonempty I] (hp : 0 < f.degree) (hk : 0 < f.budget) (hb : f.budget = 1)

local notation "Γi" => positionsOf I
local notation "Ωb" => words Γi Σp
local notation "Pc" => polynomialCoding f hp hk

theorem single_site (hb : f.budget = 1) : SiteCode Pc 1 := by
  rw [← hb]
  exact f.polynomial_site_code hp hk

def singleBank : BankPlan G₁ Pc one f.physicalRepair.time where
  net := f.physicalRepair.net
  timed := f.physicalRepair.timed
  ticks := rfl
  repairs := fun e h => .single
    (f.installed_repair hp hk (Script.name_forget f.physicalRepair.net e) h)

def doubleBank : BankPlan G₁ Pc two f.physicalRepair.time :=
  ((f.singleBank hp hk).join (f.singleBank hp hk)).route asTwo

def tripleBank : BankPlan G₁ Pc three f.physicalRepair.time :=
  (f.doubleBank hp hk).join (f.singleBank hp hk)

def fieldBank : (b : Bool) → BankPlan G₁ Pc (width b) f.physicalRepair.time
  | false => f.singleBank hp hk
  | true => f.doubleBank hp hk

def guardTime (w : ℕ) := f.physicalRepair.time + (f.physicalRepair.time + (w + 1))

theorem guardTime_pos (w : ℕ) : 1 ≤ f.guardTime w := by
  unfold guardTime
  omega

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
