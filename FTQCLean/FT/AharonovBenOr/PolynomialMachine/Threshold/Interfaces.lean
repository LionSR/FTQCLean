/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Basis.Widen
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Threshold.InputCut
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Program.Readout
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Threshold.Adversary

/-!
# Common physical library including both interfaces

The maximum width covers a working recipe, a raw-input panel
and a decoder panel. The reserved daughter names are disjoint
from the operations at their respective parent.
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


local instance in29Inst1 : Nonempty (positionsOf I).Carrier := inferInstanceAs (Nonempty I)


local notation "D₁" => jointScripts f hp hk hb
local notation "P₁" => jointRecipes f hp hk hb

def writeSlots := LevelReduction.Reader.slots f.physicalLoader.net 0

def actualLoader : LevelReduction.Reader G₁ Γi f.writeSlots :=
  LevelReduction.Reader.install f.physicalLoader.net 0 f.physicalLoader.timed (0 : κ)

theorem actualLoader_writes : f.actualLoader.Writes Pc 1 :=
  LevelReduction.Reader.install_writes _ _ _ _ (f.linear_sector hp hk) (f.loader_supplies hp hk)

def boundarySlots := max (D₁).slots (max f.writeSlots (f.readSlots 0))

def fullBook : Book G₁ Γi (f.boundarySlots hp hk hb) :=
  (P₁).widen (LevelReduction.widen (le_max_left _ _))

def fullLoader : LevelReduction.Reader G₁ Γi (f.boundarySlots hp hk hb) :=
  f.actualLoader.widen (LevelReduction.widen ((le_max_left _ _).trans (le_max_right _ _)))

def fullDecoder : LevelReduction.Reader G₁ Γi (f.boundarySlots hp hk hb) :=
  (f.actualReader 0).widen (LevelReduction.widen ((le_max_right _ _).trans (le_max_right _ _)))

local notation "n₁" => boundarySlots f hp hk hb
local notation "P₃" => fullBook f hp hk hb
local notation "L₃" => fullLoader f hp hk hb
local notation "R₃" => fullDecoder f hp hk hb

theorem boundary_pos : 1 ≤ n₁ := (D₁).slots_pos.trans (le_max_left _ _)

theorem full_rule : (P₃).LocalRule (Pc).cut 1 :=
  Book.LocalRule.widen _ (c := Pc) (f.joint_rule hp hk hb)

theorem full_schedule : (P₃).Schedule f.machineTime (D₁).capacity :=
  Book.Schedule.widen _ (f.joint_schedule hp hk hb)

theorem full_aligned : (P₃).Aligned (companion p) :=
  Book.Aligned.widen _ (f.aligned hp hk hb)

theorem full_writes : (L₃).Writes Pc 1 :=
  LevelReduction.Reader.Writes.widen _ (f.actualLoader_writes hp hk)

theorem full_correct : (R₃).Correct Pc 1 :=
  LevelReduction.Reader.Correct.widen _ (f.actualReader_correct hp hk 0)

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
