/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Program.Readout
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Threshold.Adversary
import FTQCLean.FT.AharonovBenOr.Network.Release.Threshold

/-!
# Timed polynomial computation ending in physical decoding

The same library implements the simulation and every operation
inside the released decoder. A larger slot alphabet accommodates
its copy and private reversible circuits.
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


local instance ou34Inst1 : Nonempty (positionsOf I).Carrier := inferInstanceAs (Nonempty I)

open PhysicalClock

local notation "D₁" => jointScripts f hp hk hb
local notation "P₁" => jointRecipes f hp hk hb

def releaseBook := (P₁).room f.physicalDecoder.net
def releaseReader := f.actualReader (D₁).slots

local notation "P₂" => releaseBook f hp hk hb
local notation "R₂" => releaseReader f hp hk hb

theorem release_rule : (P₂).LocalRule (Pc).cut 1 :=
  Book.LocalRule.room _ (c := Pc) (f.joint_rule hp hk hb)

theorem release_schedule : (P₂).Schedule f.machineTime (D₁).capacity :=
  Book.Schedule.room _ (f.joint_schedule hp hk hb)

theorem release_aligned : (P₂).Aligned (companion p) :=
  Book.Aligned.room _ (f.aligned hp hk hb)

theorem slots_pos : 1 ≤ f.readSlots (D₁).slots :=
  (D₁).slots_pos.trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))

variable {B : Ports} [Nonempty B] {O : Type}
    [Fintype J] [DecidableEq J] [DecidableEq O] [Fintype O]

theorem release_threshold (u : Net G₁ J LevelReduction.start B)
    (hn : u.Numbered) (ht : u.Timed) (g : LevelReduction.Wire B Σp → O)
    {ε : ℝ} (hε : 0 < ε) :
    let r := depth 1 (Release.volume u) ε
    ∃ ho : Release.Cost P₂ R₂ f.machineTime (D₁).capacity 1 ε r u,
      Fintype.card (Release.Occurrence P₂ R₂ r u) =
        (Release.executed P₂ R₂ r u).events.length ∧
      Release.Accuracy P₂ R₂ r u ho.timed g (cap (f.readSlots (D₁).slots) 1) ε :=
  Release.threshold P₂ R₂ (c := Pc) (f.release_rule hp hk hb) (f.polynomial_margin hp hk)
    (f.actualReader_correct hp hk _) (f.release_aligned hp hk hb) (f.release_schedule hp hk hb)
    f.machineTime_pos (D₁).capacity_pos (f.slots_pos hp hk hb) (by decide)
    u (polynomial_complete _) hn ht g hε

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
