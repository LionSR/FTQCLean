/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Threshold.Joint

/-!
# Independent marking and adversarial faults on the thirteen-site code

The rates are fixed by a single finite circuit library. Only the
fault path is sampled independently. Within a time step the post-gate
operation can couple all outputs of the faulty locations.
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

open PhysicalClock

namespace Thirteen

attribute [local instance] prime

def synchronized := frame.jointScripts positive radius Thirteen.single
def secured := frame.jointRecipes positive radius Thirteen.single
def jointRate : ℝ := cap synchronized.slots 1

theorem jointRate_pos : 0 < jointRate := cap_pos _ _

theorem ready : secured.Schedule frame.machineTime synchronized.capacity :=
  frame.joint_schedule positive radius Thirteen.single

variable {O : Type} {B : Ports} [Fintype J] [DecidableEq J] [Fintype O] [DecidableEq O]

theorem joint_stochastic (v : Net (polynomialAlphabet 17) J LevelReduction.start B)
    (hn : v.Numbered) (ht : v.Timed)
    (read : LevelReduction.Wire B (fieldPorts 17) → O) {ε : ℝ} (hε : 0 < ε) :
    let r := depth 1 v.events.length ε
    0 < jointRate ∧ secured.Overhead frame.machineTime synchronized.capacity 1 ε r v ∧
    Fintype.card (secured.Occurrence r v) = (secured.compile r v).events.length ∧
    secured.JointAccuracy comparison r v (ready.timed_compile r v ht) read jointRate ε :=
  ⟨jointRate_pos, (frame.joint_threshold positive radius Thirteen.single).2 ε hε v hn ht read⟩

theorem independent_stochastic (v : Net (polynomialAlphabet 17) J LevelReduction.start B)
    (hn : v.Numbered) (ht : v.Timed)
    (read : LevelReduction.Wire B (fieldPorts 17) → O) {ε : ℝ} (hε : 0 < ε) :
    let r := depth 1 v.events.length ε
    let clock := ready.timed_compile r v ht
    0 < jointRate ∧ secured.Overhead frame.machineTime synchronized.capacity 1 ε r v ∧
    Fintype.card (secured.Occurrence r v) = (secured.compile r v).events.length ∧
    ∀ η : ℝ, 0 ≤ η → η < jointRate →
      ∀ d : ∀ F : Finset (secured.Occurrence r v), secured.Joint r v clock F,
      let out := independent η fun F => secured.conditional comparison r v clock read F (d F)
      IsProbDist out ∧ statDist out (v.expected read) ≤ ε := by
  intro r clock
  obtain ⟨h, ho, he, ha⟩ := joint_stochastic v hn ht read hε
  exact ⟨h, ho, he, fun _ h₀ h₁ => ha.independent h₀ (h₁.le.trans (cap_le_one _ _)) h₁.le⟩

end Thirteen

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
