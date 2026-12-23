/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Threshold.Aligned
import FTQCLean.FT.AharonovBenOr.Network.Response.JointThreshold

/-!
# A polynomial threshold for an adversary acting jointly each tick

Every hypothesis at the level of a recipe is discharged here. The
physical draw can include a latent record and can be correlated
across times. Each conditional operation acts on all struck outputs.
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

open PhysicalClock

variable {B : Ports} {O : Type} [Fintype J] [DecidableEq J] [DecidableEq O] [Fintype O]

local notation "D" => jointScripts f hp hk hb
local notation "B₁" => jointRecipes f hp hk hb

theorem joint_threshold :
    0 < cap (D).slots 1 ∧ ∀ ε : ℝ, 0 < ε →
      ∀ v : Net G₁ J LevelReduction.start B, v.Numbered → ∀ ht : v.Timed,
      ∀ read : LevelReduction.Wire B Σp → O,
      let r := depth 1 v.events.length ε
      (B₁).Overhead f.machineTime (D).capacity 1 ε r v ∧
      Fintype.card ((B₁).Occurrence r v) = ((B₁).compile r v).events.length ∧
      (B₁).JointAccuracy Pc r v ((f.joint_schedule hp hk hb).timed_compile r v ht)
        read (cap (D).slots 1) ε := by
  refine ⟨cap_pos _ _, ?_⟩
  intro ε hε v hn ht read
  exact Book.LocalRule.joint_threshold (c := Pc) (f.joint_rule hp hk hb)
    (f.aligned hp hk hb) (f.joint_schedule hp hk hb) f.machineTime_pos (D).capacity_pos
    (D).slots_pos (by decide) v (polynomial_complete v) hn ht read hε

theorem joint_uniform (v : X → Net G₁ J LevelReduction.start B)
    (hn : ∀ x, (v x).Numbered) (ht : ∀ x, (v x).Timed)
    (read : LevelReduction.Wire B Σp → O) {ε : ℝ} (hε : 0 < ε) :
    let r := depth 1 (Fintype.card J) ε
    ∀ x, (B₁).Overhead f.machineTime (D).capacity 1 ε r (v x) ∧
      (B₁).JointAccuracy Pc r (v x) ((f.joint_schedule hp hk hb).timed_compile r (v x) (ht x))
        read (cap (D).slots 1) ε := by
  intro r x
  have h := (f.joint_threshold hp hk hb).2 ε hε (v x) (hn x) (ht x) read
  dsimp only at h
  rw [(hn x).count] at h
  exact ⟨h.1, h.2.2⟩

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
