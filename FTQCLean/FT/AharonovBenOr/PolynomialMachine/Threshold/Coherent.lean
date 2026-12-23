/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Threshold.Adversary
import FTQCLean.FT.AharonovBenOr.Network.Response.CoherentThreshold

/-!
# A fixed positive general-noise threshold for the polynomial library

Every clocked physical occurrence receives an arbitrary CPTP channel.
Only the local diamond deviations are bounded. This also covers the
channel of an approximate implementation with different internal gates.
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


open SignedClock

variable {B : Ports} {O : Type} [Fintype J] [DecidableEq J] [DecidableEq O] [Fintype O]

local notation "D" => jointScripts f hp hk hb
local notation "B₁" => jointRecipes f hp hk hb

theorem coherent_threshold :
    0 < limit (D).slots ∧ ∀ ε : ℝ, 0 < ε →
      ∀ v : Net G₁ J LevelReduction.start B, v.Numbered → v.Timed →
      ∀ read : LevelReduction.Wire B Σp → O,
      let r := depth 1 v.events.length ε
      (B₁).Overhead f.machineTime (D).capacity 1 (min (ε / 2) (1 / 2)) r v ∧
      ((B₁).physical r v).Numbered ∧ ((B₁).physical r v).Timed ∧
      (B₁).CoherentAccuracy Pc r v read (limit (D).slots) ε := by
  refine ⟨limit_pos _, ?_⟩
  intro ε hε v hn ht read
  exact Book.LocalRule.coherent_threshold (c := Pc) (f.joint_rule hp hk hb)
    (f.joint_schedule hp hk hb) f.machineTime_pos (D).capacity_pos
    (D).slots_pos (by decide) v (polynomial_complete v) hn ht read hε

theorem coherent_uniform (v : X → Net G₁ J LevelReduction.start B)
    (hn : ∀ x, (v x).Numbered) (ht : ∀ x, (v x).Timed)
    (read : LevelReduction.Wire B Σp → O) {ε : ℝ} (hε : 0 < ε) :
    let r := depth 1 (Fintype.card J) ε
    ∀ x, (B₁).Overhead f.machineTime (D).capacity 1 (min (ε / 2) (1 / 2)) r (v x) ∧
      (B₁).CoherentAccuracy Pc r (v x) read (limit (D).slots) ε := by
  intro r x
  have h := (f.coherent_threshold hp hk hb).2 ε hε (v x) (hn x) (ht x) read
  dsimp only at h
  rw [(hn x).count] at h
  exact ⟨h.1, h.2.2.2⟩

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
