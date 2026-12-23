/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Threshold.Release

/-!
# Thirteen-site physical decoding and product fault law

Every output block is decoded on hardware and then read by
recursive majority of the final field symbols.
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

namespace Thirteen

open PhysicalClock

attribute [local instance] prime
local instance ou35Inst1 : Nonempty (positionsOf (Fin 13)).Carrier :=
  inferInstanceAs (Nonempty (Fin 13))

def withReader := frame.releaseBook positive radius Thirteen.single
def decoder := frame.releaseReader positive radius Thirteen.single
def decoderRate : ℝ := cap (frame.readSlots synchronized.slots) 1

theorem decoderRate_pos : 0 < decoderRate := cap_pos _ _

variable {O : Type} {B : Ports} [Nonempty B] [Fintype J] [DecidableEq J]
    [Fintype O] [DecidableEq O]

theorem readout_stochastic (u : Net (polynomialAlphabet 17) J LevelReduction.start B)
    (hn : u.Numbered) (ht : u.Timed)
    (g : LevelReduction.Wire B (fieldPorts 17) → O) {ε : ℝ} (hε : 0 < ε) :
    let r := depth 1 (Release.volume u) ε
    0 < decoderRate ∧
    ∃ ho : Release.Cost withReader decoder frame.machineTime synchronized.capacity 1 ε r u,
      Fintype.card (Release.Occurrence withReader decoder r u) =
        (Release.executed withReader decoder r u).events.length ∧
      Release.Accuracy withReader decoder r u ho.timed g decoderRate ε :=
  ⟨decoderRate_pos, frame.release_threshold positive radius Thirteen.single u hn ht g hε⟩

theorem readout_independent (u : Net (polynomialAlphabet 17) J LevelReduction.start B)
    (hn : u.Numbered) (ht : u.Timed)
    (g : LevelReduction.Wire B (fieldPorts 17) → O) {ε : ℝ} (hε : 0 < ε) :
    let r := depth 1 (Release.volume u) ε
    0 < decoderRate ∧
    ∃ ho : Release.Cost withReader decoder frame.machineTime synchronized.capacity 1 ε r u,
      Fintype.card (Release.Occurrence withReader decoder r u) =
        (Release.executed withReader decoder r u).events.length ∧
      ∀ η : ℝ, 0 ≤ η → η < decoderRate →
      ∀ d : ∀ F : Finset (Release.Occurrence withReader decoder r u),
        Release.Joint withReader decoder r u ho.timed F,
      let out := independent η fun F =>
        Release.conditional withReader decoder r u ho.timed g F (d F)
      IsProbDist out ∧ statDist out (u.expected g) ≤ ε := by
  intro r
  obtain ⟨h, ho, he, ha⟩ := readout_stochastic u hn ht g hε
  refine ⟨h, ho, he, ?_⟩
  intro η h₀ h₁
  exact Release.independent _ _ ha h₀ (h₁.le.trans (cap_le_one _ _)) h₁.le

end Thirteen

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
