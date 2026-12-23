/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Threshold.ReadThreshold
import FTQCLean.FT.AharonovBenOr.Network.Release.Coherent

/-!
# Coherent noise with physical, recursive readout

Every output-processing location participates in the signed
expansion. The public rate bounds the stabilized trace-norm
deviation of each operation.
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

local instance ou39Inst1 : Nonempty (positionsOf I).Carrier := inferInstanceAs (Nonempty I)

local notation "D₁" => jointScripts f hp hk hb
local notation "P₂" => releaseBook f hp hk hb
local notation "R₂" => releaseReader f hp hk hb

variable {B : Ports} [Nonempty B] {O : Type}
    [Fintype J] [DecidableEq J] [DecidableEq O] [Fintype O]

theorem release_coherent (u : Net G₁ J LevelReduction.start B)
    (hn : u.Numbered) (ht : u.Timed) (g : LevelReduction.Wire B Σp → O)
    {ε : ℝ} (hε : 0 < ε) :
    let r := depth 1 (Release.volume u) ε
    Release.Cost P₂ R₂ f.machineTime (D₁).capacity 1 (min (ε / 2) (1 / 2)) r u ∧
      (Release.physical P₂ R₂ r u).Numbered ∧ (Release.physical P₂ R₂ r u).Timed ∧
      Release.Coherent P₂ R₂ r u g (limit (f.readSlots (D₁).slots)) ε :=
  Release.coherent_threshold P₂ R₂ (c := Pc) (f.release_rule hp hk hb) (f.polynomial_margin hp hk)
    (f.actualReader_correct hp hk _) (f.release_schedule hp hk hb)
    f.machineTime_pos (D₁).capacity_pos (f.slots_pos hp hk hb) (by decide)
    u (polynomial_complete _) hn ht g hε

namespace Thirteen

attribute [local instance] prime
attribute [local irreducible] SignedClock.limit

local instance ou39Inst2 : Nonempty (positionsOf (Fin 13)).Carrier :=
  inferInstanceAs (Nonempty (Fin 13))

def decoderLimit : ℝ := limit (frame.readSlots synchronized.slots)

theorem readout_coherent (u : Net (polynomialAlphabet 17) J LevelReduction.start B)
    (hn : u.Numbered) (ht : u.Timed)
    (g : LevelReduction.Wire B (fieldPorts 17) → O) {ε : ℝ} (hε : 0 < ε) :
    let r := depth 1 (Release.volume u) ε
    0 < decoderLimit ∧
    Release.Cost withReader decoder frame.machineTime synchronized.capacity 1
      (min (ε / 2) (1 / 2)) r u ∧
    (Release.physical withReader decoder r u).Numbered ∧
    (Release.physical withReader decoder r u).Timed ∧
    ∀ η : ℝ, 0 ≤ η → η < decoderLimit →
      ∀ d : PostGate (polynomialAlphabet 17) (Release.Occurrence withReader decoder r u),
        d.Within η →
        let out := Release.measured withReader decoder r u g d.after
        IsProbDist out ∧ statDist out (u.expected g) ≤ ε := by
  intro r
  obtain ⟨ho, hn, ht, h⟩ := frame.release_coherent positive radius Thirteen.single u hn ht g hε
  exact ⟨limit_pos _, ho, hn, ht, fun η hη hr d hd => h η hη hr d.after (hd.close hη)⟩

end Thirteen

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
