/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Threshold.Coherent

/-!
# General independent local noise on the thirteen-site simulation

The bound is uniform over actual post-gate channels of a given
diamond radius and over local approximations of the gates themselves.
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

open SignedClock

namespace Thirteen

attribute [local instance] prime

attribute [local irreducible] SignedClock.limit

theorem coherentRate_pos : 0 < (limit synchronized.slots) :=
  limit_pos synchronized.slots

variable {O : Type} {B : Ports} [Fintype J] [DecidableEq J] [Fintype O] [DecidableEq O]

theorem local_approximation (v : Net (polynomialAlphabet 17) J LevelReduction.start B)
    (hn : v.Numbered) (ht : v.Timed)
    (read : LevelReduction.Wire B (fieldPorts 17) → O) {ε : ℝ} (hε : 0 < ε) :
    let r := depth 1 v.events.length ε
    0 < (limit synchronized.slots) ∧
    secured.Overhead frame.machineTime synchronized.capacity 1 (min (ε / 2) (1 / 2)) r v ∧
    (secured.physical r v).Numbered ∧ (secured.physical r v).Timed ∧
    secured.CoherentAccuracy comparison r v read (limit synchronized.slots) ε :=
  ⟨coherentRate_pos,
    (frame.coherent_threshold positive radius Thirteen.single).2 ε hε v hn ht read⟩

theorem general_noise (v : Net (polynomialAlphabet 17) J LevelReduction.start B)
    (hn : v.Numbered) (ht : v.Timed)
    (read : LevelReduction.Wire B (fieldPorts 17) → O) {ε : ℝ} (hε : 0 < ε) :
    let r := depth 1 v.events.length ε
    0 < (limit synchronized.slots) ∧
    secured.Overhead frame.machineTime synchronized.capacity 1 (min (ε / 2) (1 / 2)) r v ∧
    (secured.physical r v).Numbered ∧ (secured.physical r v).Timed ∧
    ∀ η : ℝ, 0 ≤ η → η < (limit synchronized.slots) →
      ∀ d : PostGate (polynomialAlphabet 17) (secured.Occurrence r v), d.Within η →
        let out := secured.executed comparison r v read d.after
        IsProbDist out ∧ statDist out (v.expected read) ≤ ε := by
  intro r
  obtain ⟨hq, ho, hn, ht, h⟩ := local_approximation v hn ht read hε
  exact ⟨hq, ho, hn, ht, fun _ h₀ h₁ _ hd => Book.CoherentAccuracy.post h h₀ h₁ _ hd⟩

end Thirteen

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
