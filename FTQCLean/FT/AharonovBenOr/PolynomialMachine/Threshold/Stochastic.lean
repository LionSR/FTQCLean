/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Threshold.Total

/-!
# Physical stochastic threshold over the fixed field of seventeen elements

The same concrete recursive library applies to every timed and
numbered circuit over this alphabet, including internal traces.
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

variable {O : Type} {B : Ports} [Fintype J] [DecidableEq J] [Fintype O] [DecidableEq O]

theorem stochastic_threshold (v : Net (polynomialAlphabet 17) J LevelReduction.start B)
    (hn : v.Numbered) (ht : v.Timed)
    (read : LevelReduction.Wire B (fieldPorts 17) → O) {ε : ℝ} (hε : 0 < ε) :
    let r := depth 1 v.events.length ε
    0 < rate ∧ recipes.Overhead frame.machineTime scripts.capacity 1 ε r v ∧
    Fintype.card (recipes.Occurrence r v) = (recipes.compile r v).events.length ∧
    ∀ (Ω : Type) [Fintype Ω] (law : FaultRecordLaw (recipes.Occurrence r v) Ω),
      (∀ j, law.rates j ≤ rate) →
      ∀ d : Finset (recipes.Occurrence r v) × Ω →
        LevelReduction.Hardware (polynomialAlphabet 17) (sites scripts.slots r J),
      IsProbDist (recipes.measured comparison r v read law d) ∧
        statDist (recipes.measured comparison r v read law d) (v.expected read) ≤ ε :=
  ⟨rate_pos, (frame.machine_total positive radius Thirteen.single).2 ε hε v
    hn ht read⟩

end Thirteen

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
