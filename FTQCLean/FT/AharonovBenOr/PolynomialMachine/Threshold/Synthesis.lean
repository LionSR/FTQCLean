/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Threshold.General
import FTQCLean.FT.AharonovBenOr.Network.Implementation.CompiledAccuracy

/-!
# Transfer between gate sets through the thirteen-site library

The target gate set is fixed before the input or accuracy. Its local
implementation needs one constant tolerance. The source compiler is
used at inverse-volume precision.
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

variable {K H : Alphabet (fieldPorts 17)} {s₀ t₀ w₀ s₁ t₁ w₁ : ℕ} {μ ε : ℝ}
    {O : Type} {B : Ports} [DecidableEq J] [Fintype O] [DecidableEq O]

theorem translated_noise {U : Implementation (polynomialAlphabet 17) H s₁}
    (hu : U.Fits t₁ w₁) (he : U.Approximates μ)
    (hμ : 0 ≤ μ) (hq : μ < limit synchronized.slots)
    (u : Net K J LevelReduction.start B) (hn : u.events.Nodup) (ht : u.Timed)
    (read : LevelReduction.Wire B (fieldPorts 17) → O) (hε : 0 < ε)
    {L : Implementation K (polynomialAlphabet 17) s₀} (hl : L.Fits t₀ w₀)
    (ha : L.Approximates (sourceTolerance u.events.length ε)) :
    let r := depth 1 (L.compile u).events.length (ε / 2)
    let z := secured.translate L U r u
    0 < reducedRate (limit synchronized.slots) μ s₁ ∧
      z.TranslationCost u s₀ t₀ w₀ s₁ t₁ w₁ synchronized.slots
        frame.machineTime synchronized.capacity 1 (min (ε / 2 / 2) (1 / 2)) ∧
      z.Reliable (read ∘ comparison.outcome r B) (u.expected read)
        (reducedRate (limit synchronized.slots) μ s₁) ε :=
  Book.LocalRule.translation (c := comparison) (frame.joint_rule positive radius Thirteen.single)
    ready frame.machineTime_pos synchronized.capacity_pos synchronized.slots_pos (by decide)
    hu he hμ hq u hn ht hl ha (polynomial_complete _) read hε

end Thirteen

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
