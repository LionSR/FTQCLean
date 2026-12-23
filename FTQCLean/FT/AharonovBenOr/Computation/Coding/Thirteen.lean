/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Coding.Outputs
import FTQCLean.FT.AharonovBenOr.Hardware.Universal.PolynomialMachineSource

/-!
# The concrete thirteen-site open-channel compiler
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame

noncomputable section

open LevelReduction ReversibleArithmetic PolynomialMachine RecoveryFaultSets
open LevelReduction.ComputationCode

variable {I J O : Type} {A B : Ports} {r : ℕ} {ε μ : ℝ}

namespace Thirteen

attribute [local instance] prime
local instance siteWitness : Nonempty (positionsOf (Fin 13)).Carrier :=
  inferInstanceAs (Nonempty (Fin 13))

attribute [local irreducible] SignedClock.limit

local notation "G₁" => polynomialAlphabet 17
local notation "Q₁" => fieldPorts 17
local notation "Sites" => positionsOf (Fin 13)
local notation "Count" => frame.boundarySlots positive radius Thirteen.single

def channelRate : ℝ := Seam.strength Count 1

theorem channelRate_pos : 0 < channelRate := Seam.strength_pos _ _

/-- This witness uses the installed polynomial machine, its actual
column gates and its local recovery. It accepts a quantum input
through the recursive code and returns a quantum output for comparison
in that code. The comparison and encoder are ideal interfaces. -/
theorem theorem14_open :
    0 < channelRate ∧ ∀ b : ℕ, ∃ (C : Entrance.Budget) (E : Entrance.Polylog),
    ∀ K : Alphabet Q₁, K.Bounded b →
    ∀ (J : Type) (A B : Ports) (u : Net K J A B), u.Timed → ∀ ε : ℝ, 0 < ε →
    ∃ (r : ℕ) (I : Ports) (z : Rows G₁ I
        (LevelReduction.region Sites r A) (LevelReduction.region Sites r B)),
      C.Holds u z.net u.space ε ∧
      (∀ X : Ports, (Fintype.card (LevelReduction.region Sites r X) : ℝ) ≤
        Fintype.card X * E.cost u.events.length ε) ∧
      Seam.Channel (comparison.load r A) (comparison.unpack r B) z u channelRate ε := by
  refine ⟨channelRate_pos, fun b => ?_⟩
  obtain ⟨w, d, _, all⟩ := machine_complete.libraries b
  let C := (Entrance.charges w d synchronized.capacity frame.machineTime Count 1 1 1).increase
  let E := (Entrance.charge w d (Fintype.card Sites) 1).increase
  refine ⟨C, E, ?_⟩
  intro K hK J A B u ht ε hε
  exact Seam.synthesize (frame.full_rule positive radius Thirteen.single)
    (frame.full_aligned positive radius Thirteen.single)
    (frame.full_schedule positive radius Thirteen.single)
    frame.machineTime_pos synchronized.capacity_pos
    (frame.boundary_pos positive radius Thirteen.single)
    (fun _ _ _ z => polynomial_complete z) (all K hK) ht hε

end Thirteen

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
