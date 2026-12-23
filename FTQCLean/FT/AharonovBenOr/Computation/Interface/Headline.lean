/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Interface.Registers
import FTQCLean.FT.AharonovBenOr.Threshold.Backend.UniversalInstallation
import FTQCLean.FT.AharonovBenOr.Hardware.Universal.FiniteThreshold
import FTQCLean.FT.AharonovBenOr.Computation.Digits.Headline

/-!
# Universal noisy hardware with arbitrary finite source dimension and quantum interfaces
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
local instance hardwareSites : Nonempty (positionsOf (Fin 13)).Carrier :=
  inferInstanceAs (Nonempty (Fin 13))

attribute [local irreducible] SignedClock.limit

local notation "G₁" => polynomialAlphabet 17
local notation "Q₁" => fieldPorts 17
local notation "Sites" => positionsOf (Fin 13)
local notation "Count" => frame.boundarySlots positive radius Thirteen.single

/-- The hardware and its constant noise threshold are fixed before
the source dimension and source gates. No basis input or measurement
is required. The boundary maps are ideal comparison channels. -/
theorem theorem14_open_hardware {T : Ports} (V : Alphabet T) (hw : V.UniversalFamily) :
    ∃ (g : Adapter Q₁ (words Q₁ T)) (μ : ℝ), 0 < μ ∧
      ∀ (X : Ports) [Nonempty X], ∃ (a : Adapter X (words X Q₁)),
      ∀ b : ℕ, ∃ (C : Entrance.Budget) (E : Entrance.Polylog),
      ∀ K : Alphabet X, K.Bounded b →
      ∀ (J : Type) (A B : Ports) (u : Net K J A B), u.Timed → ∀ ε : ℝ, 0 < ε →
      ∃ (r : ℕ) (I : Ports) (z : Rows V I
        (grid (LevelReduction.region Sites r (grid A X)) Q₁)
        (grid (LevelReduction.region Sites r (grid B X)) Q₁)),
        C.Holds u z.net u.space ε ∧
        (∀ U : Ports, (Fintype.card (grid (LevelReduction.region Sites r (grid U X)) Q₁) : ℝ)
          ≤ Fintype.card U * E.cost u.events.length ε) ∧
        Seam.Implemented (Seam.encodedPort comparison a g r A)
          (Seam.decodedPort comparison a g r B) z u μ ε := by
  have hd : Nontrivial (fieldPorts 17).Carrier := inferInstanceAs (Nontrivial (ZMod 17))
  obtain ⟨g⟩ := indicator_adapter (fieldPorts 17) T hw.dimension
  obtain ⟨Y⟩ := JointBackend.exists_of_complete (@Nontrivial.to_nonempty T hw.dimension)
    hw.complete (g.bounded (polynomial_bounded 17)) (Seam.accuracyIndex Count 1)
  refine ⟨g, Y.threshold, Y.positive, ?_⟩
  intro X _
  obtain ⟨a⟩ := indicator_adapter X (fieldPorts 17) hd
  refine ⟨a, fun b => ?_⟩
  obtain ⟨w, d, _, all⟩ := machine_complete.libraries (b * Fintype.card X)
  let C := (Entrance.charges w d synchronized.capacity frame.machineTime Count 1 1 1).increase
  let E := (Entrance.charge w d (Fintype.card Sites) 1).increase
  refine ⟨Seam.sourceBill (Seam.expandBill C (Fintype.card Q₁ * Y.width) Y.ticks Y.slots) X,
    Seam.enlargeBill E (Fintype.card X * Fintype.card Q₁), ?_⟩
  intro K hK J A B u ht ε hε
  exact Seam.two_dimensions (frame.full_rule positive radius Thirteen.single)
    (frame.full_aligned positive radius Thirteen.single)
    (frame.full_schedule positive radius Thirteen.single)
    frame.machineTime_pos synchronized.capacity_pos
    (frame.boundary_pos positive radius Thirteen.single)
    (fun _ _ _ z => polynomial_complete z) a g Y (all _ (a.bounded hK)) ht hε

end Thirteen

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
