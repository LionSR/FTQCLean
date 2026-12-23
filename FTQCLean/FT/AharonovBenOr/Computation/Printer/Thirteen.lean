/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Printer.Build
import FTQCLean.FT.AharonovBenOr.Computation.Interface.Headline
import FTQCLean.FT.AharonovBenOr.Numbers.Printing.ComputableAdapter
import FTQCLean.FT.AharonovBenOr.Printer.File.Mixed

/-!
# An actual polynomial-time printer for open channels on universal noisy hardware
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
local instance printerSites : Nonempty (positionsOf (Fin 13)).Carrier :=
  inferInstanceAs (Nonempty (Fin 13))

attribute [local irreducible] SignedClock.limit

local notation "G₁" => polynomialAlphabet 17
local notation "Q₁" => fieldPorts 17
local notation "Sites" => positionsOf (Fin 13)
local notation "Count" => frame.boundarySlots positive radius Thirteen.single

open Turing CircuitCode

theorem theorem14_open_polytime {T : Ports} (V : Alphabet T) (hw : V.UniversalFamily) :
    ∃ (g : Adapter Q₁ (words Q₁ T)) (μ : ℝ), 0 < μ ∧
      ∀ (X : Ports) [Nonempty X], ∃ (a : Adapter X (words X Q₁)),
      ∀ (K : Alphabet X) [Finite K.Symbol], PolySource K →
      ∃ (M : Printer K V) (C : Entrance.Budget) (E : Entrance.Polylog) (c : ℕ),
      ∀ (J : Type) (A B : Ports) (u : Net K J A B), u.Timed →
      ∀ (k : ℕ) (ε : ℝ), Precision k ε →
        let r := rounds c k u.events.length
        ∃ (I : Ports) (z : Rows V I
          (grid (LevelReduction.region Sites r (grid A X)) Q₁)
          (grid (LevelReduction.region Sites r (grid B X)) Q₁)),
          Seam.OpenOutput M C E comparison a g u k r z μ ε := by
  have hd : Nontrivial (fieldPorts 17).Carrier := inferInstanceAs (Nontrivial (ZMod 17))
  obtain ⟨g⟩ := indicator_adapter (fieldPorts 17) T hw.dimension
  obtain ⟨Y⟩ := JointBackend.exists_of_complete (@Nontrivial.to_nonempty T hw.dimension)
    hw.complete (g.bounded (polynomial_bounded 17)) (Seam.accuracyIndex Count 1)
  refine ⟨g, Y.threshold, Y.positive, ?_⟩
  intro X _
  obtain ⟨a⟩ := indicator_adapter X (fieldPorts 17) hd
  refine ⟨a, ?_⟩
  intro K _ hK
  let : Finite (a.gates K).Symbol := inferInstanceAs (Finite K.Symbol)
  obtain ⟨w, d, _, ⟨N⟩⟩ := installed_poly_bank (hK.gates a)
  let c := installation (work w d) d
  obtain ⟨M, hm⟩ := open_machine a g N sourceBook Y.compiler c
  let C := Seam.printedBill c (work w d) d synchronized.capacity frame.machineTime Count
    (Fintype.card Q₁) Y.width Y.ticks Y.slots X
  let E := Seam.printedRegister c (work w d) d (Fintype.card Sites) (Fintype.card X)
    (Fintype.card Q₁)
  refine ⟨M, C, E, c, ?_⟩
  intro J A B u ht k ε he
  exact Seam.printed_open (frame.full_rule positive radius Thirteen.single)
    (frame.full_aligned positive radius Thirteen.single)
    (frame.full_schedule positive radius Thirteen.single)
    frame.machineTime_pos synchronized.capacity_pos
    (frame.boundary_pos positive radius Thirteen.single)
    (fun _ _ _ z => polynomial_complete z) a g Y N M hm ht he

end Thirteen

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
