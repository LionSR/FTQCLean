/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Printer.Issue
import FTQCLean.FT.AharonovBenOr.Computation.Printer.Thirteen

/-!
# Theorem 14 for the physical layouts described by the open-channel printer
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

attribute [local irreducible] SignedClock.limit

local notation "G₁" => polynomialAlphabet 17
local notation "Q₁" => fieldPorts 17
local notation "Sites" => positionsOf (Fin 13)

open Turing CircuitCode

/-- The gate printer depends on the finite source alphabet and its
polynomial-time entry names. The target hardware and threshold are
chosen before that source. Quantum interfaces are ideal and explicit.
Every physical realization of the printed table is covered. -/
theorem theorem14_open_file {T : Ports} (V : Alphabet T) (hw : V.UniversalFamily) :
    ∃ (g : Adapter Q₁ (words Q₁ T)) (μ : ℝ), 0 < μ ∧
      ∀ (X : Ports) [Nonempty X], ∃ (a : Adapter X (words X Q₁)),
      ∀ (K : Alphabet X) [Finite K.Symbol], PolySource K →
      ∃ (M : Printer K V) (C : Entrance.Budget) (E : Entrance.Polylog) (c : ℕ),
      ∀ (J : Type) (A B : Ports) (u : Net K J A B), u.Timed → ∀ ε : ℝ, 0 < ε →
        let k := Program.request ε
        let r := rounds c k u.events.length
        (k : ℝ) ≤ 20 * Entrance.logSize u.events.length ε ∧
        ∃ l p, Seam.OpenIssued M C E comparison a g u k r l p μ ε := by
  let _ : Nonempty T := @Nontrivial.to_nonempty T hw.dimension
  obtain ⟨g, μ, hμ, hs⟩ := theorem14_open_polytime V hw
  refine ⟨g, μ, hμ, ?_⟩
  intro X _
  obtain ⟨a, ha⟩ := hs X
  refine ⟨a, ?_⟩
  intro K _ hK
  obtain ⟨M, C, E, c, hm⟩ := ha K hK
  refine ⟨M, C, E, c, ?_⟩
  intro J A B u ht ε he
  have hp := Precision.request he
  obtain ⟨_, _, h⟩ := hm J A B u ht _ _ hp
  exact ⟨hp.log u.events_pos, h.issue⟩

end Thirteen

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
