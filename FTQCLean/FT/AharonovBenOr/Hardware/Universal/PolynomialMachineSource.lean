/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Threshold.BasisGeneral
import FTQCLean.FT.AharonovBenOr.Hardware.Universal.PolynomialMachineMenu
import FTQCLean.FT.AharonovBenOr.Compiler.Circuit.CompilerSimulation

/-!
# Universal source circuits on the field-17 machine

The size and space constants depend only on the source arity bound.
The two positive thresholds are independent of that bound. The same
translation handles every input, reported observable and noise realization.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame

open LevelReduction ReversibleArithmetic PolynomialMachine RecoveryFaultSets

noncomputable section

variable {I J : Type}

open PhysicalClock

namespace Thirteen

attribute [local instance] prime
local instance cp13Inst1 : Nonempty (positionsOf (Fin 13)).Carrier :=
  inferInstanceAs (Nonempty (Fin 13))

attribute [local irreducible] SignedClock.limit

local notation "G₁" => polynomialAlphabet 17
local notation "Q₁" => fieldPorts 17

theorem universal_source (b : ℕ) :
    0 < sourceRate ∧ 0 < sourceLimit ∧
    ∃ w d : ℕ, 0 < w ∧
      ∀ (K : Alphabet (fieldPorts 17)), K.Bounded b →
      ∀ (J : Type) (A B : Ports) [Nonempty A] [Nonempty B] (u : Net K J A B),
      u.Timed → ∀ ε : ℝ, 0 < ε →
      ∃ (I : Ports) (v : Net G₁ I A B) (r : ℕ),
        Entrance.Simulation sourceBook sourceLoader sourceDecoder u v w d
          frame.machineTime synchronized.capacity r sourceRate sourceLimit ε := by
  obtain ⟨w, d, hw, h⟩ := machine_complete.libraries b
  refine ⟨sourceRate_pos, sourceLimit_pos, w, d, hw, ?_⟩
  intro K hk J A B _ _ u ht ε hp
  have he : 0 < min ε 1 := lt_min hp zero_lt_one
  obtain ⟨I, v, hv⟩ := Entrance.translate (h K hk) u ht he
  obtain ⟨hc, _, hj⟩ := frame.full_stochastic positive radius Thirteen.single v
    hv.numbered hv.timed (show 0 < min ε 1 / 2 / 2 by positivity)
  obtain ⟨_, _, _, hl⟩ := frame.full_coherent positive radius Thirteen.single v
    hv.numbered hv.timed (show 0 < min ε 1 / 2 by positivity)
  exact ⟨I, v, _, Entrance.simulation sourceBook sourceLoader sourceDecoder hp hv
    (frame.boundary_pos positive radius Thirteen.single) frame.machineTime_pos
    synchronized.capacity_pos hc hj hl⟩

end Thirteen

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
