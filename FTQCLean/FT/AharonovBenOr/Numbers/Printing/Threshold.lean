/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Numbers.Printing.Entrance
import FTQCLean.FT.AharonovBenOr.Hardware.Universal.PolynomialMachineSource

/-!
# The very same printed field translation feeds both checked noise models

The output of the machine here is the pre-protection translation.
The theorem states the physical bounds and noisy execution on the
recursive protection of this exact output.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame

noncomputable section

open LevelReduction ReversibleArithmetic PolynomialMachine RecoveryFaultSets
open Turing CircuitCode

variable {I J : Type}

open PhysicalClock

namespace Thirteen

attribute [local instance] prime
local instance algSites : Nonempty (positionsOf (Fin 13)).Carrier :=
  inferInstanceAs (Nonempty (Fin 13))

attribute [local irreducible] SignedClock.limit

local notation "G₁" => polynomialAlphabet 17
local notation "Q₁" => fieldPorts 17

variable {K : Alphabet (fieldPorts 17)} {w d : ℕ} {A B : Ports}

theorem protect_printed [Nonempty A] [Nonempty B] (R : Bank K G₁ w d)
    (u : Net K J A B) (ht : u.Timed) {ε : ℝ} (hp : 0 < ε) :
    ∃ (I : Ports) (v : Net G₁ I A B) (r : ℕ),
      R.run (localBits u.events.length (min ε 1), encode u) = encode v ∧
      Entrance.Simulation sourceBook sourceLoader sourceDecoder u v (work w d) d
        frame.machineTime synchronized.capacity r sourceRate sourceLimit ε := by
  have he : 0 < min ε 1 := lt_min hp zero_lt_one
  obtain ⟨I, v, hv, hv'⟩ := R.entrance u ht he
  obtain ⟨hc, _, hj⟩ := frame.full_stochastic positive radius Thirteen.single v
    hv.numbered hv.timed (show 0 < min ε 1 / 2 / 2 by positivity)
  obtain ⟨_, _, _, hl⟩ := frame.full_coherent positive radius Thirteen.single v
    hv.numbered hv.timed (show 0 < min ε 1 / 2 by positivity)
  exact ⟨I, v, _, hv', Entrance.simulation sourceBook sourceLoader sourceDecoder hp hv
    (frame.boundary_pos positive radius Thirteen.single) frame.machineTime_pos
    synchronized.capacity_pos hc hj hl⟩

end Thirteen

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
