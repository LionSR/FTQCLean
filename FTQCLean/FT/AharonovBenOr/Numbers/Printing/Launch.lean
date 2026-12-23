/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Numbers.Printing.Adapter
import FTQCLean.FT.AharonovBenOr.Numbers.Printing.ThresholdTime
import FTQCLean.FT.AharonovBenOr.Threshold.RepeatedInput.RepeatedQuditThreshold

/-!
# The protected schedule for a bit-machine output

The first step remaps physical inputs inside the first gate on
each leg. The last step clocks the implementation with both noise
bounds. This definition fixes the rows without an existential
choice of a different schedule.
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
local instance jrjoint1857Inst1 : Nonempty (positionsOf (Fin 13)).Carrier :=
  inferInstanceAs (Nonempty (Fin 13))

attribute [local irreducible] SignedClock.limit

local notation "G₁" => polynomialAlphabet 17
local notation "Q₁" => fieldPorts 17

local notation "Sites" => positionsOf (Fin 13)
local notation "Count" => frame.boundarySlots positive radius Thirteen.single
local notation "Period" => Entrance.cycleTime sourceLoader sourceDecoder frame.machineTime
local notation "Storage" => Entrance.workspace sourceLoader sourceDecoder synchronized.capacity


open Turing CircuitCode FinitePrecision.BitTime

variable {T : Ports} {K W : Alphabet T} {A B I' : Ports} {w d r : ℕ} {ε : ℝ}

def launched [Nonempty A] [Nonempty B] [Nonempty T]
    (g : Adapter Q₁ (words Q₁ T)) (a : Adapter T (words T Q₁))
    (Y : JointBackend (InputMap.alphabet (g.gates G₁)) W Count)
    (u : Net K J A B) (v : Net G₁ I' (grid A T) (grid B T))
    (h : Entrance.Simulation sourceBook sourceLoader sourceDecoder (a.expand u)
      v w d frame.machineTime synchronized.capacity r sourceRate sourceLimit ε) :=
  let z := g.expand (Entrance.physical sourceBook sourceLoader sourceDecoder r v)
  (Y.clock (z.primeInputs (Entrance.selection Sites r A a g))
    ((Net.prime_timed _ _).mpr ((g.timed _).mpr h.clock))
    (by rw [Net.prime_events, g.events]; exact h.packed.once)).rows

theorem deployed [Nonempty A] [Nonempty B] [Nonempty T]
    (g : Adapter Q₁ (words Q₁ T)) (a : Adapter T (words T Q₁))
    (Y : JointBackend (InputMap.alphabet (g.gates G₁)) W Count)
    (u : Net K J A B) (v : Net G₁ I' (grid A T) (grid B T))
    (h : Entrance.Simulation sourceBook sourceLoader sourceDecoder (a.expand u)
      v w d frame.machineTime synchronized.capacity r sourceRate sourceLimit ε) (he : 0 < ε) :
    Entrance.JointCompiled u (launched g a Y u v h) (Entrance.copies Sites T Q₁ r)
      (readQudits g a r B) w d (Fintype.card Sites) Count Period Storage
      (Fintype.card T * Fintype.card Q₁) Y.slots Y.ticks
      (Fintype.card T * (Fintype.card Q₁ * Y.width)) Y.threshold ε := by
  unfold launched readQudits
  exact h.deploy_copies (c := polynomialCoding frame positive radius)
    (frame.full_rule positive radius Thirteen.single) (frame.polynomial_margin positive radius)
    (frame.full_writes positive radius Thirteen.single)
    (frame.full_correct positive radius Thirteen.single)
    (frame.full_aligned positive radius Thirteen.single) (polynomial_complete _) he Y _

end Thirteen

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
