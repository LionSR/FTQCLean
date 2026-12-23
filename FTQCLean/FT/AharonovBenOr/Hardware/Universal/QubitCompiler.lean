/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Hardware.Universal.RegisterThreshold
import FTQCLean.FT.AharonovBenOr.Hardware.Universal.BinaryInput

/-!
# Universal compilation from mixed qubit gates to noisy qubit hardware

The circuit runs on raw repeated input bits. The fixed hardware
substitution and its positive rate are independent of the source
alphabet, including its arity bound.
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
local instance dx1222Inst1 : Nonempty (positionsOf (Fin 13)).Carrier :=
  inferInstanceAs (Nonempty (Fin 13))

attribute [local irreducible] SignedClock.limit

local notation "G₁" => polynomialAlphabet 17
local notation "Q₁" => fieldPorts 17

local notation "Sites" => positionsOf (Fin 13)
local notation "Count" => frame.boundarySlots positive radius Thirteen.single
local notation "Period" => Entrance.cycleTime sourceLoader sourceDecoder frame.machineTime
local notation "Storage" => Entrance.workspace sourceLoader sourceDecoder synchronized.capacity


local instance dx26one : Nonempty LevelReduction.one.Carrier :=
  inferInstanceAs (Nonempty Unit)
local instance dx26five : Nonempty five.Carrier := inferInstanceAs (Nonempty (Fin 5))

theorem universal_qubits (W : Target.SetUp bit) (h : W.Valid) :
    ∃ Y : Backend (panel.gates G₁) (Target.alphabet W) sourceLimit, 0 < Y.threshold ∧
      ∀ b : ℕ, ∃ w d : ℕ, 0 < w ∧
      ∀ K : Alphabet bit, K.Bounded b →
      ∀ (J : Type) (A B : Ports) [Nonempty A] [Nonempty B] (u : Net K J A B),
      u.Timed → ∀ ε : ℝ, 0 < ε →
      ∃ (r : ℕ) (I : Ports) (z : Net (Target.alphabet W) I (bundle r A) (bundle r B)),
        Entrance.Compiled u z (supply r) (tallyBits r B)
          w d 13 Count Period Storage 5 Y.slots Y.ticks (5 * Y.width) Y.threshold ε := by
  obtain ⟨Y, hy, hall⟩ := universal_registers W h panel
  refine ⟨Y, hy, fun b => ?_⟩
  obtain ⟨w, d, hw, hs⟩ := hall bit LevelReduction.one liftBit b
  refine ⟨w, d, hw, ?_⟩
  intro K hk J A B _ _ u ht ε he
  obtain ⟨r, I, z, hz⟩ := hs K hk J A B u ht ε he
  rw [supply_eq, show Fintype.card LevelReduction.one = 1 by decide,
    show Fintype.card five = 5 by decide, show Fintype.card Sites = 13 by decide,
    Nat.one_mul, Nat.one_mul] at hz
  exact ⟨r, I, z, hz⟩

end Thirteen

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
