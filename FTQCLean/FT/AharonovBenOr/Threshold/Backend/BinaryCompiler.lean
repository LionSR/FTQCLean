/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Threshold.Backend.RegisterThreshold
import FTQCLean.FT.AharonovBenOr.Hardware.Universal.QubitThreshold

/-!
# A single qubit circuit for both error models

Inputs are repeated physical bits. A fixed positive threshold and
fixed polynomial factors suffice for all bounded mixed source gates.
The exposed joint draw contains only live occurrence numbers.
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
local instance jrjoint2383Inst1 : Nonempty (positionsOf (Fin 13)).Carrier :=
  inferInstanceAs (Nonempty (Fin 13))

attribute [local irreducible] SignedClock.limit

local notation "G₁" => polynomialAlphabet 17
local notation "Q₁" => fieldPorts 17

local notation "Sites" => positionsOf (Fin 13)
local notation "Count" => frame.boundarySlots positive radius Thirteen.single
local notation "Period" => Entrance.cycleTime sourceLoader sourceDecoder frame.machineTime
local notation "Storage" => Entrance.workspace sourceLoader sourceDecoder synchronized.capacity

local instance jrjoint34one : Nonempty LevelReduction.one.Carrier :=
  inferInstanceAs (Nonempty Unit)
local instance jrjoint34five : Nonempty five.Carrier := inferInstanceAs (Nonempty (Fin 5))

theorem joint_qubits_of_complete (W : Alphabet bit) (h : Script.Complete W) :
    ∃ Y : JointBackend (panel.gates G₁) W Count, 0 < Y.threshold ∧
      ∀ b : ℕ, ∃ w d : ℕ, 0 < w ∧
      ∀ K : Alphabet bit, K.Bounded b →
      ∀ (J : Type) (A B : Ports) [Nonempty A] [Nonempty B] (u : Net K J A B),
      u.Timed → ∀ ε : ℝ, 0 < ε →
      ∃ (r : ℕ) (I : Ports) (z : Rows W I (bundle r A) (bundle r B)),
        Entrance.JointCompiled u z (supply r) (tallyBits r B)
          w d 13 Count Period Storage 5 Y.slots Y.ticks (5 * Y.width) Y.threshold ε := by
  obtain ⟨Y, hy, hall⟩ := joint_registers_of_complete W ⟨false⟩ h panel
  refine ⟨Y, hy, fun b => ?_⟩
  obtain ⟨w, d, hw, hs⟩ := hall bit LevelReduction.one liftBit b
  refine ⟨w, d, hw, ?_⟩
  intro K hk J A B _ _ u ht ε he
  obtain ⟨r, I, z, hz⟩ := hs K hk J A B u ht ε he
  rw [supply_eq, show Fintype.card LevelReduction.one = 1 by decide,
    show Fintype.card five = 5 by decide, show Fintype.card Sites = 13 by decide,
    Nat.one_mul, Nat.one_mul] at hz
  exact ⟨r, I, z, hz⟩

theorem joint_mixed_of_complete (W : Alphabet bit) (hw : Script.Complete W) :
    ∃ q : ℝ, 0 < q ∧ ∀ b : ℕ, ∃ C : Entrance.Budget,
      ∀ K : Alphabet bit, K.Bounded b →
      ∀ (J : Type) (A B : Ports) [Nonempty A] [Nonempty B] (u : Net K J A B),
      u.Timed → ∀ ε : ℝ, 0 < ε →
      ∃ (r : ℕ) (I : Ports) (z : Rows W I (bundle r A) (bundle r B)),
        z.net.events.Nodup ∧ z.net.Timed ∧ C.Holds u z.net u.space ε ∧
        ∀ (x : LevelReduction.Wire A bit) (O : Type) [Fintype O] [DecidableEq O]
          (f : LevelReduction.Wire B bit → O),
          z.Accurate (supply r x) (f ∘ tallyBits r B) (Entrance.expected u x f) q (ε / 2) ∧
          z.net.LocalOutput (supply r x) (f ∘ tallyBits r B) (Entrance.expected u x f) q
            (ε / 2) := by
  obtain ⟨Y, hy, hs⟩ := joint_qubits_of_complete W hw
  refine ⟨Y.threshold, hy, fun b => ?_⟩
  obtain ⟨w, d, _, hall⟩ := hs b
  refine ⟨(Entrance.charges w d Storage Period Count (5 * Y.width) Y.ticks Y.slots).increase, ?_⟩
  intro K hk J A B _ _ u ht ε he
  obtain ⟨r, I, z, hz⟩ := hall K hk J A B u ht (ε / 2) (by positivity)
  exact ⟨r, I, z, hz.once, hz.timed, (hz.cost.budget (by positivity)).half he, hz.robust⟩

theorem joint_qubits (W : Target.SetUp bit) (h : W.Valid) :
    ∃ Y : JointBackend (panel.gates G₁) (Target.alphabet W) Count, 0 < Y.threshold ∧
      ∀ b : ℕ, ∃ w d : ℕ, 0 < w ∧
      ∀ K : Alphabet bit, K.Bounded b →
      ∀ (J : Type) (A B : Ports) [Nonempty A] [Nonempty B] (u : Net K J A B),
      u.Timed → ∀ ε : ℝ, 0 < ε →
      ∃ (r : ℕ) (I : Ports) (z : Rows (Target.alphabet W) I (bundle r A) (bundle r B)),
        Entrance.JointCompiled u z (supply r) (tallyBits r B)
          w d 13 Count Period Storage 5 Y.slots Y.ticks (5 * Y.width) Y.threshold ε :=
  joint_qubits_of_complete _ (Target.complete W h)

theorem joint_mixed (W : Target.SetUp bit) (hw : W.Valid) :
    ∃ q : ℝ, 0 < q ∧ ∀ b : ℕ, ∃ C : Entrance.Budget,
      ∀ K : Alphabet bit, K.Bounded b →
      ∀ (J : Type) (A B : Ports) [Nonempty A] [Nonempty B] (u : Net K J A B),
      u.Timed → ∀ ε : ℝ, 0 < ε →
      ∃ (r : ℕ) (I : Ports) (z : Rows (Target.alphabet W) I (bundle r A) (bundle r B)),
        z.net.events.Nodup ∧ z.net.Timed ∧ C.Holds u z.net u.space ε ∧
        ∀ (x : LevelReduction.Wire A bit) (O : Type) [Fintype O] [DecidableEq O]
          (f : LevelReduction.Wire B bit → O),
          z.Accurate (supply r x) (f ∘ tallyBits r B) (Entrance.expected u x f) q (ε / 2) ∧
          z.net.LocalOutput (supply r x) (f ∘ tallyBits r B) (Entrance.expected u x f) q
            (ε / 2) :=
  joint_mixed_of_complete _ (Target.complete W hw)

end Thirteen

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
