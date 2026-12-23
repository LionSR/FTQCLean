/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Hardware.Dimension.Digits
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Threshold.BasisGeneral

/-!
# A 17-symbol register on five qubits

Field elements 0 and 1 use constant bit strings. This makes the basis
input literal repetition of each bit, including the dimension change.
All other field elements use their ordinary five low-order bits.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame

open LevelReduction ReversibleArithmetic PolynomialMachine RecoveryFaultSets

noncomputable section

variable {I J : Type}

namespace Thirteen

attribute [local instance] prime

abbrev bit : Ports := Ports.of Bool
abbrev five : Ports := Ports.of (Fin 5)

def digit (x : Bool) : ZMod 17 := if x then 1 else 0

def liftBit : Adapter bit (words LevelReduction.one (fieldPorts 17)) where
  embed := ⟨fun x _ => digit x, by
    intro x y h
    have e := congrFun h ()
    cases x <;> cases y
    · rfl
    · exact absurd e (by decide : (0 : ZMod 17) ≠ 1)
    · exact absurd e (by decide : (1 : ZMod 17) ≠ 0)
    rfl⟩
  fallback := false

def asNat (x : ZMod 17) : ℕ := if x = 1 then 2 ^ 5 - 1 else x.val

theorem asNat_lt (x : ZMod 17) : asNat x < 2 ^ 5 := by
  have h := x.val_lt
  unfold asNat
  split <;> omega

theorem asNat_injective : Function.Injective asNat := by
  intro x y h
  have hx := x.val_lt
  have hy := y.val_lt
  unfold asNat at h
  split at h <;> split at h
  · exact Eq.trans ‹x = 1› (Eq.symm ‹y = 1›)
  · omega
  · omega
  exact ZMod.val_injective _ h

def bitPattern (x : ZMod 17) (i : Fin 5) := (asNat x).testBit i.val

theorem bitPattern_injective : Function.Injective bitPattern := by
  intro x y h
  apply asNat_injective
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 5
  · exact congrFun h ⟨i, hi⟩
  have hp : 2 ^ 5 ≤ (2 : ℕ) ^ i := Nat.pow_le_pow_right (by decide) (le_of_not_gt hi)
  rw [Nat.testBit_lt_two_pow ((asNat_lt x).trans_le hp),
    Nat.testBit_lt_two_pow ((asNat_lt y).trans_le hp)]

def panel : Adapter (fieldPorts 17) (words five bit) where
  embed := ⟨bitPattern, bitPattern_injective⟩
  fallback := (0 : ZMod 17)

theorem panel_digit (x : Bool) (i : Fin 5) : bitPattern (digit x) i = x := by
  cases x
  · change Nat.testBit 0 i.val = false
    exact Nat.zero_testBit _
  change Nat.testBit (2 ^ 5 - 1) i.val = true
  rw [Nat.testBit_two_pow_sub_one, decide_eq_true i.isLt]

end Thirteen

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
