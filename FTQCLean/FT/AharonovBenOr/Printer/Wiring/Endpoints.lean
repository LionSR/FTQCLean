/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Printer.Wiring.Processing
import FTQCLean.FT.AharonovBenOr.Printer.Wiring.Budget

/-!
# Both boundary words fit within the closed polynomial running time
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame

open LevelReduction ReversibleArithmetic PolynomialMachine RecoveryFaultSets

noncomputable section

variable {I J : Type}

open PhysicalClock

namespace Thirteen

attribute [local instance] prime jrjoint2321Inst1 jrjoint34one jrjoint34five
attribute [local irreducible] SignedClock.limit

open CircuitCode Turing FinitePrecision.BitTime

local notation "U" => LevelReduction.one
local notation "Sites" => positionsOf (Fin 13)
local notation "Q₁" => fieldPorts 17

variable {K : Alphabet bit} {A B : Ports} (c : ℕ) (a : K.Symbol → Bits)
    (u : Net K J A B) (k : ℕ)

theorem logical_inj (A : Ports) : Function.Injective (@logicalWord A) :=
  symbols_inj (natural_order A)

theorem hardware_inj (r : ℕ) (A : Ports) : Function.Injective (@hardwareWord A r) :=
  symbols_inj (ordered_hardware r A)

theorem logical_length (x : LevelReduction.Wire A bit) :
    (logicalWord x).length = Fintype.card A :=
  symbols_length (natural_order A) x

theorem hardware_length {r : ℕ} (x : LevelReduction.Wire (bundle r A) bit) :
    (hardwareWord r x).length = Fintype.card A * (13 ^ r * 5) :=
  (symbols_length (ordered_hardware r A) x).trans (bundle_card _ _)

theorem input_fits (x : LevelReduction.Wire A bit) :
    (logicalWord x).length ≤ terminalCapacity a c (query u k) := by
  have hp : 0 < 13 ^ levels c (query u k) * 5 := by positivity
  rw [logical_length, terminalCapacity]
  apply le_trans _ (Nat.le_mul_of_pos_right _ hp)
  rw [query_length]
  omega

theorem measurement_fits
    (x : LevelReduction.Wire (bundle (rounds c k u.events.length) B) bit) :
    (hardwareWord _ x).length ≤ terminalCapacity a c (query u k) := by
  rw [hardware_length, terminalCapacity, levels_query]
  apply Nat.mul_le_mul_right
  rw [query_length]
  omega

theorem classical_endpoints (K : Alphabet bit) (a : K.Symbol → Bits) (c : ℕ) :
    ∃ L R : Processor, ∀ {J : Type} {A B : Ports} (u : Net K J A B) (k : ℕ),
      let r := rounds c k u.events.length
      (∀ x : LevelReduction.Wire A bit,
        L.Runs a (query u k) (logicalWord x) (hardwareWord r (supply r x))) ∧
      (∀ y : LevelReduction.Wire (bundle r B) bit,
        R.Runs a (query u k) (hardwareWord r y) (logicalWord (tallyBits r B y))) := by
  obtain ⟨L, hl⟩ := processor a c (before_fast c a)
  obtain ⟨R, hr⟩ := processor a c (after_fast c a)
  refine ⟨L, R, fun {_ _ _} v i => ⟨fun x => ?_, fun y => ?_⟩⟩
  · have h := hl (query v i) _ (input_fits c a v i x)
    rw [before_exact] at h
    exact h
  have h := hr (query v i) _ (measurement_fits c a v i y)
  rw [after_exact] at h
  exact h

end Thirteen

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
