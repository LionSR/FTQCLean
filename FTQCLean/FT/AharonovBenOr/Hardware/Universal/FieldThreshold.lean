/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Hardware.Universal.PolynomialMachineSource
import FTQCLean.FT.AharonovBenOr.Hardware.Universal.Deployment

/-!
# Universal noisy hardware at the field-17 local dimension

The target, source and protected alphabets can all be different. The
source does not need universality. The target needs precisely its given
letters, blanks, discards and single-wire waits.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame

open LevelReduction ReversibleArithmetic PolynomialMachine RecoveryFaultSets

noncomputable section

variable {I J : Type}

theorem polynomial_bounded (p : ℕ) [Fact p.Prime] :
    (polynomialAlphabet p).Bounded 3 := by
  intro g
  refine ⟨?_, polynomial_small p g⟩
  rcases g with ⟨_ | _, _⟩ | g
  · change 0 < max (Fintype.card Unit) (Fintype.card Unit)
    decide
  · change 0 < max (Fintype.card (Option Unit)) (Fintype.card (Option Unit))
    decide
  change 0 < max (Fintype.card (Extra.input g)) (Fintype.card (Extra.output g))
  have h₁ : 0 < Fintype.card LevelReduction.one := by decide
  have h₃ : 0 < Fintype.card three := by decide
  cases g
  · exact lt_max_of_lt_left h₁
  · exact lt_max_of_lt_left h₃
  · exact lt_max_of_lt_right h₁
  · exact lt_max_of_lt_left h₁

open PhysicalClock

namespace Thirteen

attribute [local instance] prime
local instance ug27Inst1 : Nonempty (positionsOf (Fin 13)).Carrier :=
  inferInstanceAs (Nonempty (Fin 13))

attribute [local irreducible] SignedClock.limit

local notation "G₁" => polynomialAlphabet 17
local notation "Q₁" => fieldPorts 17

local notation "Sites" => positionsOf (Fin 13)
local notation "Count" => frame.boundarySlots positive radius Thirteen.single
local notation "Period" => Entrance.cycleTime sourceLoader sourceDecoder frame.machineTime
local notation "Storage" => Entrance.workspace sourceLoader sourceDecoder synchronized.capacity

theorem universal_field (T : Target.SetUp (fieldPorts 17)) (h : T.Valid) :
    ∃ Y : Backend G₁ (Target.alphabet T) sourceLimit, 0 < Y.threshold ∧
      ∀ b : ℕ, ∃ w d : ℕ, 0 < w ∧
      ∀ K : Alphabet (fieldPorts 17), K.Bounded b →
      ∀ (J : Type) (A B : Ports) [Nonempty A] [Nonempty B] (u : Net K J A B),
      u.Timed → ∀ ε : ℝ, 0 < ε →
      ∃ (r : ℕ) (I : Ports) (z : Net (Target.alphabet T) I
        (LevelReduction.region Sites r A) (LevelReduction.region Sites r B)),
        Entrance.Compiled u z (Entrance.repetition Sites r) (sourceDecoder.ballot r B)
          w d (Fintype.card Sites) Count Period Storage
          1 Y.slots Y.ticks Y.width Y.threshold ε := by
  obtain ⟨Y⟩ := Backend.exists_of_valid h (polynomial_bounded 17) sourceLimit_pos
  refine ⟨Y, Y.positive sourceLimit_pos, fun b => ?_⟩
  obtain ⟨_, _, w, d, hw, hs⟩ := universal_source b
  refine ⟨w, d, hw, ?_⟩
  intro K hk J A B _ _ u ht ε he
  obtain ⟨I, v, r, hv⟩ := hs _ hk J A B u ht ε he
  let z := Entrance.physical sourceBook sourceLoader sourceDecoder r v
  let : DecidableEq (Y.compiler.expand z).Live := Classical.typeDecidableEq _
  exact ⟨r, Ports.of (Y.compiler.expand z).Live, Y.execute z, hv.deploy Y sourceLimit_pos⟩

end Thirteen

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
