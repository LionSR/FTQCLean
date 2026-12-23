/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Threshold.Backend.RegisterThreshold
import FTQCLean.FT.AharonovBenOr.Hardware.Universal.FiniteThreshold

/-!
# Recorded stochastic and local diamond thresholds for finite registers

Both dimension-changing encoders are constructed. For unequal
dimensions the physical input is a specified repeated register
encoding. The readout decodes the same digits after the timed vote.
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
local instance jrjoint1758Inst1 : Nonempty (positionsOf (Fin 13)).Carrier :=
  inferInstanceAs (Nonempty (Fin 13))

attribute [local irreducible] SignedClock.limit

local notation "G₁" => polynomialAlphabet 17
local notation "Q₁" => fieldPorts 17

local notation "Sites" => positionsOf (Fin 13)
local notation "Count" => frame.boundarySlots positive radius Thirteen.single
local notation "Period" => Entrance.cycleTime sourceLoader sourceDecoder frame.machineTime
local notation "Storage" => Entrance.workspace sourceLoader sourceDecoder synchronized.capacity

theorem joint_finite {T : Ports} (W : Target.SetUp T) (hw : W.Valid) :
    ∃ (g : Adapter Q₁ (words Q₁ T)) (q : ℝ), 0 < q ∧
      ∀ (X : Ports) [Nonempty X], ∃ a : Adapter X (words X Q₁),
      ∀ b : ℕ, ∃ C : Entrance.Budget,
      ∀ K : Alphabet X, K.Bounded b →
      ∀ (J : Type) (A B : Ports) [Nonempty A] [Nonempty B] (u : Net K J A B),
      u.Timed → ∀ ε : ℝ, 0 < ε →
      ∃ (r : ℕ) (I : Ports) (z : Rows (Target.alphabet W) I
        (grid (LevelReduction.region Sites r (grid A X)) Q₁)
        (grid (LevelReduction.region Sites r (grid B X)) Q₁)),
        z.net.events.Nodup ∧ z.net.Timed ∧ C.Holds u z.net u.space ε ∧
        ∀ (x : LevelReduction.Wire A X) (O : Type) [Fintype O] [DecidableEq O]
          (f : LevelReduction.Wire B X → O),
          let x' := g.load (Entrance.repetition Sites r (a.load x))
          let f' := f ∘ a.read ∘ sourceDecoder.ballot r (grid B X) ∘ g.read
          z.Accurate x' f' (Entrance.expected u x f) q (ε / 2) ∧
          z.net.LocalOutput x' f' (Entrance.expected u x f) q (ε / 2) := by
  have hd : Nontrivial (fieldPorts 17).Carrier := inferInstanceAs (Nontrivial (ZMod 17))
  obtain ⟨g⟩ := indicator_adapter (fieldPorts 17) T hw.alphabet_size
  obtain ⟨Y, hy, hs⟩ := joint_registers W hw g
  refine ⟨g, Y.threshold, hy, ?_⟩
  intro X _
  obtain ⟨a⟩ := indicator_adapter X (fieldPorts 17) hd
  refine ⟨a, fun b => ?_⟩
  obtain ⟨w, d, _, hall⟩ := hs X X a b
  let l := Fintype.card X * (Fintype.card (fieldPorts 17) * Y.width)
  refine ⟨(Entrance.charges w d Storage Period Count l Y.ticks Y.slots).increase, ?_⟩
  intro K hk J A B _ _ u ht ε he
  obtain ⟨r, I, z, hz⟩ := hall K hk J A B u ht (ε / 2) (by positivity)
  exact ⟨r, I, z, hz.once, hz.timed, (hz.cost.budget (by positivity)).half he, hz.robust⟩
end Thirteen

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
