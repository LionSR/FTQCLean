/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Threshold.RepeatedInput.RepeatedRegisterThreshold
import FTQCLean.FT.AharonovBenOr.Hardware.Universal.FiniteThreshold

/-!
# Repeated qudit inputs for bounded mixed sources

Both digit maps and the complete library are obtained before the
source computation. Space scales from the source peak.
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
local instance rcqudit1716Inst1 : Nonempty (positionsOf (Fin 13)).Carrier :=
  inferInstanceAs (Nonempty (Fin 13))

attribute [local irreducible] SignedClock.limit

local notation "G₁" => polynomialAlphabet 17
local notation "Q₁" => fieldPorts 17

local notation "Sites" => positionsOf (Fin 13)
local notation "Count" => frame.boundarySlots positive radius Thirteen.single
local notation "Period" => Entrance.cycleTime sourceLoader sourceDecoder frame.machineTime
local notation "Storage" => Entrance.workspace sourceLoader sourceDecoder synchronized.capacity

theorem repeated_mixed_of_complete {T : Ports} (W : Alphabet T) (hn : Nontrivial T)
    (hw : Script.Complete W) :
    ∃ (g : Adapter Q₁ (words Q₁ T)) (a : Adapter T (words T Q₁)) (q : ℝ), 0 < q ∧
      ∀ b : ℕ, ∃ C : Entrance.Budget,
      ∀ K : Alphabet T, K.Bounded b →
      ∀ (J : Type) (A B : Ports) [Nonempty A] [Nonempty B] (u : Net K J A B),
      u.Timed → ∀ ε : ℝ, 0 < ε →
      ∃ (r : ℕ) (I : Ports) (z : Rows W I
        (grid (LevelReduction.region Sites r (grid A T)) Q₁)
        (grid (LevelReduction.region Sites r (grid B T)) Q₁)),
        z.net.events.Nodup ∧ z.net.Timed ∧ C.Holds u z.net u.space ε ∧
        ∀ (x : LevelReduction.Wire A T) (O : Type) [Fintype O] [DecidableEq O]
          (f : LevelReduction.Wire B T → O),
          let x' := Entrance.copies Sites T Q₁ r x
          let f' := f ∘ a.read ∘ sourceDecoder.ballot r (grid B T) ∘ g.read
          z.Accurate x' f' (Entrance.expected u x f) q (ε / 2) ∧
          z.net.LocalOutput x' f' (Entrance.expected u x f) q (ε / 2) := by
  have hd : Nontrivial (fieldPorts 17).Carrier := inferInstanceAs (Nontrivial (ZMod 17))
  obtain ⟨g⟩ := indicator_adapter (fieldPorts 17) T hn
  let : Nonempty T := @Nontrivial.to_nonempty T hn
  obtain ⟨Y, hy, hs⟩ := repeated_registers_of_complete W inferInstance hw g
  obtain ⟨a⟩ := indicator_adapter T (fieldPorts 17) hd
  refine ⟨g, a, Y.threshold, hy, fun b => ?_⟩
  obtain ⟨w, d, _, hall⟩ := hs T a b
  let l := Fintype.card T * (Fintype.card (fieldPorts 17) * Y.width)
  refine ⟨(Entrance.charges w d Storage Period Count l Y.ticks Y.slots).increase, ?_⟩
  intro K hk J A B _ _ u ht ε he
  obtain ⟨r, I, z, hz⟩ := hall K hk J A B u ht (ε / 2) (by positivity)
  exact ⟨r, I, z, hz.once, hz.timed, (hz.cost.budget (by positivity)).half he, hz.robust⟩

theorem repeated_mixed {T : Ports} (W : Alphabet T) (hw : W.UniversalFamily) :
    ∃ (g : Adapter Q₁ (words Q₁ T)) (a : Adapter T (words T Q₁)) (q : ℝ), 0 < q ∧
      ∀ b : ℕ, ∃ C : Entrance.Budget,
      ∀ K : Alphabet T, K.Bounded b →
      ∀ (J : Type) (A B : Ports) [Nonempty A] [Nonempty B] (u : Net K J A B),
      u.Timed → ∀ ε : ℝ, 0 < ε →
      ∃ (r : ℕ) (I : Ports) (z : Rows W I
        (grid (LevelReduction.region Sites r (grid A T)) Q₁)
        (grid (LevelReduction.region Sites r (grid B T)) Q₁)),
        z.net.events.Nodup ∧ z.net.Timed ∧ C.Holds u z.net u.space ε ∧
        ∀ (x : LevelReduction.Wire A T) (O : Type) [Fintype O] [DecidableEq O]
          (f : LevelReduction.Wire B T → O),
          let x' := Entrance.copies Sites T Q₁ r x
          let f' := f ∘ a.read ∘ sourceDecoder.ballot r (grid B T) ∘ g.read
          z.Accurate x' f' (Entrance.expected u x f) q (ε / 2) ∧
          z.net.LocalOutput x' f' (Entrance.expected u x f) q (ε / 2) :=
  repeated_mixed_of_complete W hw.dimension hw.complete

end Thirteen

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
