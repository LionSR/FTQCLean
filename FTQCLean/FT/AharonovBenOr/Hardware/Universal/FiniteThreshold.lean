/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Hardware.Universal.RegisterThreshold
import FTQCLean.FT.AharonovBenOr.Hardware.Universal.Variation

/-!
# Universal targets of any finite local dimension

Both register embeddings are constructed. The input convention here
is deterministic digit preparation, with the repeated-bit convention
given separately for qubits.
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
local instance dx2095Inst1 : Nonempty (positionsOf (Fin 13)).Carrier :=
  inferInstanceAs (Nonempty (Fin 13))

attribute [local irreducible] SignedClock.limit

local notation "G₁" => polynomialAlphabet 17
local notation "Q₁" => fieldPorts 17

local notation "Sites" => positionsOf (Fin 13)
local notation "Count" => frame.boundarySlots positive radius Thirteen.single
local notation "Period" => Entrance.cycleTime sourceLoader sourceDecoder frame.machineTime
local notation "Storage" => Entrance.workspace sourceLoader sourceDecoder synchronized.capacity


theorem indicator_adapter (X T : Ports) [Nonempty X] (ht : Nontrivial T) :
    Nonempty (Adapter X (words X T)) := by
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨u, v, h⟩ := ht.exists_pair_ne
  refine ⟨⟨⟨fun y i => if i = y then u else v, ?_⟩, x⟩⟩
  intro y z he
  by_contra hn
  have hi := congrFun he y
  change (if y = y then u else v) = (if y = z then u else v) at hi
  rw [ite_eq_left rfl, ite_eq_right hn] at hi
  exact h hi

theorem theorem14_finite {T : Ports} (W : Target.SetUp T) (hw : W.Valid) :
    ∃ (g : Adapter Q₁ (words Q₁ T)) (q : ℝ), 0 < q ∧
      ∀ (X : Ports) [Nonempty X], ∃ a : Adapter X (words X Q₁),
      ∀ b : ℕ, ∃ C : Entrance.Budget,
      ∀ K : Alphabet X, K.Bounded b →
      ∀ (J : Type) (A B : Ports) [Nonempty A] [Nonempty B] (u : Net K J A B),
      u.Timed → ∀ ε : ℝ, 0 < ε →
      ∃ (r : ℕ) (I : Ports) (z : Net (Target.alphabet W) I
        (grid (LevelReduction.region Sites r (grid A X)) Q₁)
        (grid (LevelReduction.region Sites r (grid B X)) Q₁)),
        z.Numbered ∧ z.Timed ∧ C.Holds u z u.space ε ∧
        ∀ (x : LevelReduction.Wire A X) (O : Type) [Fintype O] [DecidableEq O]
          (f : LevelReduction.Wire B X → O),
          z.LocalOutput (g.load (Entrance.repetition Sites r (a.load x)))
            (f ∘ a.read ∘ sourceDecoder.ballot r (grid B X) ∘ g.read)
            (Entrance.expected u x f) q (ε / 2) := by
  have hd : Nontrivial (fieldPorts 17).Carrier := inferInstanceAs (Nontrivial (ZMod 17))
  obtain ⟨g⟩ := indicator_adapter (fieldPorts 17) T hw.alphabet_size
  obtain ⟨Y, hy, hs⟩ := universal_registers W hw g
  refine ⟨g, Y.threshold, hy, ?_⟩
  intro X _
  obtain ⟨a⟩ := indicator_adapter X (fieldPorts 17) hd
  refine ⟨a, fun b => ?_⟩
  obtain ⟨w, d, _, hall⟩ := hs X X a b
  let l := Fintype.card X * (Fintype.card (fieldPorts 17) * Y.width)
  refine ⟨(Entrance.charges w d Storage Period Count l Y.ticks Y.slots).increase, ?_⟩
  intro K hk J A B _ _ u ht ε he
  obtain ⟨r, I, z, hz⟩ := hall K hk J A B u ht (ε / 2) (by positivity)
  exact ⟨r, I, z, hz.numbered, hz.timed, (hz.cost.budget (by positivity)).half he, hz.robust⟩

end Thirteen

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
