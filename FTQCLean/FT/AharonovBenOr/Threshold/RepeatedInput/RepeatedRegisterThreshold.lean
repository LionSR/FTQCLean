/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Threshold.RepeatedInput.Deployment
import FTQCLean.FT.AharonovBenOr.Hardware.Universal.RegisterThreshold
import FTQCLean.FT.AharonovBenOr.Threshold.Backend.UniversalInstallation

/-!
# Using literal copies over arbitrary finite target alphabets

Uniform bounded-arity synthesis installs every first-channel plan.
The hardware threshold precedes the source gate set, the accuracy
and the choice of input.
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
local instance rcqudit2130Inst1 : Nonempty (positionsOf (Fin 13)).Carrier :=
  inferInstanceAs (Nonempty (Fin 13))

attribute [local irreducible] SignedClock.limit

local notation "G₁" => polynomialAlphabet 17
local notation "Q₁" => fieldPorts 17

local notation "Sites" => positionsOf (Fin 13)
local notation "Count" => frame.boundarySlots positive radius Thirteen.single
local notation "Period" => Entrance.cycleTime sourceLoader sourceDecoder frame.machineTime
local notation "Storage" => Entrance.workspace sourceLoader sourceDecoder synchronized.capacity

theorem repeated_registers_of_complete {T F : Ports} [Nonempty F]
    (W : Alphabet T) (hn : Nonempty T) (h : Script.Complete W)
    (g : Adapter (fieldPorts 17) (words F T)) :
    ∃ Y : JointBackend (InputMap.alphabet (g.gates G₁)) W Count, 0 < Y.threshold ∧
      ∀ (E : Ports) [Nonempty E] (a : Adapter T (words E Q₁)) (b : ℕ),
      ∃ w d : ℕ, 0 < w ∧
      ∀ K : Alphabet T, K.Bounded b →
      ∀ (J : Type) (A B : Ports) [Nonempty A] [Nonempty B] (u : Net K J A B),
      u.Timed → ∀ ε : ℝ, 0 < ε →
      ∃ (r : ℕ) (I : Ports) (z : Rows W I
        (grid (LevelReduction.region Sites r (grid A E)) F)
        (grid (LevelReduction.region Sites r (grid B E)) F)),
        Entrance.JointCompiled u z (Entrance.copies Sites E F r)
          (a.read ∘ sourceDecoder.ballot r (grid B E) ∘ g.read)
          w d (Fintype.card Sites) Count Period Storage
          (Fintype.card E * Fintype.card F) Y.slots Y.ticks
          (Fintype.card E * (Fintype.card F * Y.width)) Y.threshold ε := by
  obtain ⟨Y⟩ := JointBackend.exists_of_complete hn h
    (InputMap.bounded (g.bounded (polynomial_bounded 17))) Count
  refine ⟨Y, Y.positive, ?_⟩
  intro E _ a b
  obtain ⟨_, _, w, d, hw, hs⟩ := universal_source (b * Fintype.card E)
  refine ⟨w, d, hw, ?_⟩
  intro K hk J A B _ _ u ht ε he
  obtain ⟨I, v, r, hv⟩ := hs _ (a.bounded hk) J _ _ (a.expand u) ((a.timed u).mpr ht) ε he
  let z := g.expand (Entrance.physical sourceBook sourceLoader sourceDecoder r v)
  let e := Y.clock (z.primeInputs (Entrance.selection Sites r A a g))
    ((Net.prime_timed _ _).mpr ((g.timed _).mpr hv.clock))
    (by rw [Net.prime_events, g.events]; exact hv.packed.once)
  let U := Entrance.Occurrence sourceBook sourceLoader sourceDecoder r v
  refine ⟨r, Ports.of (U × Fin Y.slots), e.rows, ?_⟩
  exact hv.deploy_copies (c := polynomialCoding frame positive radius)
    (frame.full_rule positive radius Thirteen.single) (frame.polynomial_margin positive radius)
    (frame.full_writes positive radius Thirteen.single)
    (frame.full_correct positive radius Thirteen.single)
    (frame.full_aligned positive radius Thirteen.single) (polynomial_complete _) he Y e

theorem repeated_registers {T F : Ports} [Nonempty F]
    (W : Alphabet T) (h : W.UniversalFamily)
    (g : Adapter (fieldPorts 17) (words F T)) :
    ∃ Y : JointBackend (InputMap.alphabet (g.gates G₁)) W Count, 0 < Y.threshold ∧
      ∀ (E : Ports) [Nonempty E] (a : Adapter T (words E Q₁)) (b : ℕ),
      ∃ w d : ℕ, 0 < w ∧
      ∀ K : Alphabet T, K.Bounded b →
      ∀ (J : Type) (A B : Ports) [Nonempty A] [Nonempty B] (u : Net K J A B),
      u.Timed → ∀ ε : ℝ, 0 < ε →
      ∃ (r : ℕ) (I : Ports) (z : Rows W I
        (grid (LevelReduction.region Sites r (grid A E)) F)
        (grid (LevelReduction.region Sites r (grid B E)) F)),
        Entrance.JointCompiled u z (Entrance.copies Sites E F r)
          (a.read ∘ sourceDecoder.ballot r (grid B E) ∘ g.read)
          w d (Fintype.card Sites) Count Period Storage
          (Fintype.card E * Fintype.card F) Y.slots Y.ticks
          (Fintype.card E * (Fintype.card F * Y.width)) Y.threshold ε :=
  repeated_registers_of_complete W (@Nontrivial.to_nonempty T h.dimension) h.complete g

end Thirteen

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
