/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.CompilerAlgebraicLaunch

/-!
# Mixed algebraic sources with one universal hardware clock

The positive hardware rate and the translation from protected
operations to physical rows are fixed before the choice of source.
A bit machine compiles the digit-expanded source to the field
circuit used by the recursive protection.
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
local instance jrjoint2887Inst1 : Nonempty (positionsOf (Fin 13)).Carrier :=
  inferInstanceAs (Nonempty (Fin 13))

attribute [local irreducible] SignedClock.limit

local notation "G₁" => polynomialAlphabet 17
local notation "Q₁" => fieldPorts 17

local notation "Sites" => positionsOf (Fin 13)
local notation "Count" => frame.boundarySlots positive radius Thirteen.single
local notation "Period" => Entrance.cycleTime sourceLoader sourceDecoder frame.machineTime
local notation "Storage" => Entrance.workspace sourceLoader sourceDecoder synchronized.capacity


open Turing CircuitCode FinitePrecision.BitTime

variable {T : Ports} [Nonempty T]

theorem printed_mixed (W : Alphabet T) (hn : Nontrivial T) (hw : Script.Complete W) :
    ∃ (g : Adapter Q₁ (words Q₁ T)) (a : Adapter T (words T Q₁))
      (Y : JointBackend (InputMap.alphabet (g.gates G₁)) W Count),
      0 < Y.threshold ∧
      ∀ (K : Alphabet T) [Finite K.Symbol], Source K →
      ∃ (s : (a.gates K).Symbol → Bits) (b : (polynomialAlphabet 17).Symbol → Bits)
        (w d : ℕ) (M : FinitePrecision.BitTime.Block) (p : Polynomial ℕ) (C : Entrance.Budget),
        Function.Injective (job s) ∧ Function.Injective (file b) ∧ 0 < w ∧
      ∀ (J : Type) (A B : Ports) [Nonempty A] [Nonempty B] (u : Net K J A B),
      u.Timed → ∀ ε : ℝ, 0 < ε →
      ∃ (I : Ports) (v : Net G₁ I (grid A T) (grid B T)) (r : ℕ)
        (h : Entrance.Simulation sourceBook sourceLoader sourceDecoder (a.expand u)
          v w d frame.machineTime synchronized.capacity r sourceRate sourceLimit (ε / 2)),
        let z := launched g a Y u v h
        let k := localBits u.events.length (min (ε / 2) 1)
        (k : ℝ) ≤ 28 * Entrance.logSize u.events.length ε ∧
        Nonempty (TM2OutputsInTime M.bundle (job s (k, encode (a.expand u)))
          (some (file b (encode v)))
          (p.eval (2 * k + 1 + (file s (encode (a.expand u))).length))) ∧
        z.net.events.Nodup ∧ z.net.Timed ∧ C.Holds u z.net u.space ε ∧
        ∀ (x : LevelReduction.Wire A T) (O : Type) [Fintype O] [DecidableEq O]
          (f : LevelReduction.Wire B T → O),
          let x' := Entrance.copies Sites T Q₁ r x
          let f' := f ∘ readQudits g a r B
          z.Accurate x' f' (Entrance.expected u x f) Y.threshold (ε / 2) ∧
          z.net.LocalOutput x' f' (Entrance.expected u x f) Y.threshold (ε / 2) := by
  have hd : Nontrivial (fieldPorts 17).Carrier := inferInstanceAs (Nontrivial (ZMod 17))
  obtain ⟨g⟩ := indicator_adapter (fieldPorts 17) T hn
  obtain ⟨a⟩ := indicator_adapter T (fieldPorts 17) hd
  obtain ⟨Y⟩ := JointBackend.exists_of_complete inferInstance hw
    (InputMap.bounded (g.bounded (polynomial_bounded 17))) Count
  refine ⟨g, a, Y, Y.positive, ?_⟩
  intro K _ hk
  let : Finite (a.gates K).Symbol := inferInstanceAs (Finite K.Symbol)
  obtain ⟨_, _, s, b, w, d, M, p, hs, hb, h₀, hc⟩ := printed_threshold (hk.gates a)
  let l := Fintype.card T * (Fintype.card (fieldPorts 17) * Y.width)
  refine ⟨s, b, w, d, M, p,
    (Entrance.charges w d Storage Period Count l Y.ticks Y.slots).increase, hs, hb, h₀, ?_⟩
  intro J A B _ _ u ht ε hp
  have he : 0 < ε / 2 := by positivity
  obtain ⟨I, v, r, hv, hk, hm⟩ := hc (a.expand u) ((a.timed _).mpr ht) _ he
  have hz := deployed g a Y u v hv he
  refine ⟨I, v, r, hv, ?_, ?_, hz.once, hz.timed, (hz.cost.budget he).half hp, hz.robust⟩
  · rw [a.events] at hk
    linarith [Entrance.logSize_half u.events_pos hp]
  rw [a.events] at hm
  exact hm

end Thirteen

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
