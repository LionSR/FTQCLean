/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Printer.Raw.Exchange
import FTQCLean.FT.AharonovBenOr.Numbers.Printing.ComputableAdapter
import FTQCLean.FT.AharonovBenOr.Threshold.Backend.UniversalFamily

/-!
# The raw physical printer for complete elementary hardware
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame

noncomputable section

open LevelReduction ReversibleArithmetic PolynomialMachine RecoveryFaultSets

variable {I J O : Type} {A B : Ports} {r : ℕ} {ε μ : ℝ}

namespace Thirteen

attribute [local instance] prime
attribute [local instance] rawSites

attribute [local irreducible] SignedClock.limit

local notation "G₁" => polynomialAlphabet 17
local notation "Q₁" => fieldPorts 17
local notation "Sites" => positionsOf (Fin 13)
local notation "Count" => frame.boundarySlots positive radius Thirteen.single

open Turing CircuitCode PhysicalClock

local notation "Period" => Entrance.cycleTime sourceLoader sourceDecoder frame.machineTime
local notation "Storage" => Entrance.workspace sourceLoader sourceDecoder synchronized.capacity

variable {T : Ports} {K W : Alphabet T} {w d k : ℕ}

theorem raw_of_complete [Nonempty T] (W : Alphabet T)
    (hn : Nontrivial T) (hw : Script.Complete W) :
    ∃ (g : Adapter Q₁ (words Q₁ T)) (a : Adapter T (words T Q₁)) (μ : ℝ), 0 < μ ∧
    ∀ (K : Alphabet T) [Finite K.Symbol], PolySource K →
    ∃ (M : Printer K W) (C : Entrance.Budget) (c : ℕ),
    ∀ (J : Type) (A B : Ports) [Nonempty A] [Nonempty B] (u : Net K J A B), u.Timed →
    ∀ (k : ℕ) (ε : ℝ), Precision k ε →
      let r := rounds c k u.events.length
      ∃ l p, QuditFile M C u u.space k r g a l p μ ε := by
  have hd : Nontrivial (fieldPorts 17).Carrier := inferInstanceAs (Nontrivial (ZMod 17))
  obtain ⟨g⟩ := indicator_adapter (fieldPorts 17) T hn
  obtain ⟨a⟩ := indicator_adapter T (fieldPorts 17) hd
  obtain ⟨Y⟩ := JointBackend.exists_of_complete (inferInstance : Nonempty T)
    hw (InputMap.bounded (g.bounded (polynomial_bounded 17))) Count
  refine ⟨g, a, Y.threshold, Y.positive, ?_⟩
  intro K _ hk
  let : Finite (a.gates K).Symbol := inferInstanceAs (Finite K.Symbol)
  obtain ⟨w, d, _, ⟨R⟩⟩ := installed_poly_bank (hk.gates a)
  let c := offset w d
  obtain ⟨M, hm⟩ := raw_machine a g R sourceBook sourceLoader sourceDecoder Y.compiler c
  let C := Entrance.charges (work w d) d Storage Period Count
    (Fintype.card T * (Fintype.card Q₁ * Y.width)) Y.ticks Y.slots
  refine ⟨M, adjusted c C, c, ?_⟩
  intro J A B _ _ u ht k ε he
  obtain ⟨I, z, p, hl, hs, hz⟩ := raw_deployment a g R Y u ht k
  have hc := hz.cost.budget (reserve_pos _ _ _)
  refine ⟨_, p, issue_qudit (hm (query u k)) hl hs
    (bill hc he.positive he.efficient) ?_⟩
  intro x O _ _ f
  obtain ⟨ho, hd⟩ := hz.robust x O f
  exact physical_of_reserve he ho hd

end Thirteen

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
