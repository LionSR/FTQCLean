/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Printer.Request.Layout
import FTQCLean.FT.AharonovBenOr.Printer.Raw.PrinterRequestCore

/-!
# The output file, input and readout in polynomial time in location count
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

open Turing CircuitCode PhysicalClock FinitePrecision.BitTime

variable {T : Ports} {K W : Alphabet T} {w d k : ℕ}

open CircuitCode.Concise

theorem finite_ports [Finite K.Symbol] (h : PolySource K) :
    ∃ b, K.Bounded b := by
  classical
  let := Fintype.ofFinite K.Symbol
  let v (g) := arity (K.input g) (K.output g)
  exact ⟨∑ g, v g, fun g => ⟨(h g).1,
    Finset.single_le_sum (f := v) (fun _ _ => Nat.zero_le _) (mem_univ g)⟩⟩

/-- Two-sided measured interface, with classical cost and width
specified before the source net. The width is the peak source space
when intermediate gates can add or discard wires. -/
def CompilesMeasured (K W : Alphabet T) (μ : ℝ) :=
  ∃ (M : Printer K W) (L R : Processor) (C : Entrance.Budget) (b : Polynomial ℕ),
    ∀ (J : Type) (A B : Ports) [Nonempty A] [Nonempty B] (u : Net K J A B), u.Timed →
    ∀ (k : ℕ) (ε : ℝ), Precision k ε →
    ∃ l p, Delivery M L R C u u.space k (b.eval (u.events.length + k)) l p μ ε

theorem measured_of_complete (W : Alphabet T) (hn : Nontrivial T) (hw : Script.Complete W) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ (K : Alphabet T) [Finite K.Symbol],
      PolySource K → CompilesMeasured K W μ := by
  let : Nonempty T := @Nontrivial.to_nonempty T hn
  obtain ⟨g, a, μ, hμ, hs⟩ := raw_of_complete W hn hw
  refine ⟨μ, hμ, ?_⟩
  intro K _ hk
  obtain ⟨M, C, c, hv⟩ := hs K hk
  obtain ⟨L, R, he⟩ := qudit_endpoints K M.read c g a
  obtain ⟨_, hw⟩ := finite_ports hk
  obtain ⟨b, hb⟩ := running_time M L R hw
  refine ⟨M, L, R, C, b, ?_⟩
  intro J A B _ _ u ht k ε hp
  have hc := compact_cost u
  obtain ⟨l, p, hl⟩ := hv J A B (compact u) (hc.2.2.2.mpr ht) k ε hp
  refine ⟨l, p, ?_, hb J A B u k l hl.printed⟩
  rw [hc.2.2.1] at hl
  exact ⟨_, g, a, hl, (he (compact u) k).1, (he (compact u) k).2⟩

end Thirteen

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
