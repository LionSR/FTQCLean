/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Printer.Terminals.Layout

/-!
# A printer, a repetition machine and a readout machine for the same circuit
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

theorem theorem14_qudit_machines [Nonempty T] (W : Alphabet T)
    (hw : W.UniversalFamily) :
    ∃ (g : Adapter Q₁ (words Q₁ T)) (a : Adapter T (words T Q₁)) (μ : ℝ), 0 < μ ∧
    ∀ (K : Alphabet T) [Finite K.Symbol], PolySource K →
    ∃ (M : Printer K W) (L R : Processor) (C : Entrance.Budget) (c : ℕ),
    ∀ (J : Type) (A B : Ports) [Nonempty A] [Nonempty B] (u : Net K J A B), u.Timed →
    ∀ (k : ℕ) (ε : ℝ), Precision k ε →
      let r := rounds c k u.events.length
      ∃ l p, QuditIssued M L R C u u.space k r g a l p μ ε := by
  obtain ⟨g, a, μ, hμ, hs⟩ := theorem14_qudit_polytime W hw
  refine ⟨g, a, μ, hμ, ?_⟩
  intro K _ hk
  obtain ⟨M, C, c, hv⟩ := hs K hk
  obtain ⟨L, R, he⟩ := qudit_endpoints K M.read c g a
  refine ⟨M, L, R, C, c, ?_⟩
  intro J A B _ _ u ht k ε hp
  obtain ⟨l, p, hl⟩ := hv J A B u ht k ε hp
  exact ⟨l, p, hl, (he u k).1, (he u k).2⟩

/-- All classical run times are polynomial in the same source
request. The terminal machines are chosen before the source net.
For every layout see `QuditIssued.installed`. -/
theorem theorem14_qudit_universal (W : Target.SetUp T) (hw : W.Valid) :
    ∃ (g : Adapter Q₁ (words Q₁ T)) (a : Adapter T (words T Q₁)) (μ : ℝ), 0 < μ ∧
    ∀ K : Target.SetUp T, K.Valid → K.letters.Finite → FinitePrecision.PolySet K.letters →
    ∃ (M : Printer (Target.source K) (Target.alphabet W))
      (L R : Processor) (C : Entrance.Budget) (c : ℕ),
    ∀ (J : Type) (A B : Ports) (u : Net (Target.source K) J A B), u.Timed →
    ∀ ε : ℝ, 0 < ε →
      let k := Program.request ε
      let r := rounds c k u.events.length
      (k : ℝ) ≤ 20 * Entrance.logSize u.events.length ε ∧
      ∃ l p, QuditIssued M L R C u (Fintype.card A) k r g a l p μ ε := by
  let : Nonempty T := ⟨W.blank⟩
  obtain ⟨g, a, μ, hμ, hs⟩ := theorem14_qudit_machines _ (Alphabet.universal_target hw)
  refine ⟨g, a, μ, hμ, fun K hk hf hp => ?_⟩
  let := source_finite hf
  obtain ⟨M, L, R, C, c, ht⟩ := hs _ (source_poly hk hp)
  refine ⟨M, L, R, C, c, ?_⟩
  intro J A B u hu ε he
  obtain ⟨hA, hB⟩ := Target.source_ports hk u
  have hp := Precision.request he
  have hv := ht J A B u hu _ ε hp
  rw [(Target.source_width u).1] at hv
  exact ⟨hp.log u.events_pos, hv⟩

end Thirteen

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
