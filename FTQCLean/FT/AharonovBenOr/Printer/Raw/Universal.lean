/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Printer.Raw.Thirteen
import FTQCLean.FT.AharonovBenOr.Printer.File.Universal

/-!
# Theorem 14 for the printed hardware program over a finite qudit alphabet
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

/-- The gate set, the input alphabet and all the precision data are
fixed before the circuit is given. The physical inputs are unconverted
copies of the source symbols. Their conversion is billed in the table. -/
theorem theorem14_qudit_file (W : Target.SetUp T) (hw : W.Valid) :
    ∃ (g : Adapter Q₁ (words Q₁ T)) (a : Adapter T (words T Q₁)) (μ : ℝ), 0 < μ ∧
    ∀ K : Target.SetUp T, K.Valid → K.letters.Finite → FinitePrecision.PolySet K.letters →
    ∃ (M : Printer (Target.source K) (Target.alphabet W)) (C : Entrance.Budget) (c : ℕ),
    ∀ (J : Type) (A B : Ports) (u : Net (Target.source K) J A B), u.Timed →
    ∀ ε : ℝ, 0 < ε →
      let k := Program.request ε
      let r := rounds c k u.events.length
      (k : ℝ) ≤ 20 * Entrance.logSize u.events.length ε ∧
      ∃ l p, QuditFile M C u (Fintype.card A) k r g a l p μ ε := by
  let : Nonempty T := ⟨W.blank⟩
  obtain ⟨g, a, μ, hμ, hs⟩ := theorem14_qudit_polytime _ (Alphabet.universal_target hw)
  refine ⟨g, a, μ, hμ, fun K hk hf hp => ?_⟩
  let := source_finite hf
  obtain ⟨M, C, c, ht⟩ := hs _ (source_poly hk hp)
  refine ⟨M, C, c, ?_⟩
  intro J A B u hu ε he
  obtain ⟨hA, hB⟩ := Target.source_ports hk u
  have hp := Precision.request he
  have hv := ht J A B u hu _ ε hp
  rw [(Target.source_width u).1] at hv
  exact ⟨hp.log u.events_pos, hv⟩

end Thirteen

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
