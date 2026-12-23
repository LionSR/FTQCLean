/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Printer.Request.Finish
import FTQCLean.FT.AharonovBenOr.Printer.File.Universal

/-!
# Universal measured threshold with a polynomial in the actual locations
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

/-- The runtime parameter is the original volume plus the unary
precision. The predicate `Delivery` supplies the main printer via
`Delivery.printed`, the quantum charges via `Delivery.resources`
and every installation of the classical programs via `Delivery.install`. -/
theorem theorem14_volume (W : Target.SetUp T) (hw : W.Valid) :
    ∃ μ : ℝ, 0 < μ ∧
    ∀ K : Target.SetUp T, K.Valid → K.letters.Finite → FinitePrecision.PolySet K.letters →
    ∃ (M : Printer (Target.source K) (Target.alphabet W)) (L R : Processor)
      (C : Entrance.Budget) (b : Polynomial ℕ),
    ∀ (J : Type) (A B : Ports) (u : Net (Target.source K) J A B), u.Timed →
    ∀ ε : ℝ, 0 < ε →
      let k := Program.request ε
      (k : ℝ) ≤ 20 * Entrance.logSize u.events.length ε ∧
      ∃ l p, Delivery M L R C u (Fintype.card A) k (b.eval (u.events.length + k)) l p μ ε := by
  obtain ⟨μ, hμ, hs⟩ := measured_of_complete _ hw.alphabet_size (Target.complete W hw)
  refine ⟨μ, hμ, fun K hk hf hp => ?_⟩
  let := source_finite hf
  obtain ⟨M, L, R, C, b, ht⟩ := hs _ (source_poly hk hp)
  refine ⟨M, L, R, C, b, ?_⟩
  intro J A B u hu ε he
  obtain ⟨hA, hB⟩ := Target.source_ports hk u
  have hp := Precision.request he
  have hv := ht J A B u hu _ ε hp
  rw [(Target.source_width u).1] at hv
  exact ⟨hp.log u.events_pos, hv⟩

end Thirteen

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
