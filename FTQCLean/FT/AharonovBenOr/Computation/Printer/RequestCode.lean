/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Printer.Request.Finish
import FTQCLean.FT.AharonovBenOr.Computation.Printer.RequestLetters
import FTQCLean.FT.AharonovBenOr.Computation.Code.Definition

/-!
# Polynomial compilation on the alphabet of a computation code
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

open ComputationCode

/-- All the source operations, including ancillary operations, are
taken from the supplied hardware. The gate alphabet may include
arbitrary square unital maps. The code need only witness Definition
20 and the two elementary changes of width follow from its range. -/
theorem theorem12_13_programs {S : Ports} {q ℓ : ℕ} (G : Alphabet T)
    (V : Target.SetUp T) (hb : Basic V G) (c : Definition20 G V S q ℓ) :
    ∃ μ : ℝ, 0 < μ ∧
      (∀ (_ : Finite G.Symbol), PolySource G → CompilesMeasured G.clocked G.clocked μ) ∧
      ∀ w : ℕ, Finite (G.letters w).Symbol →
      (∀ g : (G.letters w).Symbol, Program.PolyKraus (G.gate g.val)) →
      CompilesMeasured (G.letters w).clocked G.clocked μ := by
  obtain ⟨μ, hμ, hs⟩ := measured_of_complete _
    c.universal.alphabet_size (c.hardware hb).complete
  refine ⟨μ, hμ, ?_, ?_⟩
  · intro _ h
    let := finite_clock (G := G)
    exact hs _ h.clocked
  intro w _ hw
  let := finite_clock (G := G.letters w)
  exact hs _ (writable_letters w hw)

/-- Sections 7 and 8 with a single set of programs for fixed
finite square letters, and input width in the physical charges. -/
theorem theorem12_13_executable {S : Ports} {q ℓ : ℕ} (G : Alphabet T)
    (V : Target.SetUp T) (hb : Basic V G) (c : Definition20 G V S q ℓ) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ w : ℕ, Finite (G.letters w).Symbol →
    (∀ g : (G.letters w).Symbol, Program.PolyKraus (G.gate g.val)) →
    ∃ (M : Printer (G.letters w).clocked G.clocked) (L R : Processor)
      (C : Entrance.Budget) (b : Polynomial ℕ),
    ∀ (J : Type) (A B : Ports) (u : Net (G.letters w).clocked J A B), u.Timed →
    ∀ ε : ℝ, 0 < ε →
      let k := Program.request ε
      (k : ℝ) ≤ 20 * Entrance.logSize u.events.length ε ∧
      ∃ l p, Delivery M L R C u (Fintype.card A) k (b.eval (u.events.length + k)) l p μ ε := by
  obtain ⟨μ, hμ, _, hs⟩ := theorem12_13_programs G V hb c
  refine ⟨μ, hμ, fun w hf hp => ?_⟩
  obtain ⟨M, L, R, C, b, ht⟩ := hs w hf hp
  refine ⟨M, L, R, C, b, ?_⟩
  intro J A B u hu ε he
  obtain ⟨hA, hB⟩ := Alphabet.letters_ports u
  have hp := Precision.request he
  have hv := ht J A B u hu _ ε hp
  rw [(Alphabet.letters_width u).1] at hv
  exact ⟨hp.log u.events_pos, hv⟩

end Thirteen

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
