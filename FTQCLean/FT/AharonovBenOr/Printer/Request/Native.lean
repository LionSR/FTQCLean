/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Printer.Request.Finish
import FTQCLean.FT.AharonovBenOr.Printer.Request.Gates

/-!
# The two elementary alphabets compile their own timed circuits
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

/-- The extra inverse-SUM instruction used internally by the
connected polynomial code is absent from both external menus. -/
theorem theorem14_prime_programs {p : ℕ} [Fact p.Prime] (hp : 3 < p) :
    ∃ μ : ℝ, 0 < μ ∧
      CompilesMeasured (PrimeGates.printed p) (PrimeGates.printed p) μ ∧
      ∀ (K : Alphabet (fieldPorts p)) [Finite K.Symbol], PolySource K →
        CompilesMeasured K (PrimeGates.printed p) μ := by
  obtain ⟨μ, hμ, hs⟩ := measured_of_complete _
    (PrimeGates.valid hp).alphabet_size (PrimeGates.complete hp)
  let := printed_prime_finite p
  exact ⟨μ, hμ, hs _ (printed_prime_entries p), hs⟩

/-- All the printed CSS gates, including the two changes of width,
are valid at source and target. The threshold is chosen before
the finite source menu. -/
theorem theorem14_css_programs :
    ∃ μ : ℝ, 0 < μ ∧
      CompilesMeasured CSSGates.alphabet CSSGates.alphabet μ ∧
      ∀ (K : Alphabet CSSGates.bit) [Finite K.Symbol], PolySource K →
        CompilesMeasured K CSSGates.alphabet μ := by
  obtain ⟨μ, hμ, hs⟩ := measured_of_complete _
    CSSGates.presentation_valid.alphabet_size CSSGates.complete
  let : Finite CSSGates.alphabet.Symbol := inferInstanceAs (Finite CSSGates.Gate)
  exact ⟨μ, hμ, hs _ printed_css_entries, hs⟩

end Thirteen

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
