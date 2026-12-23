/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Printer.Headline
import FTQCLean.FT.AharonovBenOr.Printer.File.Universal

/-!
# Universal unitary sources with the input-width resource bound of Section 9
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame

noncomputable section

open LevelReduction ReversibleArithmetic PolynomialMachine RecoveryFaultSets
open LevelReduction.ComputationCode

variable {I J O : Type} {A B : Ports} {r : ℕ} {ε μ : ℝ}

namespace Thirteen

attribute [local instance] prime

attribute [local irreducible] SignedClock.limit

local notation "G₁" => polynomialAlphabet 17
local notation "Q₁" => fieldPorts 17
local notation "Sites" => positionsOf (Fin 13)

open Turing CircuitCode

/-- In a width-preserving source circuit the space parameter is the
input width. Apply this bound to every layout, including the case
where the hardware and the source have distinct dimensions. -/
theorem theorem14_open_universal {T : Ports} (W : Target.SetUp T) (hw : W.Valid) :
    ∃ (g : Adapter Q₁ (words Q₁ T)) (μ : ℝ), 0 < μ ∧
      ∀ (X : Ports) [Nonempty X], ∃ (a : Adapter X (words X Q₁)),
      ∀ K : Target.SetUp X, K.Valid → K.letters.Finite → FinitePrecision.PolySet K.letters →
      ∃ (M : Printer (Target.source K) (Target.alphabet W)) (C : Entrance.Budget)
        (E : Entrance.Polylog) (c : ℕ),
      ∀ (J : Type) (A B : Ports) (u : Net (Target.source K) J A B), u.Timed →
      ∀ ε : ℝ, 0 < ε →
        let k := Program.request ε
        let r := rounds c k u.events.length
        let n := Fintype.card A
        (k : ℝ) ≤ 20 * Entrance.logSize u.events.length ε ∧
        ∃ l p, Seam.OpenIssued M C E comparison a g u k r l p μ ε ∧
          (p.inputs : ℝ) ≤ n * E.cost u.events.length ε ∧
          (p.outputs : ℝ) ≤ n * E.cost u.events.length ε ∧
          ∀ (I : Type) [DecidableEq I] (U V : Ports) (v : Rows (Target.alphabet W) I U V)
            (x : U → ℕ) (y : V → ℕ), FitsTable p.table v x y → C.Holds u v.net n ε := by
  obtain ⟨g, μ, hμ, hs⟩ := theorem14_open_file _ (Alphabet.universal_target hw)
  refine ⟨g, μ, hμ, ?_⟩
  intro X _
  obtain ⟨a, ha⟩ := hs X
  refine ⟨a, fun K hk hf hp => ?_⟩
  let := source_finite hf
  obtain ⟨M, C, E, c, ht⟩ := ha _ (source_poly hk hp)
  refine ⟨M, C, E, c, ?_⟩
  intro J A B u hu ε he
  obtain ⟨hf, l, p, hl⟩ := ht J A B u hu ε he
  obtain ⟨hs, hb⟩ := Target.source_width u
  refine ⟨hf, l, p, hl, ?_, ?_, ?_⟩
  · rw [hl.runs.inputs]
    exact hl.runs.registers A
  · rw [hl.runs.outputs]
    simpa only [hb] using hl.runs.registers B
  intro I _ U V v x y hv
  rw [← hs]
  exact (hl.runs.every I U V v x y hv).2.2.1

end Thirteen

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
