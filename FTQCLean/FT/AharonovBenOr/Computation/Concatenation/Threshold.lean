/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Bridge.Threshold
import FTQCLean.FT.AharonovBenOr.Computation.Concatenation.Existence
import FTQCLean.FT.AharonovBenOr.Computation.DigitPress.Compiler
import FTQCLean.FT.AharonovBenOr.Numbers.Algebraic.Compiler
import FTQCLean.FT.AharonovBenOr.Numbers.Printing.TheoremSeven

/-!
# The threshold theorem for every universal gate set

Theorem 14 of Aharonov and Ben-Or, without a computation code among the
hypotheses. The code comes from the concatenated polynomial code.
-/

open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

open ComputationCode Target

attribute [local instance] TwoBlockSumBoundary.PolynomialFrame.Thirteen.prime

variable {T : Ports}

namespace ComputationCode.PolynomialBase

open FinitePrecision FinitePrecision.BitTime PrimeGates PolynomialDensity CircuitCode
open TwoBlockSumBoundary.PolynomialFrame

variable {p : ℕ} [Fact p.Prime]

theorem unit_algebraic (c : Core p) : Algebraic c.unit.val := by
  rcases c with ⟨_, g⟩ | a
  · exact field_algebraic g
  exact fun i j => algebraic_weighted a (oneBasis (fieldPorts p) i) (oneBasis (fieldPorts p) j)

/-- The entries of all letters are algebraic numbers. -/
theorem letters_algebraic : AlgebraicSet (primeSetUp p).letters := by
  rintro _ ((hg | ⟨g, hg, rfl⟩) | ⟨c, rfl⟩)
  · exact algebraic_native _ hg
  · exact fun i j => conj_algebraic (algebraic_native g hg j i)
  exact algebraic_placed _ (unit_algebraic c)

end ComputationCode.PolynomialBase

/-- Theorem 14 of Aharonov and Ben-Or. Every universal gate set `Y` has a positive noise
threshold `μ`: circuits over any universal gate set `L` on the same letters have simulations
over `Y` with polylogarithmic overhead, whose output is within `ε` of the ideal one in
variation distance for noise of strength at most `μ`. The rule `V` that reads the output of
the noisy circuit depends on `Y` only. It is a recursive vote on the wires of every output
letter, so it does no computation across output letters (`VotingRule.read_local`). -/
theorem theorem14 {Y : SetUp T} (hw : Y.Valid) :
    ∃ (μ : ℝ) (V : Transit.VotingRule T), 0 < μ ∧ ∀ L : SetUp T, L.Valid → ∃ C : Launch.Cost,
      ∀ (J : Type) (A B : Ports) (u : Net (Target.source L) J A B), u.Timed → ∀ ε : ℝ, 0 < ε →
        let n := Fintype.card A
        let v := u.events.length
        ∃ z : Seam.Panel (alphabet Y) A B,
          z.rows.net.events.Nodup ∧ z.rows.net.Timed ∧
          (z.rows.net.space : ℝ) ≤ n * C.program.space.cost v ε ∧
          (z.rows.net.ticks : ℝ) ≤ u.ticks * C.program.time.cost v ε ∧
          (z.rows.net.events.length : ℝ) ≤ v * C.program.size.cost v ε ∧
          (Fintype.card z.pins : ℝ) ≤ n * C.input.cost v ε ∧
          (Fintype.card z.outputs : ℝ) ≤ n * C.output.cost v ε ∧
          (∃ r, V.Reads r z) ∧
          Launch.Physical z u μ ε := by
  obtain ⟨_, _, _, h, _⟩ := PolynomialBase.Thirteen.exists_code two_pos
  exact h.theorem14_selected_dimensions PolynomialBase.letters_finite le_rfl hw

/-- Theorem 14 of Aharonov and Ben-Or with polynomial-time compilation, for gate sets whose
entries have digits computable in polynomial time. The machines depend on the two gate sets
only. -/
theorem theorem14_programs {Y : SetUp T} (hw : Y.Valid) :
    ∃ (μ : ℝ) (V : Transit.VotingRule T), 0 < μ ∧ ∀ L : SetUp T, L.Valid → L.letters.Finite →
      FinitePrecision.PolySet L.letters →
      ∃ (M : CircuitCode.Printer (Target.source L) (alphabet Y)) (P R : CircuitCode.Processor)
        (b : Polynomial ℕ) (C : Launch.Cost),
      ∀ (J : Type) (A B : Ports) (u : Net (Target.source L) J A B), u.Timed →
      ∀ (j : ℕ) (ε : ℝ), CircuitCode.Precision j ε →
        let n := Fintype.card A
        let v := u.events.length
        ∃ (l : List (CircuitCode.Token (alphabet Y).Symbol))
          (p : CircuitCode.Wiring (alphabet Y)) (z : Seam.Panel (alphabet Y) A B),
          Press.Delivery M P R C u j (b.eval (v + j)) l p z μ ε ∧ (∃ r, V.Reads r z) ∧
          (z.rows.net.space : ℝ) ≤ n * C.program.space.cost v ε ∧
          (p.ticks : ℝ) ≤ u.ticks * C.program.time.cost v ε ∧
          (p.size : ℝ) ≤ v * C.program.size.cost v ε ∧
          (p.inputs : ℝ) ≤ n * C.input.cost v ε ∧
          (p.outputs : ℝ) ≤ n * C.output.cost v ε := by
  obtain ⟨_, _, _, h, _⟩ := PolynomialBase.Thirteen.exists_code two_pos
  exact h.theorem14_selected_programs PolynomialBase.letters_finite le_rfl
    PolynomialBase.letters_algebraic.poly hw

end

end FTQCLean.AharonovBenOr.LevelReduction
