/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Printer.Wiring.TheoremFourteen

/-!
# Pin-level and measurement controls for complete protected executions
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr

noncomputable section

open LevelReduction CircuitCode FinitePrecision.BitTime

variable {Q A B : Ports} {G : Alphabet Q} {J I : Type}

-- Two gates with the same shape and tick cannot be substituted silently.
example {g h : G.Symbol} (hg : g ≠ h) (i : I) (j : J) :
    ¬ SameGraph (Net.gate (G := G) i g) (position _) (position _)
      (Net.gate (G := G) j h) (position _) (position _) 1 := by
  intro he
  obtain ⟨_, _, _, _, hk⟩ := he.nodes
  have ha := (hk 0 Sum.inl).1
  simp only [Net.index, diagram, Multiset.singleton_inj, Prod.mk.injEq] at ha
  exact hg (congrArg Sigma.fst ha.2.2)

-- Merely preserving gate names, counts, widths and ticks misses a swapped input.
example (g : G.Symbol) (i : I) (j : J) (x y : G.input g → ℕ) (h : x ≠ y) :
    ¬ SameGraph (Net.gate (G := G) i g) x (position _)
      (Net.gate (G := G) j g) y (position _) 1 := by
  intro he
  obtain ⟨_, _, _, _, hk⟩ := he.nodes
  have ha := (hk 0 Sum.inl).1
  simp only [Net.index, diagram, Multiset.singleton_inj, Prod.mk.injEq] at ha
  exact h (funext fun z => Sum.inl.inj (congrFun (eq_of_heq (Sigma.mk.inj ha.2.2).2) z))

-- No decode path can collapse two bits of the word to the same output pin.
example {a : A → ℕ} (h : Numbering (A := A) a) (x y : A → Bool) (hxy : x ≠ y) :
    symbols h x ≠ symbols h y := fun e => hxy (symbols_inj h e)

example {a : G.Symbol → Bits} {p : Request G.Symbol} {P : Processor} {x y z : Bits}
    (h : P.Runs a p x y) (hne : z ≠ y) : ¬ P.Runs a p x z :=
  fun hz => hne (Processor.unique hz h)

open TwoBlockSumBoundary.PolynomialFrame.Thirteen

example {r : ℕ} (x : LevelReduction.Wire (bundle r A) bit) :
    (hardwareWord r x).length = Fintype.card A * (13 ^ r * 5) ∧
      recoverWord r (hardwareWord r x) = logicalWord (tallyBits r A x) :=
  ⟨hardware_length x, recover_word r x⟩

example (r : ℕ) (x : LevelReduction.Wire A bit) :
    prepareWord r (logicalWord x) = hardwareWord r (supply r x) :=
  prepare_word r x

example (W : Target.SetUp bit) (hw : W.Valid) :
    ∃ q : ℝ, 0 < q ∧
    ∀ K : Target.SetUp bit, K.Valid → K.letters.Finite →
    FinitePrecision.AlgebraicSet K.letters →
    ∃ (M : Printer (Target.source K) (Target.alphabet W)) (L R : Processor)
      (C : Entrance.Budget) (c : ℕ),
    ∀ (J : Type) (A B : Ports) (u : Net (Target.source K) J A B),
    u.Timed → ∀ ε : ℝ, 0 < ε →
      let k := Program.request ε
      let r := rounds c k u.events.length
      (k : ℝ) ≤ 20 * Entrance.logSize u.events.length ε ∧
      ∃ (I : Ports) (z : Rows (Target.alphabet W) I (bundle r A) (bundle r B)),
        Execution M L R C u (Fintype.card A) k r z q ε :=
  theorem14_executable W hw

example :
    ∃ q : ℝ, 0 < q ∧
    ∀ K : Target.SetUp bit, K.Valid → K.letters.Finite →
    FinitePrecision.AlgebraicSet K.letters →
    ∃ (M : Printer (Target.source K) CSSGates.alphabet) (L R : Processor)
      (C : Entrance.Budget) (c : ℕ),
    ∀ (J : Type) (A B : Ports) (u : Net (Target.source K) J A B),
    u.Timed → ∀ k : ℕ,
      let r := rounds c k u.events.length
      ∃ (I : Ports) (z : Rows CSSGates.alphabet I (bundle r A) (bundle r B)),
        Execution M L R C u (Fintype.card A) k r z q (FinitePrecision.radius k) :=
  theorem14_css_executable

end

end FTQCLean.AharonovBenOr
