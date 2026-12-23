/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Printer.Wiring.ComputableFourteen
import FTQCLean.FT.AharonovBenOr.Printer.Wiring.ComputableWitness
import FTQCLean.FT.AharonovBenOr.Printer.Wiring.NamesTheoremSeven

/-!
# Testing the numerical boundary of the Aharonov–Ben-Or compiler
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr

noncomputable section

open LevelReduction CircuitCode FinitePrecision.BitTime

variable {Q A B : Ports} {G : Alphabet Q} {I J : Type}

-- Even arbitrary hidden internal port types cannot silently change the channel.
example {u : Net G I A B} {v : Net G J A B} (h : u.ideal.map ≠ v.ideal.map)
    (a : G.Symbol → Bits) (ha : Function.Injective (file a)) :
    file a (encode u) ≠ file a (encode v) :=
  fun he => h (same_ideal ha he)

-- A fixed machine cannot predict two different biases.
example {H : Alphabet CSSGates.bit} {x y : ℝ} {r : GateNames.Report H}
    (h : GateNames.Predicts H r x) (hne : x ≠ y) : ¬ GateNames.Predicts H r y :=
  fun g => hne (h.unique g)

example : ¬∀ K : Target.SetUp CSSGates.bit, K.Valid → K.letters.Finite →
    Efficient (Target.source K) (Target.alphabet CSSGates.presentation) := by
  intro h
  obtain ⟨K, hk, hf, hn⟩ := GateNames.theorem7_css_obstruction
  exact hn (h K hk hf)

open TwoBlockSumBoundary.PolynomialFrame.Thirteen

example (W : Target.SetUp bit) (hw : W.Valid) :
    ∃ q : ℝ, 0 < q ∧
    ∀ K : Target.SetUp bit, K.Valid → K.letters.Finite →
    FinitePrecision.PolySet K.letters →
    ∃ (M : Printer (Target.source K) (Target.alphabet W)) (L R : Processor)
      (C : Entrance.Budget) (c : ℕ),
    ∀ (J : Type) (A B : Ports) (u : Net (Target.source K) J A B),
    u.Timed → ∀ ε : ℝ, 0 < ε →
      let k := Program.request ε
      let r := rounds c k u.events.length
      (k : ℝ) ≤ 20 * Entrance.logSize u.events.length ε ∧
      ∃ (I : Ports) (z : Rows (Target.alphabet W) I (bundle r A) (bundle r B)),
        Execution M L R C u (Fintype.card A) k r z q ε :=
  theorem14_polytime_entries W hw

open GateNames

-- A finite presentation with a nonalgebraic probability genuinely goes through
-- the same timed threshold, all the way to a physical G₂ readout.
example : ¬FinitePrecision.AlgebraicSet exampleSource.letters ∧
    Transcendental ℤ (Entrance.expected (toss parameterL) GateNames.high id GateNames.low) ∧
    ∃ q : ℝ, 0 < q ∧
    ∃ (M : Printer (Target.source exampleSource) CSSGates.alphabet)
      (L R : Processor) (C : Entrance.Budget) (c : ℕ),
    ∀ k : ℕ,
      let r := rounds c k (toss parameterL).events.length
      ∃ (I : Ports) (z : Rows CSSGates.alphabet I (bundle r wires) (bundle r wires)),
        Execution M L R C (toss parameterL) (Fintype.card wires) k r z q
          (FinitePrecision.radius k) ∧
        physicalAccuracy z (supply r GateNames.high) (tallyBits r wires)
          (Entrance.expected (toss parameterL) GateNames.high id) q (FinitePrecision.radius k) := by
  obtain ⟨q, hq, h⟩ := theorem14_css_polytime_entries
  obtain ⟨hv, hf, hp, hn, _⟩ := example_compiled
  obtain ⟨M, L, R, C, c, hc⟩ := h exampleSource hv hf hp
  refine ⟨hn, measured_transcendental, q, hq, M, L, R, C, c, fun k => ?_⟩
  obtain ⟨I, z, hz⟩ := hc Unit wires wires (toss parameterL) (toss_timed parameterL) k
  exact ⟨I, z, hz, hz.distribution GateNames.high⟩

end

end FTQCLean.AharonovBenOr
