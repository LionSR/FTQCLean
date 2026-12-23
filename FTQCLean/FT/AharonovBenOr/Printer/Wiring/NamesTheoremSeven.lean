/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Printer.Wiring.NamesCertificate
import FTQCLean.FT.AharonovBenOr.Gates.CSS.Hardware

/-!
# Theorem 7(3) needs an effective convention for input gates
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.GateNames

noncomputable section

open Turing StateTransition FinitePrecision.BitTime

variable {α β L J : Type} {n m k : ℕ}

open LevelReduction CircuitCode

theorem prediction_obstruction (H : Alphabet CSSGates.bit) [Finite H.Symbol] :
    ∃ x : ℝ, ∀ r : Report H, ¬Predicts H r x := by
  by_contra! he
  choose f hf using he
  have hi : Function.Injective f := by
    intro x y h
    have hx := hf x
    rw [h] at hx
    exact hx.unique (hf y)
  exact not_countable hi.countable

/-- The source is fixed before the choice of machine, bit encodings,
polynomial and accuracy. Both the combinators and the gates of every
output circuit must be represented in its bit file. -/
theorem theorem7_obstruction (H : Alphabet CSSGates.bit) [Finite H.Symbol] :
    ∃ K : Target.SetUp CSSGates.bit, K.Valid ∧ K.letters.Finite ∧
      ¬Efficient (Target.source K) H := by
  obtain ⟨x, hx⟩ := prediction_obstruction H
  refine ⟨withCoin x, withCoin_valid x, withCoin_finite x, fun h => ?_⟩
  obtain ⟨r, hr⟩ := predicts h
  exact hx r hr

theorem finite_hardware {W : Target.SetUp CSSGates.bit} (h : W.letters.Finite) :
    Finite (Target.alphabet W).Symbol := by
  change Finite (Target.Instruction W)
  let := h.fintype
  let f : Target.Instruction W → W.letters ⊕ Fin 3
    | .apply u => .inl u
    | .wait => .inr 0
    | .fresh => .inr 1
    | .discard => .inr 2
  refine Finite.of_injective f ?_
  intro u v he
  cases u <;> cases v <;> simp_all [f]

theorem theorem7_css_obstruction :
    ∃ K : Target.SetUp CSSGates.bit, K.Valid ∧ K.letters.Finite ∧
      ¬Efficient (Target.source K) (Target.alphabet CSSGates.presentation) := by
  let := finite_hardware CSSGates.presentation_finite
  exact theorem7_obstruction _

theorem theorem7_native_obstruction :
    ∃ K : Target.SetUp CSSGates.bit, K.Valid ∧ K.letters.Finite ∧
      ¬Efficient (Target.source K) CSSGates.alphabet := by
  let : Finite CSSGates.alphabet.Symbol := inferInstanceAs (Finite CSSGates.Gate)
  exact theorem7_obstruction _

end

end FTQCLean.AharonovBenOr.GateNames
