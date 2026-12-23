/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Concatenation.Correlations

/-!
# Tests for the threshold theorem without a code hypothesis
-/

open Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

open ComputationCode

/-- Independent faults are the case `c = 1` of decaying correlations. -/
example {L : Type} [Fintype L] [DecidableEq L] {η : ℝ} (h₀ : 0 ≤ η) (h₁ : η ≤ 1) :
    DecayingLaw L Unit 1 η where
  joint F _ := η ^ F.card * (1 - η) ^ Fᶜ.card
  nonneg _ _ := mul_nonneg (pow_nonneg h₀ _) (pow_nonneg (sub_nonneg.mpr h₁) _)
  total := by simpa using sum_independent
  decay _ := by simp

/-- Two wires of different output letters: the first letter does not see the second. -/
example {T : Ports} (V : Transit.VotingRule T) (r : ℕ) {B : Ports} {b c : B} (h : c ≠ b)
    (y : Wire (V.wires r B) T) (i : V.wires r B) (hi : V.owner r B i = c) (t : T)
    [DecidableEq (V.wires r B)] :
    V.read r B (Function.update y i t) b = V.read r B y b :=
  V.read_local r b fun j hj =>
    Function.update_of_ne (by rintro rfl; exact h (hi.symm.trans hj)) _ _

run_cmd
  for n in [``theorem14, ``theorem14_programs, ``theorem14_decaying,
      ``Transit.VotingRule.read_local] do
    for a in ← Lean.collectAxioms n do
      unless [`propext, `Classical.choice, `Quot.sound].contains a do
        throwError "{n} depends on unexpected axiom {a}"

end

end FTQCLean.AharonovBenOr.LevelReduction
