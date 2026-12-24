/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Concatenation.LayeredCircuits

/-!
# Tests for the threshold theorem without a code hypothesis
-/

open Finset

namespace FTQCLean.AharonovBenOr.Network

noncomputable section

open ComputationCode

/-- With `c = 1` the correlated noise of rates `p` contains the independent one. -/
example {L O : Type} [Fintype L] [DecidableEq L] [Fintype O] (N : NoisyCircuit L O) {η : ℝ}
    (h₀ : 0 ≤ η) (h₁ : η ≤ 1) (r : ∀ F, N.Real F) :
    CorrelatedNoise N (Finset L) 1 fun _ => η :=
  .ofIndependent N (fun _ => h₀) (fun _ => h₁) r

/-- Two wires of different output letters: the first letter does not see the second. -/
example {T : Ports} (V : VotingRule T T) (r : ℕ) {B : Ports} {b c : B} (h : c ≠ b)
    (y : Wire (V.wires r B) T) (i : V.wires r B) (hi : V.owner r B i = c) (t : T)
    [DecidableEq (V.wires r B)] :
    V.read r B (Function.update y i t) b = V.read r B y b :=
  V.read_dependsOn r B _ _ b fun j hj =>
    Function.update_of_ne (by rintro rfl; exact h (hi.symm.trans hj)) _ _

run_cmd
  for n in [``theorem14, ``theorem14_programs, ``theorem14_decaying,
      ``theorem14_bounded, ``theorem14_dimensions, ``theorem14_layeredCircuit,
      ``theorem14_unitaryCircuit, ``theorem14_layeredCircuit_dimensions,
      ``theorem14_unitaryCircuit_dimensions,
      ``VotingRule.read_dependsOn] do
    for a in ← Lean.collectAxioms n do
      unless [`propext, `Classical.choice, `Quot.sound].contains a do
        throwError "{n} depends on unexpected axiom {a}"

end

end FTQCLean.AharonovBenOr.Network
