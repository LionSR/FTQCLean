/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Rectangle.PolynomialRecursion
import FTQCLean.FT.AharonovBenOr.Gadget.Rectangle.PolynomialHighPhase

/-!
# Physical gates, obstruction and recursive book tests

These tests check the one-level geometry and the statements of
the conditional recursive results. They supply no missing recipe.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {A B C D E F Q X Y Z : Ports}

open TwoBlockSumBoundary TwoBlockSumBoundary.PolynomialFrame
open TwoBlockSumBoundary.PolynomialFrame.Thirteen
open PhysicalClock

attribute [local instance] Thirteen.prime

local notation "Q₁₇" => fieldPorts 17
local notation "Sites" => positionsOf (Fin 13)

private theorem room : 0 < frame.budget := by rw [Thirteen.single]; decide

example {b : Bool} (g : FieldGate 17 b) :
    Encodes (frame.polynomialCoding positive room)
      (fun i => (frame.angles g i).matrix) g.matrix :=
  frame.lemma_one positive room g

example : FieldGate.matrix (FieldGate.plus : FieldGate 17 true) = sumOnWires 17 :=
  FieldGate.plus_matrix

example : FieldGate.reflected 17 (0, 1) ≠
    (ReversibleArithmetic.controlledAdd (id : ZMod 17 → ZMod 17)).symm (0, 1) := by
  decide

example (D : Fin 13 → ZMod 17 → ZMod 17 → ℂ) :
    ¬ frame.HighPhase (-1) D 1 :=
  frame.high_phase_impossible positive (neg_ne_zero.mpr one_ne_zero) D one_ne_zero

example {n : ℕ} (u : frame.RecoveryCircuit positive (Extra.alphabet 17) n)
    (e : Packing (Fin 13) n (4 * n + 13)) :
    ((u.banks e).protect FieldGate.plus).events.length =
      4 * u.net.events.length + 13 := by
  rw [u.field_volume]
  have h : Fintype.card (width true) = 2 := by
    change Fintype.card (Option Unit) = 2
    rw [Fintype.card_option, Fintype.card_unit]
  rw [h, Fintype.card_fin]

example {n : ℕ} (u : frame.RecoveryCircuit positive (Extra.alphabet 17) n)
    (e : Packing (Fin 13) n (4 * n + 13)) :
    (u.disposal e).Timed ∧ (u.disposal e).events.Nodup :=
  ⟨u.discard_timed e, u.discard_once e⟩

variable {n m z : ℕ} {J O : Type}
    (u : frame.RecoveryCircuit positive (Extra.alphabet 17) n)
    (e : Packing (Fin 13) n m)
    (d : frame.Remaining positive room m u.spanTime (u.spanSpace z))

example : (u.library e d).LocalRule frame.nativeBoundary 1 := u.rule e d

example [Fintype J] [DecidableEq J] [Fintype O] [DecidableEq O]
    (v : Net (polynomialAlphabet 17) J start B)
    (hv : v.Simple) (hn : v.Numbered) (ht : v.Timed)
    (read : Wire B Q₁₇ → O) {ε : ℝ} (hε : 0 < ε) :
    (u.library e d).Accurate (frame.polynomialCoding positive room)
      (depth 1 v.events.length ε) v read (cap m 1) ε :=
  (u.threshold e d v hv hn ht read hε).2.2.2

end

end FTQCLean.AharonovBenOr.LevelReduction
