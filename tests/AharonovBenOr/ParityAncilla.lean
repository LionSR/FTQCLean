/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Cat.Preparation
/-!
# A three-wire qutrit parity ancilla

Test a selected accepted raw word, a phase fault with a compatible
rejected raw word, and the zero-label row on a polynomial evaluation.
-/

open Matrix ManyBody QuantumCircuit FTQCLean.AharonovBenOr FTQCLean.AharonovBenOr.Cat

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

private def leaves : List (Fin 2) := [0, 1]
private theorem leaves_nodup : leaves.Nodup := by decide
private theorem leaves_all : ∀ i, i ∈ leaves := by decide

private def emptyInput : Config (EmptySystem (Fin 2)) := fun _ => PUnit.unit

example : (fanout 3 leaves).gateCount = 2 := fanout_gateCount 3 leaves

example (q : (parityPreparation 3 leaves).Index) (r : Word (Fin 2) 3) :
    (parityPreparation 3 leaves).kraus KrausGate.ev q r emptyInput =
      syndromeTarget (parityCode 3) r :=
  parityPreparation_kraus 3 leaves leaves_nodup leaves_all q r emptyInput

example :
    let q := diagnosticIndex 3 leaves (some 0) 0 0
    (diagnostic 3 leaves (some 0) 0).kraus KrausGate.ev q emptyInput emptyInput =
      quditAmplitude 3 ^ 2 := by
  dsimp only
  rw [diagnosticIndex_kraus 3 leaves leaves_nodup leaves_all,
    map_zero, neg_zero, ite_eq_left rfl]
  rfl

example :
    let q := diagnosticIndex 3 leaves (some 0) 1 0
    (diagnostic 3 leaves (some 0) 1).kraus KrausGate.ev q = 0 := by
  dsimp only
  ext u v
  rw [diagnosticIndex_kraus 3 leaves leaves_nodup leaves_all, map_zero]
  exact ite_eq_right (by decide)

private def rejectedWord : Word (Fin 2) 3 := fun s => if s = none then 2 else 0

example :
    let q := diagnosticIndex 3 leaves (some 0) 1 rejectedWord
    (diagnostic 3 leaves (some 0) 1).kraus KrausGate.ev q emptyInput emptyInput =
      quditAmplitude 3 ^ 2 := by
  dsimp only
  have h : parity 3 rejectedWord = -(1 : ZMod 3) := by decide
  rw [diagnosticIndex_kraus 3 leaves leaves_nodup leaves_all, ite_eq_left h]
  rfl

private def points : Site Unit → ZMod 3 := fun s => if s = none then 1 else 2

private theorem points_injective : Function.Injective points := by decide
private theorem points_nonzero : ∀ s, points s ≠ 0 := by decide

example : weightedWord 3 points points ∈ parityCode 3 := by
  apply parity_weighted_zeroLabel 3 points points_injective points_nonzero (d := 1) (by decide)
  apply (mem_zeroLabelCode points points_nonzero).mpr
  exact ⟨Polynomial.X, by simp, by simp, fun _ => by simp⟩
