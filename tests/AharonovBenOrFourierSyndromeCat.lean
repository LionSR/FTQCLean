/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Syndrome.FourierSyndromeCat

/-!
Regression for a shifted two-leg cat over the three-element field.
A raw outcome can keep its support while acquiring a nontrivial phase.
-/

open Matrix BigOperators
open FTQCLean.AharonovBenOr QuditPauli

private instance : Fact (Nat.Prime 3) := ⟨by decide⟩

private abbrev Word := Fin 2 → ZMod 3
private def weights : Word := ![0, 2]
private def shift : Word := ![0, 1]
private def catPhase : Word := ![1, 0]
private def translated : Word := ![1, 0]
private def input : Word := ![1, 1]
private def report : Word := ![1, 1]

example :
    fourierSyndromeCatLeaf 3 Bool weights shift catPhase translated report
      (true, input) (true, input) =
      catFourierOutputScale (I := Fin 2) 3 * phaseChar 3 2 := by
  rw [fourierSyndromeCatLeaf_apply]
  have hs : (∑ i : Fin 2, report i) =
      (∑ i : Fin 2, weights i * input i) - (∑ i : Fin 2, catPhase i) +
        (∑ i : Fin 2, translated i) := by decide
  have hr : (∑ i : Fin 2, shift i * (report i - translated i)) = 1 := by decide
  have hd : (∑ i : Fin 2, -(weights i * shift i) * input i) = 1 := by decide
  rw [ite_eq_left ⟨rfl, hs⟩, hr, hd, mul_assoc, ← AddChar.map_add_eq_mul]
  have h2 : (1 : ZMod 3) + 1 = 2 := by decide
  rw [h2]

example :
    fourierSyndromeCatLeaf 3 Bool weights shift catPhase translated report
      (true, input) (false, input) = 0 := by
  rw [fourierSyndromeCatLeaf_apply]
  exact ite_eq_right (fun h => Bool.noConfusion (congrArg Prod.fst h.1))

example :
    fourierSyndromeCatLeaf 3 Bool weights shift catPhase translated (0 : Word)
      (true, input) (true, input) = 0 := by
  rw [fourierSyndromeCatLeaf_apply]
  have hs : (∑ i : Fin 2, (0 : Word) i) ≠
      (∑ i : Fin 2, weights i * input i) - (∑ i : Fin 2, catPhase i) +
        (∑ i : Fin 2, translated i) := by decide
  exact ite_eq_right (fun h => hs h.2)

example :
    fourierSyndromeCatLeaf 3 Bool weights (0 : Word) catPhase translated report
      (true, input) (true, input) = catFourierOutputScale (I := Fin 2) 3 := by
  rw [fourierSyndromeCatLeaf_apply]
  have hs : (∑ i : Fin 2, report i) =
      (∑ i : Fin 2, weights i * input i) - (∑ i : Fin 2, catPhase i) +
        (∑ i : Fin 2, translated i) := by decide
  rw [ite_eq_left ⟨rfl, hs⟩]
  simp [AddChar.map_zero_eq_one]

example :
    catWordFourier 3 *ᵥ preFourierSyndromeCat 3 (0 : Word) 0 =
      syndromeTarget (zeroSumSyndromeTarget (I := Fin 2) 3) :=
  catWordFourier_clean 3 (0 : Fin 2)
