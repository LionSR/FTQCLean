/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Cat.Verification

/-!
Verification regressions over three qutrit legs: a translated constant
cat retains its amplitude phase, while a nonuniform fault has an
explicit nonzero comparison tape.
-/

open Matrix BigOperators
open FTQCLean.AharonovBenOr QuditPauli

private instance : Fact (Nat.Prime 3) := ⟨by decide⟩

private abbrev Word := Fin 3 → ZMod 3
private def nonuniform : Word := ![1, 0, 0]
private def tape : Word := ![0, 2, 2]
private def phase : Word := ![0, 1, 0]

example :
    catCompareLeaf 3 (0 : Fin 3) 0 (preFourierSyndromeCat 3 nonuniform phase) = 0 := by
  rw [catCompareLeaf_preFourierSyndromeCat]
  exact ite_eq_right (by decide)

example :
    catCompareLeaf 3 (0 : Fin 3) tape (preFourierSyndromeCat 3 nonuniform phase) =
      preFourierSyndromeCat 3 nonuniform phase := by
  rw [catCompareLeaf_preFourierSyndromeCat]
  exact ite_eq_left (by decide)

example :
    catCompareLeaf 3 (0 : Fin 3) 0 (preFourierSyndromeCat 3 (fun _ => 1) phase) =
      phaseChar 3 2 • preFourierSyndromeCat 3 (0 : Word) phase := by
  rw [catCompareLeaf_commonShift]
  have h : -(1 : ZMod 3) * (∑ i : Fin 3, phase i) = 2 := by decide
  rw [h]

example (ψ : Word → ℂ) :
    catAccept 3 (catAccept 3 ψ) = catAccept 3 ψ := catAccept_idem 3 ψ

example (ψ : Word → ℂ) :
    (∑ r : Word, catCompareLeaf 3 (0 : Fin 3) r ψ) = ψ := sum_catCompareLeaf 3 _ ψ

example (ψ φ : Word → ℂ) :
    (∑ r : Word, ∑ x : Word,
      star (catCompareLeaf 3 (0 : Fin 3) r ψ x) *
        catCompareLeaf 3 (0 : Fin 3) r φ x) = ∑ x : Word, star (ψ x) * φ x :=
  sum_catCompareLeaf_cross 3 _ ψ φ

example :
    catWordFourier 3 *ᵥ
        catCompareLeaf 3 (0 : Fin 3) 0 (preFourierSyndromeCat 3 nonuniform phase) = 0 := by
  apply catWordFourier_mulVec_rejected
  intro h
  have hh := h (0 : Fin 3) 1
  exact (by decide : nonuniform 0 ≠ nonuniform 1) hh
