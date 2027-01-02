/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.Steane.BareExtraction.NestedReadNoise
/-! # Signed logical labels, both read bases and a sharp four-leaf fault -/

open Matrix Finset Steane713 Steane713.Ancilla Steane713.Syndrome
open Steane713.Syndrome.PauliHistory Steane713.Syndrome.BareRead.Nested

namespace SteaneNestedReadTests

open Steane713.Ancilla.Preparation.Nested (Words)

private def square (P : Bare.Label) : Seed := fun j k => if j < 2 ∧ k < 2 then P else 1

private def four : Finset Site := {(0,0), (0,1), (1,0), (1,1)}

theorem sharp :
    Confined (square (Pauli.X ())) four ∧ four.card = 4 ∧
    BareRead.reported (flips .bit (square (Pauli.X ()))) = 1 ∧
    BareRead.reported (flips .phase (square (Pauli.X ()))) = 0 ∧
    BareRead.reported (flips .phase (square (Pauli.Z ()))) = 1 := by
  unfold Confined
  decide +kernel

/-- All mass moves to report one for this physical twice-encoded zero input. -/
theorem wrong_output :
    let z : Unit → F2 → ℂ := fun _ => Pi.single 0 1
    (∑ t : Unit, ∑ m : Words, if display m = 1 then Complex.normSq
      (Steane713.Syndrome.BareRead.Nested.branch .bit (square (Pauli.X ())) m z t) else 0) = 1 := by
  dsimp only
  rw [output, sharp.2.2.1]
  simp [BareRead.slice, BareRead.basis]

theorem three_clean (a : Axis) (v : Seed) {Φ : Finset Site} (h : Confined v Φ) (few : Φ.card ≤ 3) :
    BareRead.reported (flips a v) = 0 := by
  by_contra wrong
  have := four_le h a wrong
  omega

/-- A central phase changes a branch even though its corrected bit stays fixed. -/
theorem imaginary_row :
    Bare.matrix (Pauli.scalar 1) 0 0 = Complex.I ∧
    BareRead.reported (flips .bit (square (Pauli.scalar 1))) = 0 := by
  constructor
  · simp [Bare.matrix, Pauli.toMatrix_scalar, show (1 : ZMod 4).val = 1 from rfl]
  · decide +kernel

theorem signed_cnot (P Q : Bare.Label) :
    Bare.lower (.cx (Bare.lift P) (Bare.lift Q)) = .cx P Q := by simp [Bare.lower]

/-- Directly assigning one resident bank per simultaneously live level-one
factory wire cannot satisfy the present two-bank schedule. -/
theorem factory_width (bank : Layout.Pin → Bool) : ¬ Function.Injective bank := by
  intro hinj
  have le := Fintype.card_le_of_injective bank hinj
  rw [Layout.gadget_size.1, Fintype.card_bool] at le
  omega

end SteaneNestedReadTests
