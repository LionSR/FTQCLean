/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Procedure.PrimePlane
import FTQCLean.FT.AharonovBenOr.Gadget.Rectangle.PolynomialAffine
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Program.Interaction

/-!
# The actual polynomial logical columns and their transversal labels
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

open TwoBlockSumBoundary TwoBlockSumBoundary.PolynomialFrame
open ReversibleArithmetic PolynomialDensity Target

theorem Control.of_columns {c : Code Q S} (D : Control G) {o : Q}
    (h : ∀ a : Q, ∀ x : Wire S Q,
      (bank (fun _ : S => (D.shift a).val) * c.embed) x (fun _ => o) =
        c.embed x (fun _ => a)) : D.Acts c o := by
  intro a
  refine ⟨1, ?_⟩
  rw [one_smul, ← Matrix.mul_assoc]
  ext x j
  rw [Entrance.mul_word (Q := Q) (B := S) (A := one) _ (fun _ => o) x j, Entrance.mul_word]
  exact h a x

namespace PrimeInput

variable {p : ℕ} [Fact p.Prime]

local notation "Σp" => fieldPorts p

variable [Fintype I] [DecidableEq I]

def code (f : PolynomialFrame I p) (hd : 0 < f.degree) : Code Σp (positionsOf I) where
  longer := by
    change 1 < Fintype.card I
    rw [f.length]
    omega
  embed := f.encodeWord.submatrix (Equiv.refl _) (oneBasis Σp)
  gram := by
    erw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
      f.encodeWord_gram, Matrix.submatrix_one_equiv]

variable (f : PolynomialFrame I p) (hd : 0 < f.degree)

theorem natural_label {G : Alphabet Σp} (D : Control G) (he : D.shift = shift p) :
    D.Acts (code f hd) (0 : ZMod p) := by
  apply Control.of_columns
  rw [he]
  intro a x
  have e := PolynomialMachine.perm_pull (fun _ : I => Equiv.addRight (FieldGate.letter a))
    (show Matrix (I → ZMod p) (Wire one Σp) ℂ from (code f hd).embed)
    x (fun _ => (0 : ZMod p))
  have h := f.shift_fiber 0 (FieldGate.letter a) x
  rw [zero_add] at h
  exact e.trans h

theorem printed_acts : (printedSum p).Acts (code f hd) (0 : ZMod p) :=
  natural_label f hd _ rfl

theorem plane_acts : (gate p).Acts (code f hd) (plane p).blank :=
  natural_label f hd _ rfl

end PrimeInput

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
