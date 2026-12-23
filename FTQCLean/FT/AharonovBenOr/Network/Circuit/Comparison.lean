/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Circuit.Step
import FTQCLean.FT.AharonovBenOr.Foundation.SupportedReadout

/-!
# Physical comparison at a cut and the actual measurement rule

A single block decoder has a support condition on its matrix entries.
It lets us remove every analytical comparison from the observable
distribution by measuring the physical letters and applying a classical
function. There is no assumption that the measured state is diagonal.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {A B C D E F Q X Y Z : Ports}

variable {S : Ports}

/-- Local input and output maps, independent of the gate, the circuit,
the physical record, and the simulation level. -/
structure Coding (Q S : Ports) where
  letter : Q
  cut : Boundary Q (words S Q)
  encode : Mat (words S Q) Q
  gram : encodeᴴ * encode = 1
  writes : cut.write encode
  decode : KrausFamily (words S Q) Q
  tp : decode.IsTP
  reads : ∀ i, cut.read (decode.op i)
  report : words S Q → Q
  support : ∀ i x y, decode.op i y x ≠ 0 → report x = y

namespace Coding

variable (c : Coding Q S)

/-- First compare the actual output alphabet wire by wire. -/
def read (A : Ports) : KrausFamily (Wire (grid A S) Q) (Wire A Q) :=
  (KrausFamily.pi (fun _ : A => c.decode)).reindex (collect A S Q) (Equiv.refl _)

def write (A : Ports) : KrausFamily (Wire A Q) (Wire (grid A S) Q) :=
  (KrausFamily.pi (fun _ : A => KrausFamily.single c.encode)).reindex
    (Equiv.refl _) (collect A S Q)

def classicalRead (A : Ports) (x : Wire (grid A S) Q) : Wire A Q :=
  fun i => c.report (collect A S Q x i)

theorem read_tp (A : Ports) : (c.read A).IsTP :=
  (KrausFamily.isTP_pi fun _ : A => c.tp).reindex _ _

theorem write_tp (A : Ports) : (c.write A).IsTP := by
  have h : (KrausFamily.single c.encode).IsTP := by
    rw [KrausFamily.isTP_iff_effect_eq_one, KrausFamily.effect_single]
    exact c.gram
  exact (KrausFamily.isTP_pi fun _ : A => h).reindex _ _

theorem read_support (A : Ports) (a : (c.read A).Index) (x : Wire (grid A S) Q) (y : Wire A Q)
    (h : (c.read A).op a y x ≠ 0) : c.classicalRead A x = y := by
  funext i
  change (∏ j, c.decode.op (a j) (y j) (collect A S Q x j)) ≠ 0 at h
  exact c.support _ _ _ ((Finset.prod_ne_zero_iff.mp h) i (mem_univ _))

theorem at_cut (M : Act Q (grid B S) (grid A S)) (i : (c.read B).Index)
    (j : (c.write A).Index) :
    (c.read B).op i * M * (c.write A).op j =
      bank (fun a : B => c.decode.op (i a)) * blocks M * bank (fun _ : A => c.encode) := by
  let L := bank (fun a : B => c.decode.op (i a))
  let R := bank (fun _ : A => c.encode)
  let p := collect B S Q
  let q := collect A S Q
  have he : M = (blocks M).submatrix p q := by
    ext
    simp [blocks, p, q]
  change L.submatrix (Equiv.refl _) p * M * R.submatrix q (Equiv.refl _) =
    L * blocks M * R
  conv_lhs => rw [he, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
  rfl

end Coding

end

end FTQCLean.AharonovBenOr.LevelReduction
