/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Printer.File.Ordered
import FTQCLean.FT.AharonovBenOr.Printer.Wiring.Route

/-!
# Reading permutations from a numbered circuit file
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.CircuitCode

noncomputable section

open FinitePrecision.BitTime
open Turing

variable {Q T S X Y A B C D U V : Ports} {G H : Alphabet Q} {K : Alphabet T}
    {I J L E F : Type} {m n w t d r : ℕ}

def Aligned (i : A ≃ B) := ∀ x, position B (i x) = position A x

theorem Aligned.refl (A : Ports) : Aligned (Equiv.refl A) := fun _ => rfl

theorem Aligned.unique {i j : A ≃ B} (h : Aligned i) (g : Aligned j) : i = j :=
  Equiv.ext fun x => (natural_order B).inj ((h x).trans (g x).symm)

theorem of_order {a : A → ℕ} {b : B → ℕ} (ha : Numbering (A := A) a)
    (hb : Numbering (A := B) b) (i : A ≃ B) (hi : ∀ x, b (i x) = a x)
    (h : order A a = order B b) : Aligned i := by
  intro x
  rw [← (port_order b).inverse hb (i x), ← (port_order a).inverse ha x, h, hi]

theorem Aligned.wires {i : A ≃ B} (hi : Aligned i) {j : C ≃ A} {k : D ≃ B}
    (h : portMap j = portMap k) : Aligned ((j.trans i).trans k.symm) := by
  refine of_order ((natural_order A).along j) ((natural_order B).along k) _ ?_ h
  intro x
  simp only [Function.comp_apply, Equiv.trans_apply, Equiv.apply_symm_apply, hi (j x)]

theorem Aligned.sum {i : A ≃ B} {j : C ≃ D} (hi : Aligned i) (hj : Aligned j)
    (h : portSum A C = portSum B D) :
    Aligned (A := side A C) (B := side B D) (Equiv.sumCongr i j) := by
  refine of_order ((natural_order A).side (natural_order C))
    ((natural_order B).side (natural_order D)) _ ?_ h
  rintro (x | x)
  · exact hi x
  change Fintype.card B + position D (j x) = Fintype.card A + position C x
  rw [Fintype.card_congr i, hj]

end

end FTQCLean.AharonovBenOr.LevelReduction.CircuitCode
