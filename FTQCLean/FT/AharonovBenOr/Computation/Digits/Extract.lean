/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Digits.Joint
import FTQCLean.FT.AharonovBenOr.Computation.Exposure.Bound

/-!
# Comparison after the physical digit circuit
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Seam

open PhysicalClock SupportedChannel SignedClock RecordChronology

variable {W : Target.SetUp Q} {c : Code Q S} {v : Script H S S}
    {P : Book G S m} {L R : Reader G S m}

open Entrance

variable {E : Ports}

theorem mixed_adjoint {U V X : Type} [Fintype V] [Fintype X]
    (L : KrausFamily U V) (R : KrausFamily V X) (M : Matrix X X ℂ) :
    (R.comp L).adjoint.map M = L.adjoint.map (R.adjoint.map M) := by
  change ∑ p : R.Index × L.Index,
    (R.op p.1 * L.op p.2)ᴴ * M * ((R.op p.1 * L.op p.2)ᴴ)ᴴ =
      ∑ i, (L.op i)ᴴ * (∑ j, (R.op j)ᴴ * M * ((R.op j)ᴴ)ᴴ) * ((L.op i)ᴴ)ᴴ
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp only [Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_mul,
    Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc]

def extract (a : Adapter Q (words E T)) (D : Device Q B C) :
    KrausFamily (Wire (grid B E) T) (Wire C Q) :=
  (D.comp (a.unpack B)).reindex (collect B E T) (Equiv.refl _)

theorem extract_tp (a : Adapter Q (words E T)) {D : Device Q B C} (h : D.IsTP) :
    (extract a D).IsTP :=
  (h.comp (a.unpack_tp _)).reindex _ _

theorem extract_pull (a : Adapter Q (words E T)) (D : Device Q B C) (X : Act Q C C) :
    (extract a D).adjoint.map X =
      ((a.unpack _).adjoint.map (D.adjoint.map X)).submatrix (collect B E T) (collect B E T) := by
  have hh := pull_reindex (D.comp (a.unpack B)) (collect B E T) (Equiv.refl _) X
  rw [mixed_adjoint] at hh
  exact hh

local instance emptyExtraction : IsEmpty start.Carrier := ⟨fun x => Empty.elim x⟩

theorem extract_at [DecidableEq O] (a : Adapter Q (words E T)) (D : Device Q B C)
    (x : Wire A Q) (f : Wire C Q → O) (y : Wire (grid A E) T)
    {N : Device T (grid A E) (grid B E)} {M : Pull T (grid A E) (grid B E)}
    (he : Point.Matches y (a.load x) N.adjoint.map M) (z : O) :
    born f ((extract a D).map (N.map (density y))) z =
      ((gather M) ((a.unpack _).adjoint.map (D.adjoint.map (test f z)))
        (a.input x) (a.input x)).re := by
  rw [born, ← trace_test, Matrix.trace_mul_comm, (extract a D).trace_map_mul,
    N.trace_map_mul, density, (prepare y).trace_map_mul, Matrix.one_mul,
    Matrix.trace, Fintype.sum_unique, Matrix.diag_apply, Point.prepared, he, extract_pull]
  rfl

end Seam

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
