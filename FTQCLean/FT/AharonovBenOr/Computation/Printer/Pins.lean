/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Printer.Machine
import FTQCLean.FT.AharonovBenOr.Printer.Wiring.Outcomes

/-!
# Reindex a quantum channel to the physical pins of an installation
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

open CircuitCode

variable {E : KrausFamily (Wire A Q) (Wire C T)} {D : KrausFamily (Wire F T) (Wire B Q)}
    {W : Alphabet T} {μ ε : ℝ} {i : C ≃ X} {o : F ≃ Y}

def inputPins (E : KrausFamily (Wire A Q) (Wire C T)) (i : C ≃ X) :=
  E.reindex (Equiv.refl _) (move T i).symm

def outputPins (D : KrausFamily (Wire F T) (Wire B Q)) (o : F ≃ Y) :=
  D.reindex (move T o).symm (Equiv.refl _)

theorem reindex_forward {U V R S : Type} [Fintype U] [Fintype R]
    (K : KrausFamily U V) (x : R ≃ U) (y : S ≃ V) (M : Matrix U U ℂ) :
    (K.reindex x y).map (M.submatrix x x) = (K.map M).submatrix y y := by
  rw [KrausFamily.map_apply, KrausFamily.map_apply, Matrix.submatrix_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [KrausFamily.reindex_op, Matrix.conjTranspose_submatrix,
    Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]

theorem pin_input (i : C ≃ X) (M : Act Q A A) :
    ((inputPins E i).map M).submatrix (move T i) (move T i) = E.map M := by
  have he : (inputPins E i).map M = (E.map M).submatrix (move T i).symm (move T i).symm :=
    reindex_forward E (Equiv.refl _) (move T i).symm M
  rw [he]
  ext x y
  simp only [Matrix.submatrix_apply, Equiv.symm_apply_apply]

theorem pin_output (o : F ≃ Y) (M : Act T Y Y) :
    D.map (M.submatrix (move T o) (move T o)) = (outputPins D o).map M := by
  have he := reindex_forward D (move T o).symm (Equiv.refl _)
    (M.submatrix (move T o) (move T o))
  have hh : (M.submatrix (move T o) (move T o)).submatrix (move T o).symm (move T o).symm =
      M := by
    ext x y
    simp only [Matrix.submatrix_apply, Equiv.apply_symm_apply]
  rw [hh] at he
  exact he.symm

theorem same_bridge {K : Device T C F} {N : Device T X Y}
    (h : SameChannel K N i o) :
    bridgeMap E D K.map = bridgeMap (inputPins E i) (outputPins D o) N.map := by
  refine LinearMap.ext fun M => ?_
  change D.map (K.map (E.map M)) = (outputPins D o).map (N.map ((inputPins E i).map M))
  rw [← pin_input (E := E) i M, h, pin_output]

end Seam

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
