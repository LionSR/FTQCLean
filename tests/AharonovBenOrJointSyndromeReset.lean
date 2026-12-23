/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Syndrome.JointSyndromeReset

/-! Joint-reset checks with non-product report weights and a non-permutation frame. -/

open FTQCLean.AharonovBenOr.TotalSyndromeReset
open FTQCLean.AharonovBenOr.JointSyndromeReset
open scoped Matrix

private abbrev E := Equiv.refl (Fin 2 × (Fin 2 × Fin 2))

private noncomputable def sample : Matrix (Fin 2 × (Fin 2 × Fin 2)) (Fin 2 × (Fin 2 × Fin 2)) ℂ :=
  fun i j => if i.1 = 0 ∧ j.1 = 1 then
    if i.2 = j.2 then if i.2.1 = i.2.2 then 3 else 1 else 100
    else 0

-- A correlated report table: weights 3, 1, 1, 3. Cross-report coherences are excluded.
example :
    reset (secondFrame E) 0 (reset (firstFrame E) 1 sample) (0, 1, 0) (1, 1, 0) = 8 := by
  change reset (secondFrame E) 0 (reset (firstFrame E) 1 sample)
    (E (0, 1, 0)) (E (1, 1, 0)) = _
  rw [second_first, both_apply]
  simp only [and_self, ite_true, Fin.sum_univ_two]
  norm_num [sample]

-- Reversing the two resets gives exactly the same operator, not just a trace identity.
example :
    reset (firstFrame E) 1 (reset (secondFrame E) 0 sample) =
      reset (secondFrame E) 0 (reset (firstFrame E) 1 sample) :=
  commute E 1 0 sample

-- Two resets of the same coordinate with distinct targets do not commute.
example : reset E (0, 0) (reset E (1, 1) sample) ≠
    reset E (1, 1) (reset E (0, 0) sample) := by
  rw [reset_reset, reset_reset]
  intro h
  have hh := congrFun (congrFun h (E (0, 0, 0))) (E (1, 0, 0))
  rw [both_apply, both_apply] at hh
  norm_num [Fin.sum_univ_two, sample] at hh

private noncomputable def rotationMatrix : Matrix (Fin 2) (Fin 2) ℂ :=
  !![3 / 5, -(4 / 5); 4 / 5, 3 / 5]

private noncomputable def rotation : OrthonormalFrame (Fin 2) where
  matrix := rotationMatrix
  adjoint_mul := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
        rotationMatrix, Matrix.one_apply, map_ofNat]
  mul_adjoint := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
        rotationMatrix, Matrix.one_apply, map_ofNat]

private def oneLogical : Unit × Fin 2 ≃ Fin 2 where
  toFun := Prod.snd
  invFun x := ((), x)
  left_inv := by rintro ⟨⟨⟩, _⟩; rfl
  right_inv _ := rfl

-- The physically encoded sector has nonzero off-diagonal entries in the
-- computational basis. Coordinate support is not physical basis support.
example (ρ : Matrix Unit Unit ℂ) :
    rotation.physicalReset oneLogical 0
      (rotation.fromCoordinates (encode oneLogical 1 ρ)) =
      rotation.fromCoordinates (encode oneLogical 0 ρ) :=
  rotation.physical_onFrame oneLogical 0 1 ρ

private noncomputable def unitDensity : Matrix Unit Unit ℂ := fun _ _ => 1

example :
    rotation.fromCoordinates (encode oneLogical 0 unitDensity) 0 1 = (12 : ℂ) / 25 := by
  classical
  have he (i j : Fin 2) :
      encode oneLogical 0 unitDensity i j = if i = 0 ∧ j = 0 then 1 else 0 := by
    by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp [encode, oneLogical, unitDensity, hi, hj]
  rw [OrthonormalFrame.fromCoordinates, Matrix.mul_apply]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, he]
  norm_num [rotation, rotationMatrix, map_ofNat]

example : rotation.matrix 0 1 ≠ 0 := by
  norm_num [rotation, rotationMatrix]
