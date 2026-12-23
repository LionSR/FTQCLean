/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Induction.Marginal

/-!
# Why a classical table of basis inputs is insufficient

The sign gate has precisely the same basis density outputs as a
wait. They differ on the off-diagonal block of the physical test,
even before applying any further gates.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {A B C D E F Q X Y Z : Ports}

namespace PhaseTest

def signGate : Matrix Bool Bool ℂ := Matrix.diagonal fun b => if b then -1 else 1

def keep : Bool ≃ Unit × Bool :=
  ⟨fun x => ((), x), Prod.snd, fun _ => rfl, fun _ => rfl⟩

theorem sign_tp : (KrausFamily.single signGate).IsTP := by
  rw [KrausFamily.isTP_iff_effect_eq_one, KrausFamily.effect_single,
    signGate, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  ext x y
  cases x <;> cases y <;> simp

theorem basis_equal (x : Bool) :
    (KrausFamily.single signGate).map (Matrix.single x x 1) =
      (KrausFamily.single (1 : Matrix Bool Bool ℂ)).map (Matrix.single x x 1) := by
  rw [KrausFamily.map_single, KrausFamily.map_single, Matrix.conjTranspose_one,
    Matrix.mul_one, Matrix.one_mul, signGate, Matrix.diagonal_conjTranspose]
  ext i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  cases x <;> cases i <;> cases j <;> simp

theorem reference_detects :
    ¬ SameOutside keep (KrausFamily.single signGate)
        (KrausFamily.single (1 : Matrix Bool Bool ℂ)) := by
  intro h
  have hh := h false true false true
  rw [marginal, marginal, Fintype.sum_unique, Fintype.sum_unique, KrausFamily.map_single,
    KrausFamily.map_single, Matrix.conjTranspose_one, Matrix.mul_one, Matrix.one_mul, signGate,
    Matrix.diagonal_conjTranspose, Matrix.mul_diagonal, Matrix.diagonal_mul] at hh
  norm_num [keep, Matrix.single_apply] at hh

end PhaseTest

end

end FTQCLean.AharonovBenOr.LevelReduction
