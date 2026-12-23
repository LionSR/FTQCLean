/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Bank.Universal
import FTQCLean.FT.AharonovBenOr.Computation.Digits.Headline

/-!
# Matrix coefficients of a linear pullback in a doubled wire alphabet
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Transit

open Selector PhysicalClock SupportedChannel

/-- Pair the row and column at each physical site. -/
def twins (A Q : Ports) : Wire A (grid Q Q) ≃ Wire A Q × Wire A Q where
  toFun x := (fun i => (x i).1, fun i => (x i).2)
  invFun x i := (x.1 i, x.2 i)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Order the indices so that composition of pullbacks becomes ordinary
matrix multiplication in forward circuit order. -/
def matrix : (Act T B B →ₗ[ℂ] Act Q A A) →ₗ[ℂ]
    Matrix (Wire B (grid T T)) (Wire A (grid Q Q)) ℂ where
  toFun L := Matrix.of fun y x =>
    L (Matrix.single (twins B T y).1 (twins B T y).2 1) (twins A Q x).1 (twins A Q x).2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem matrix_apply (L : Act T B B →ₗ[ℂ] Act Q A A)
    (y : Wire B (grid T T)) (x : Wire A (grid Q Q)) :
    matrix L y x =
      L (Matrix.single (twins B T y).1 (twins B T y).2 1) (twins A Q x).1 (twins A Q x).2 :=
  rfl

theorem entries (L : Act T B B →ₗ[ℂ] Act Q A A) (M : Act T B B) (x y : Wire A Q) :
    L M x y = ∑ a, ∑ b, M a b * L (Matrix.single a b 1) x y := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single M]
  simp only [map_sum, Matrix.sum_apply]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [← smul_eq_mul, ← Matrix.smul_apply, ← map_smul, Matrix.smul_single, smul_eq_mul, mul_one]

theorem matrix_comp (L : Act T B B →ₗ[ℂ] Act Q A A) (M : Act X C C →ₗ[ℂ] Act T B B) :
    matrix (L.comp M) = matrix M * matrix L := by
  ext i j
  rw [matrix_apply, LinearMap.comp_apply, entries, Matrix.mul_apply,
    ← Equiv.sum_comp (twins B T).symm, Fintype.sum_prod_type]
  simp only [matrix_apply, Equiv.apply_symm_apply]

theorem matrix_injective : Function.Injective (matrix (A := A) (B := B) (T := T) (Q := Q)) := by
  intro L R h
  apply LinearMap.ext
  intro M
  ext i j
  rw [entries, entries R]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => congrArg (M a b * ·) ?_
  exact congrArg (fun Z => Z ((twins B T).symm (a, b)) ((twins A Q).symm (i, j))) h

theorem matrix_surjective :
    Function.Surjective (matrix (A := A) (B := B) (T := T) (Q := Q)) := by
  intro Z
  let L : Act T B B →ₗ[ℂ] Act Q A A :=
    { toFun := fun M => Matrix.of fun i j =>
        ∑ a, ∑ b, M a b * Z ((twins B T).symm (a, b)) ((twins A Q).symm (i, j))
      map_add' := by intros; ext; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := by intros; ext; simp [Finset.mul_sum, mul_assoc] }
  refine ⟨L, ?_⟩
  ext x y
  simp [matrix_apply, L, Matrix.single_apply, ite_and]

end Transit

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
