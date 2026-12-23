/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Code.MixedSupport

/-!
# Replacing the exceptional sites preserves exactly the outside marginal
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {X Y Z D C I J : Type}
    {e : Y ≃ D × C} {E : Matrix Y X ℂ} {V : Matrix Z X ℂ} {K L : KrausFamily Y Z}
open scoped ComplexOrder

variable [Fintype D] [DecidableEq C] [DecidableEq D]

theorem replace_patch [DecidableEq Y] (e : Y ≃ D × C) (d b : D) :
    (replacePart e d).op (b, ()) = patch e d b (1 : Matrix Y Y ℂ) := by
  ext x y
  obtain ⟨⟨a, u⟩, rfl⟩ := e.symm.surjective x
  obtain ⟨⟨c, v⟩, rfl⟩ := e.symm.surjective y
  change Matrix.single d b (1 : ℂ) (e (e.symm (a, u))).1 (e (e.symm (c, v))).1 *
    (1 : Matrix C C ℂ)
      (e (e.symm (a, u))).2 (e (e.symm (c, v))).2 =
    if (e (e.symm (a, u))).1 = d then
      (1 : Matrix Y Y ℂ) (e.symm (b, (e (e.symm (a, u))).2)) (e.symm (c, v)) else 0
  simp only [Equiv.apply_symm_apply, Matrix.one_apply, Matrix.single_apply,
    e.symm.injective.eq_iff, Prod.mk.injEq]
  simp only [show d = a ↔ a = d from eq_comm]
  by_cases ha : a = d <;> by_cases hb : b = c <;> simp [ha, hb]

variable [Fintype Y]

theorem replace_action (e : Y ≃ D × C) (d b : D) (A : Matrix Y I ℂ) :
    (replacePart e d).op (b, ()) * A = patch e d b A := by
  classical
  rw [replace_patch, ← patch_mul, Matrix.one_mul]

theorem replace_block (e : Y ≃ D × C) (d b : D) (M : Matrix Y Y ℂ) (x y : Y) :
    let T := (replacePart e d).op (b, ())
    (T * M * Tᴴ) x y = if (e x).1 = d ∧ (e y).1 = d then
      M (e.symm (b, (e x).2)) (e.symm (b, (e y).2)) else 0 := by
  let T := (replacePart e d).op (b, ())
  have he : T * M * Tᴴ = (T * (T * M)ᴴ)ᴴ := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  dsimp only
  rw [he]
  unfold T
  rw [replace_action, replace_action, Matrix.conjTranspose_apply]
  by_cases hx : (e x).1 = d <;> by_cases hy : (e y).1 = d <;>
    simp [patch, Matrix.conjTranspose_apply, hx, hy]

theorem replace_map (e : Y ≃ D × C) (d : D) (M : Matrix Y Y ℂ) (x y : Y) :
    (replacePart e d).map M x y =
      if (e x).1 = d ∧ (e y).1 = d then reduceOutside e M (e x).2 (e y).2 else 0 := by
  rw [KrausFamily.map_apply, Matrix.sum_apply]
  let P := replacePart e d
  change (∑ j : D × Unit, (P.op j * M * (P.op j)ᴴ) x y) = _
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_unique]
  by_cases h : (e x).1 = d ∧ (e y).1 = d
  · rw [ite_eq_left h, reduceOutside]
    exact sum_congr rfl fun b _ => (replace_block e d b M x y).trans (ite_eq_left h)
  rw [ite_eq_right h]
  exact sum_eq_zero fun b _ => (replace_block e d b M x y).trans (ite_eq_right h)

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
