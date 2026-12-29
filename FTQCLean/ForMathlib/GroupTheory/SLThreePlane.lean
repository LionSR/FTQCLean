/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.GroupTheory.PlaneRelativeGap
import FTQCLean.ForMathlib.GroupTheory.SLThreeFamily
import Mathlib.Tactic.Abel

/-!
# Uniform displacement under elementary matrices

For three distinct indices `i,j,k` the matrices `Eᵢⱼ(u) Eₖⱼ(v)` form an
additive plane. The two elementary matrices in positions `(i,k)` and
`(k,i)` act by the shears used in the finite relative gap estimate.
Consequently small displacement under unit steps controls arbitrarily
large elementary steps, with no dependence on the prime.
-/

open Matrix CayleyFamily

namespace SLThree

abbrev Mat (R : Type*) [CommRing R] := SpecialLinearGroup (Fin 3) R

variable {i j k : Fin 3} {R : Type*} [CommRing R]

/-- An elementary matrix, regarded as an element of the special linear group. -/
def elem (h : i ≠ j) (r : R) : Mat R :=
  ⟨transvection i j r,det_transvection_of_ne i j h r⟩

@[simp] theorem elem_val (h : i ≠ j) (r : R) : (elem h r).val = transvection i j r := rfl

@[simp] theorem elem_zero (h : i ≠ j) : elem h (0 : R) = 1 := by
  apply Subtype.ext
  exact transvection_zero i j

theorem elem_add (h : i ≠ j) (r s : R) :
    elem h r * elem h s = elem h (r + s) :=
  Subtype.ext (transvection_mul_transvection_same i j h _ _)

theorem elem_comm (h : i ≠ j) (h' : k ≠ j) (r s : R) :
    elem h r * elem h' s = elem h' s * elem h r := by
  apply Subtype.ext
  change transvection i j r * transvection k j s = transvection k j s * transvection i j r
  simp only [transvection,Matrix.add_mul,Matrix.mul_add,Matrix.one_mul,Matrix.mul_one,
    single_mul_single_of_ne _ _ _ _ h'.symm,single_mul_single_of_ne _ _ _ _ h.symm]
  abel

/-- Translate in two rows of column `j`. -/
def plane (h : i ≠ j) (h' : k ≠ j) (u v : R) := elem h u * elem h' v

theorem flip_plane (h : i ≠ j) (h' : k ≠ j) :
    flip (plane h h' : R → R → Mat R) = plane h' h := by
  funext u v
  exact elem_comm h h' v u

theorem shear_plane (h : i ≠ j) (h' : k ≠ j) (h'' : i ≠ k) (u v r : R) :
    elem h'' r * plane h h' u v = plane h h' (u + r*v) v * elem h'' r := by
  apply Subtype.ext
  change transvection i k r * (transvection i j u * transvection k j v) =
    (transvection i j (u + r*v) * transvection k j v) * transvection i k r
  simp only [transvection,Matrix.add_mul,Matrix.mul_add,Matrix.one_mul,Matrix.mul_one,
    single_mul_single_same,single_mul_single_of_ne _ _ _ _ h'.symm,
    single_mul_single_of_ne _ _ _ _ h.symm,single_mul_single_of_ne _ _ _ _ h''.symm,
    single_add,Matrix.mul_zero,Matrix.zero_mul]
  abel

variable {p : ℕ} [NeZero p]

omit [NeZero p] in
theorem plane_additive (h : i ≠ j) (h' : k ≠ j) :
    Plane.Additive (plane h h' : ZMod p → ZMod p → Mat (ZMod p)) := by
  intro u v c d
  rw [plane,plane,plane,mul_assoc,← mul_assoc (elem h' v),elem_comm h' h,
    mul_assoc (elem h c),elem_add,← mul_assoc,elem_add]

theorem movement_four (w : Mat (ZMod p) → ℝ) (h : i ≠ j) :
    movement w (elem h 4) ≤ 16 * movement w (elem h 1) := by
  have twice (x : ZMod p) : movement w (elem h (x+x)) ≤ 4 * movement w (elem h x) := by
    rw [← elem_add]
    linarith only [movement_mul_le w (elem h x) (elem h x)]
  have h1 := twice 1
  have h2 := twice 2
  norm_num at h1 h2
  linarith only [h1,h2]

/-- **Relative gap for elementary matrices.** A bound `B` at the six
unit steps gives a bound `2048 B` at every elementary transvection. -/
theorem movement_elem (w : Mat (ZMod p) → ℝ) {B : ℝ}
    (hw : ∀ (i j : Fin 3) (h : i ≠ j), movement w (elem h 1) ≤ B)
    (h : i ≠ j) (r : ZMod p) :
    movement w (elem h r) ≤ 2048 * B := by
  have ht : ∀ i j : Fin 3, ∃ k, i ≠ k ∧ k ≠ j := by decide
  obtain ⟨k,hik,hkj⟩ := ht i j
  have hs : Plane.Shear (plane h hkj : ZMod p → ZMod p → Mat (ZMod p)) (elem hik 4) 4 :=
    fun u v => shear_plane h hkj hik u v 4
  have hf : Plane.Shear (flip (plane h hkj : ZMod p → ZMod p → Mat (ZMod p)))
      (elem hik.symm 4) 4 := by
    rw [flip_plane]
    exact fun u v => shear_plane hkj h hik.symm u v 4
  have hh := Plane.movement_le (plane_additive _ _) hs hf w r 0
  simp only [plane,elem_zero,mul_one,one_mul] at hh
  linarith only [hh,hw _ _ h,hw _ _ hkj,movement_four w hik,movement_four w hik.symm,
    hw _ _ hik,hw _ _ hik.symm]

end SLThree
