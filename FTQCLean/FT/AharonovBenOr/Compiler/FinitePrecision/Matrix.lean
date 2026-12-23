/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Compiler.FinitePrecision.Complex

/-!
# Matrix values of the integer grid

The stored product is exact before a single final truncation.
All grid coordinates are compared independently.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.FinitePrecision

noncomputable section

open scoped Matrix.Norms.L2Operator
open SolovayKitaev

variable {d n j k a b c m : ℕ} {Γ : Type}

local notation "N" => Fin d
local notation "Mat" => Matrix (Fin d) (Fin d) ℂ
local notation "SU" => Matrix.specialUnitaryGroup (Fin d) ℂ

def Grid.value (A : Grid d) : Mat := Matrix.of fun i j => Digit.value (A i j)

theorem value_add (A B : Grid d) :
    Grid.value (A + B) = Grid.value A + Grid.value B := by
  ext i j
  exact digit_add (A i j) (B i j)

theorem value_diag (n : ℕ) :
    Grid.value (Grid.diag d n) = (n : ℂ) • (1 : Mat) := by
  ext i j
  by_cases h : i = j
  · subst j
    apply Complex.ext <;> simp [Grid.value, Grid.diag, Digit.value, Signed.value]
  simp [Grid.value, Grid.diag, h, digit_zero]

theorem value_times (A B : Grid d) :
    Grid.value (Grid.times A B) = Grid.value A * Grid.value B := by
  ext i j
  simp only [Grid.value, Grid.times, Matrix.of_apply, Matrix.mul_apply,
    digit_sum, digit_times]

theorem value_product (g : Γ → Grid d) (w : Word Γ) :
    Grid.value (product g w) = (w.map (Grid.value ∘ g)).prod := by
  induction w with
  | nil => simp [product, value_diag]
  | cons x w ih => rw [product, value_times, ih, List.map_cons, List.prod_cons]; rfl

theorem value_cut (A : Grid d) (p : ℕ) (hq : 0 < k) (i j : N) :
    ‖Grid.value (Grid.cut p k A) i j - ((p / (k : ℝ) : ℝ) : ℂ) * Grid.value A i j‖ ≤ 2 :=
  digit_cut (A i j) p hq

theorem grid_close {A B : Grid d} {t : ℕ}
    (h : ∀ i j, ‖Grid.value A i j - Grid.value B i j‖ ≤ t) :
    Grid.close t A B = true := by
  rw [Grid.close, decide_eq_true_eq]
  exact fun i j => close_of_norm (h i j)

theorem grid_gap {A B : Grid d} {t : ℕ} (h : Grid.close t A B = true) (i j : N) :
    ‖Grid.value A i j - Grid.value B i j‖ ≤ 2 * t := by
  rw [Grid.close, decide_eq_true_eq] at h
  exact norm_of_close (h i j)

end

end FTQCLean.AharonovBenOr.FinitePrecision
