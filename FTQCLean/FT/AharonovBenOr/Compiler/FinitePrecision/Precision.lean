/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Compiler.FinitePrecision.Matrix
import FTQCLean.FT.AharonovBenOr.Compiler.FinitePrecision.Dimension

/-!
# Precision contract for integer matrix names

At precision k each entry is given in units of two to the
minus k with at most three units of error. Both input names
and comparisons of computed products use this contract.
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

def At (k : ℕ) (X : Grid d) (U : Mat) :=
  ∀ i j, ‖Grid.value X i j - (2 : ℂ) ^ k * U i j‖ ≤ 3

def Names (x : ℕ → Grid d) (U : Mat) := ∀ k, At k (x k) U

theorem rescale (k : ℕ) (x y : ℂ) :
    ‖(2 : ℂ) ^ k * x - (2 : ℂ) ^ k * y‖ = (2 : ℝ) ^ k * ‖x - y‖ := by
  rw [← mul_sub, norm_mul, norm_pow]
  norm_num

theorem radius_cancel (k : ℕ) : (2 : ℝ) ^ k * radius k = 1 := by
  rw [radius, mul_inv_cancel₀ (by positivity)]

theorem scaled_bound (k : ℕ) {x y : ℝ} :
    (2 : ℝ) ^ k * x ≤ y ↔ x ≤ y * radius k := by
  rw [radius, ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]

theorem scaled_entry {U V : Mat} (h : ‖U - V‖ ≤ radius k) (i j : N) :
    ‖(2 : ℂ) ^ k * U i j - (2 : ℂ) ^ k * V i j‖ ≤ 1 := by
  rw [rescale, scaled_bound, one_mul]
  exact (Matrix.norm_apply_le_l2_opNorm (U - V) i j).trans h

theorem At.decoded {X : Grid d} {U : Mat} (h : At k X U) :
    ‖((radius k : ℝ) : ℂ) • Grid.value X - U‖ ≤ width d * (3 * radius k) := by
  apply op_bound
  intro i j
  rw [← scaled_bound, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, ← rescale]
  have hc : (2 : ℂ) ^ k * (radius k : ℂ) = 1 := by exact_mod_cast radius_cancel k
  rw [← mul_assoc, hc, one_mul]
  exact h i j

end

end FTQCLean.AharonovBenOr.FinitePrecision
