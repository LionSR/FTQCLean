/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Compiler.FinitePrecision.Scales
import Mathlib.Data.Matrix.Basis

/-!
# One fixed precision offset suffices

The constant below converts an entrywise bound to an operator
norm bound. Its exact value is irrelevant for computability.
The same offset pays for the number of commutators.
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

def width (d : ℕ) : ℝ :=
  ∑ i : Fin d, ∑ j : Fin d, ‖Matrix.single i j (1 : ℂ)‖

theorem width_nonneg : 0 ≤ width d := by
  unfold width
  positivity

theorem op_bound (A : Mat) {ε : ℝ} (h : ∀ i j, ‖A i j‖ ≤ ε) :
    ‖A‖ ≤ width d * ε := by
  calc
    _ = ‖∑ i, ∑ j, Matrix.single i j (A i j)‖ :=
      congrArg norm (Matrix.matrix_eq_sum_single A)
    _ ≤ ∑ i, ∑ j, ‖Matrix.single i j (A i j)‖ :=
      (norm_sum_le _ _).trans (sum_le_sum fun _ _ => norm_sum_le _ _)
    _ ≤ ∑ i : N, ∑ j : N, ‖Matrix.single i j (1 : ℂ)‖ * ε := by
      refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
      have he : Matrix.single i j (A i j) = A i j • Matrix.single i j (1 : ℂ) :=
        by rw [Matrix.smul_single, smul_eq_mul, mul_one]
      rw [he, norm_smul, mul_comm]
      exact mul_le_mul_of_nonneg_left (h i j) (norm_nonneg _)
    _ = _ := by simp only [width, Finset.sum_mul]

structure Offset (d b : ℕ) : Prop where
  pos : 1 ≤ b
  entries : 64 * width d * radius b ≤ 1
  turns : 20 * (↑(d - 1 : ℕ) : ℝ) * radius b ≤ 1

theorem choose_offset (d : ℕ) : ∃ b : ℕ, Offset d b := by
  obtain ⟨b, hp, hb⟩ := offset_exists
    (max (64 * width d) (20 * (↑(d - 1 : ℕ) : ℝ)))
  rw [max_mul_of_nonneg _ _ (radius_pos _).le, max_le_iff] at hb
  exact ⟨b, hp, hb.1, hb.2⟩

end

end FTQCLean.AharonovBenOr.FinitePrecision
