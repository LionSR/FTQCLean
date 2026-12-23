/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Channel.Diamond
import QICLean.Analysis.Norm.KroneckerOperatorNorm

/-!
# Two-sided ideal estimate for the trace norm

The test matrix need not be Hermitian. The proof also works with
an empty reference system.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F H K S : Ports} {G : Alphabet Q} {J O : Type}

variable {m k r : ℕ} {P : Book G S m} {c : Coding Q S}
open scoped Matrix.Norms.L2Operator

variable {X Y : Type} [Fintype X] [DecidableEq X]
local notation "Mat" => Matrix X X ℂ

theorem trace_left (A M : Mat) :
    rectangularTraceNorm (A * M) ≤ ‖A‖ * rectangularTraceNorm M := by
  apply rectangularTraceNorm_le_of_forall_contraction
  intro U hU
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have hn : ‖Aᴴ * U‖ ≤ ‖A‖ := by
    refine (norm_mul_le _ _).trans ?_
    rw [Matrix.l2_opNorm_conjTranspose]
    exact mul_le_of_le_one_right (norm_nonneg _) hU
  have h := norm_trace_mul_le_l2_opNorm_mul_rectangularTraceNorm Mᴴ (Aᴴ * U)
  rw [rectangularTraceNorm_conjTranspose] at h
  exact h.trans (mul_le_mul_of_nonneg_right hn (rectangularTraceNorm_nonneg M))

theorem trace_both (A B M : Mat) {a b : ℝ} (ha : ‖A‖ ≤ a) (hb : ‖B‖ ≤ b) :
    rectangularTraceNorm (A * M * Bᴴ) ≤ b * (a * rectangularTraceNorm M) := by
  rw [← rectangularTraceNorm_conjTranspose, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose]
  refine (trace_left B _).trans ?_
  rw [rectangularTraceNorm_conjTranspose]
  exact mul_le_mul hb ((trace_left A M).trans
    (mul_le_mul_of_nonneg_right ha (rectangularTraceNorm_nonneg _)))
    (rectangularTraceNorm_nonneg _) ((norm_nonneg _).trans hb)

theorem trace_difference (A B M : Mat) {q : ℝ}
    (ha : ‖A‖ ≤ 1) (hb : ‖B‖ ≤ 1) (hd : ‖A - B‖ ≤ q) :
    rectangularTraceNorm (A * M * Aᴴ - B * M * Bᴴ) ≤ 2 * q * rectangularTraceNorm M := by
  have he : A * M * Aᴴ - B * M * Bᴴ =
      (A - B) * M * Aᴴ + B * M * (A - B)ᴴ := by
    rw [Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_sub]
    abel
  rw [he]
  refine (rectangularTraceNorm_add_le _ _).trans
    ((add_le_add (trace_both _ _ M hd ha) (trace_both _ _ M hb hd)).trans ?_)
  exact le_of_eq (by ring)

theorem tensor_identity_bound [Fintype Y] [DecidableEq Y] (A : Mat) :
    ‖A ⊗ₖ (1 : Matrix Y Y ℂ)‖ ≤ ‖A‖ := by
  cases isEmpty_or_nonempty Y
  · rw [Subsingleton.elim (_ ⊗ₖ _) (0 : Matrix (X × Y) (X × Y) ℂ), norm_zero]
    exact norm_nonneg _
  exact (Matrix.l2_opNorm_kronecker_one A).le

end

end FTQCLean.AharonovBenOr.LevelReduction
