/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.ExtractionLimits.CodeTransfer
import FTQCLean.Stabilizer.Hilbert.Preparation.CutSyndrome

/-!
# A cut test for approximate extraction with classical postprocessing

The reported syndrome and correction may depend arbitrarily on the entire
refined record. Each column of a target line lives in a single output
syndrome sector. Restrict to a basis of checks and apply the stabilizer
Schmidt bound there. The normalization cost is the sum of the input-column
energies, independent of the number of branches.
-/

open Matrix Finset Pauli ManyBody
open scoped Matrix.Norms.Frobenius

/-- The squared Frobenius norm resolved in the reference basis. -/
theorem Matrix.frobenius_sq_cols {I J : Type} [Fintype I] [Fintype J] (X : Matrix I J ℂ) :
    ‖X‖ ^ 2 = ∑ j, ‖(WithLp.toLp 2 (X.col j) : EuclideanSpace ℂ I)‖ ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity), sum_comm]
  simp only [EuclideanSpace.norm_sq_eq, Matrix.col_apply, Real.rpow_two]

namespace StabCode

variable {ι B : Type} [Fintype ι] [DecidableEq ι] {M : B → Pauli ι} {C : StabCode ι}

local notation "D" => Matrix (ι → F2) (ι → F2) ℂ

/-- Cost of a single refined Kraus branch. We use the input-dependent cut
ranks even when the different input columns have very different energies. -/
theorem IsGeneratedBy.frameLine_le (hM : C.IsGeneratedBy M) (A : Finset ι)
    (s : B → F2) (F : Pauli ι) (X : D) :
    2 ^ C.cutEbits A * lineWeight (frameLine M s F) X ≤
      ∑ j, (cutRank (X := fun _ => F2) A (X.col j) : ℝ) *
        ‖(WithLp.toLp 2 (X.col j) : EuclideanSpace ℂ (ι → F2))‖ ^ 2 := by
  obtain ⟨J, hJ⟩ := hM.exists_basis_subset
  let G : ↥J → Pauli ι := fun j => M j
  let t : ↥J → F2 := fun j => (s + syndrome M F) j
  let Q := syndromeSpace G t
  let P := frameLine M s F
  have hfix : Q.projMatrix * P = P := by
    refine Matrix.ext fun y j => ?_
    change (Q.projMatrix * P).col j y = P.col j y
    rw [Matrix.col_mul_eq_mulVec_col]
    apply congrFun
    apply Q.projMatrix_mulVec_of_mem
    unfold P
    rw [← Matrix.mulVec_single_one, frameLine, ← Matrix.mulVec_mulVec]
    exact fun b => toMatrix_mulVec_mem_syndromeSpace F
      ((syndromeSpace M s).projMatrix_mulVec_mem _) b
  refine (mul_le_mul_of_nonneg_left (lineWeight_le_proj _ P X hfix) (by positivity)).trans ?_
  rw [frobenius_sq_cols, mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [Matrix.col_mul_eq_mulVec_col]
  have hh := hJ.mul_syndromeMass_le_cutRank A (WithLp.toLp 2 (X.col j)) t
  rw [syndromeMass_eq] at hh
  exact hh

/-- Uniform charge for all columns of one refined Kraus operator.
No trace-preservation condition on the branch is required. -/
theorem IsGeneratedBy.frameLine_cut_bound (hM : C.IsGeneratedBy M) (A : Finset ι)
    (s : B → F2) (F : Pauli ι) (X : D) {m : ℕ}
    (hc : ∀ x, cutRank (X := fun _ => F2) A (X.col x) ≤ 2 ^ m) :
    2 ^ C.cutEbits A * lineWeight (frameLine M s F) X ≤ 2 ^ m * ‖X‖ ^ 2 := by
  refine (hM.frameLine_le A s F X).trans ?_
  rw [frobenius_sq_cols, mul_sum]
  exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (by exact_mod_cast hc j) (sq_nonneg _)

end StabCode

/-- Each ebit of the code beyond the log cut-rank budget halves the
probability of passing the framed Choi test. No record-size hypothesis. -/
theorem KrausFamily.IsTP.cut_score {ι B : Type} [Fintype ι] [DecidableEq ι]
    {M : B → Pauli ι} {C : StabCode ι} {K : KrausFamily (ι → F2) (ι → F2)}
    (hK : K.IsTP) (hM : C.IsGeneratedBy M) (A : Finset ι)
    (s : K.Index → B → F2) (F : K.Index → Pauli ι) {m : ℕ}
    (hc : ∀ i x, cutRank (X := fun _ => F2) A ((K.op i).col x) ≤ 2 ^ m) :
    2 ^ C.cutEbits A * K.frameScore M s F ≤ 2 ^ m := by
  rw [K.frameScore_eq, KrausFamily.instrumentScore, ← mul_div_assoc,
    div_le_iff₀ (by positivity), ← hK.sum_sq_norm, mul_sum, mul_sum]
  exact sum_le_sum fun i _ => hM.frameLine_cut_bound A (s i) (F i) (K.op i) (hc i)
