/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Clifford.Hierarchy

/-!
# Transversal `Z`-rotations

The gate `⨂ i, R_{θ i}` on a register, with `R_θ = diag(e^{-iθ}, e^{iθ})` (`Qubit.rot`).

* `Clifford.piKron_rot_eq_diagonal`: it multiplies the basis vector `|s⟩` by
  `e^{-i ∑ θ i} e^{2 i ∑ θ i · s i}`.
* `Clifford.piKron_rot_mul_toMatrix_Z`, `Clifford.piKron_rot_mul_toMatrix_X`: it commutes with `Z j`
  and sends `X j` to `R_{2 θ j} X j`.
* `Clifford.piKron_rot_mem_hierarchy_three`: transversal `T` and `T†`, in any pattern, lie in the
  third level of the Clifford hierarchy.

These are the gates behind the signed transversal `T` of triorthogonal codes, the alternating
`T / T†` of the `[[8, 3, 2]]` code and the alternating `S / S†` of the colour codes (Gottesman,
Chapter 13).
-/

namespace Clifford

open Pauli

/-- A one-qubit `Z`-rotation is unitary. -/
theorem qubit_rot_mem_unitaryGroup (θ : ℝ) : Qubit.rot θ ∈ Matrix.unitaryGroup F2 ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Qubit.rot,
    Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one with a
  change star (Complex.exp ((-1 : ℂ) ^ (a.val + 1) * (θ : ℂ) * Complex.I)) *
      Complex.exp ((-1 : ℂ) ^ (a.val + 1) * (θ : ℂ) * Complex.I) = 1
  rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
  simp [Complex.conj_ofReal, Complex.conj_I]

variable {ι : Type*} [Fintype ι]

/-- The explicit diagonal form of a transversal `Z`-rotation. -/
theorem piKron_rot_eq_diagonal (θ : ι → ℝ) :
    Matrix.piKronecker (fun i => Qubit.rot (θ i)) = Matrix.diagonal fun s : ι → F2 =>
      Complex.exp (-(∑ i, (θ i : ℂ)) * Complex.I) *
        Complex.exp ((∑ i, 2 * (θ i : ℂ) * (s i).val) * Complex.I) := by
  classical
  ext t s
  rw [Matrix.piKronecker_apply, Matrix.diagonal_apply]
  split_ifs with hts
  · subst hts
    simp only [Qubit.rot, Matrix.diagonal_apply_eq]
    rw [← Complex.exp_sum, ← Complex.exp_add, ← add_mul, ← Finset.sum_mul,
      ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    congr 2
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases F2.eq_zero_or_eq_one (t i) with h | h <;> rw [h]
    · simp
    · rw [show (1 : F2).val = 1 from rfl]
      norm_num
      ring
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 hts
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [Qubit.rot, hi])

variable [DecidableEq ι]

/-- A transversal `Z`-rotation commutes with `Z j`. -/
theorem piKron_rot_mul_toMatrix_Z (θ : ι → ℝ) (j : ι) :
    Matrix.piKronecker (fun i => Qubit.rot (θ i)) * toMatrix (Z j) =
      toMatrix (Z j) * Matrix.piKronecker (fun i => Qubit.rot (θ i)) := by
  ext t s
  rw [piKron_rot_eq_diagonal, Matrix.diagonal_mul, Matrix.mul_diagonal, toMatrix_Z_apply]
  split_ifs with hts
  · subst hts; exact mul_comm _ _
  · simp

/-- A transversal `Z`-rotation conjugates `X j` to `R_{2 θ j} X j`. -/
theorem piKron_rot_mul_toMatrix_X (θ : ι → ℝ) (j : ι) :
    Matrix.piKronecker (fun i => Qubit.rot (θ i)) * toMatrix (X j) =
      rot (2 * θ j) j * toMatrix (X j) * Matrix.piKronecker (fun i => Qubit.rot (θ i)) := by
  ext t s
  rw [piKron_rot_eq_diagonal, rot_eq_diagonal, Matrix.diagonal_mul, Matrix.mul_diagonal,
    Matrix.diagonal_mul, toMatrix_X_apply]
  split_ifs with hts
  · subst hts
    have hsum : (∑ i, 2 * (θ i : ℂ) * ((s + Pi.single j 1 : ι → F2) i).val) =
        (-1 : ℂ) ^ (((s + Pi.single j 1 : ι → F2) j).val + 1) * (2 * θ j : ℝ) +
          ∑ i, 2 * (θ i : ℂ) * (s i).val := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
        ← Finset.add_sum_erase _ (fun i => 2 * (θ i : ℂ) * (s i).val) (Finset.mem_univ j),
        ← add_assoc]
      congr 1
      · simp only [Pi.add_apply, Pi.single_eq_same]
        rcases F2.eq_zero_or_eq_one (s j) with h | h <;> rw [h]
        · rw [zero_add, show (1 : F2).val = 1 from rfl, show (0 : F2).val = 0 from rfl]
          push_cast; ring
        · rw [show (1 : F2) + 1 = 0 by decide, show (1 : F2).val = 1 from rfl,
            show (0 : F2).val = 0 from rfl]
          push_cast; ring
      · refine Finset.sum_congr rfl fun i hi => ?_
        simp [Pi.single_eq_of_ne (Finset.ne_of_mem_erase hi)]
    rw [hsum, add_mul, Complex.exp_add]
    ring
  · simp

/-- The rotation `R_{-π/4} = R_{π/4}⁻¹` is a Clifford gate. -/
theorem rot_neg_pi_div_four_mem_clifford (j : ι) :
    (⟨rot (-(Real.pi / 4)) j, rot_mem_unitaryGroup (-(Real.pi / 4)) j⟩ :
      Matrix.unitaryGroup (ι → F2) ℂ) ∈ Clifford ι := by
  have h : (⟨rot (-(Real.pi / 4)) j, rot_mem_unitaryGroup (-(Real.pi / 4)) j⟩ :
      Matrix.unitaryGroup (ι → F2) ℂ) *
      ⟨phaseGate j, rot_mem_unitaryGroup (Real.pi / 4) j⟩ = 1 := by
    refine Subtype.ext ?_
    change rot (-(Real.pi / 4)) j * phaseGate j = 1
    rw [phaseGate, rot_mul_rot, neg_add_cancel, rot_eq_diagonal]
    convert Matrix.diagonal_one with s
    simp
  rw [eq_inv_of_mul_eq_one_left h]
  exact inv_mem (phaseGate_mem_clifford j)

/-- A transversal gate made of `T = R_{π/8}` and `T† = R_{-π/8}`, in any pattern, lies in the third
level `C_3` of the Clifford hierarchy. -/
theorem piKron_rot_mem_hierarchy_three {θ : ι → ℝ}
    (hθ : ∀ i, θ i = Real.pi / 8 ∨ θ i = -(Real.pi / 8))
    (hU : Matrix.piKronecker (fun i => Qubit.rot (θ i)) ∈ Matrix.unitaryGroup (ι → F2) ℂ) :
    (⟨_, hU⟩ : Matrix.unitaryGroup (ι → F2) ℂ) ∈ hierarchy ι 3 := by
  rw [mem_hierarchy_three_iff_generators]
  refine ⟨fun j => ?_, fun j => ?_⟩
  · have hR : (⟨rot (2 * θ j) j, rot_mem_unitaryGroup (2 * θ j) j⟩ :
        Matrix.unitaryGroup (ι → F2) ℂ) ∈ Clifford ι := by
      rcases hθ j with h | h
      · simp only [h, show 2 * (Real.pi / 8) = Real.pi / 4 by ring]
        exact phaseGate_mem_clifford j
      · simp only [h, show 2 * -(Real.pi / 8) = -(Real.pi / 4) by ring]
        exact rot_neg_pi_div_four_mem_clifford j
    convert mul_mem hR (ofPauli (X j)).property using 1
    rw [mul_inv_eq_iff_eq_mul]
    exact Subtype.ext (piKron_rot_mul_toMatrix_X θ j)
  · convert (ofPauli (Z j)).property using 1
    rw [mul_inv_eq_iff_eq_mul]
    exact Subtype.ext (piKron_rot_mul_toMatrix_Z θ j)

end Clifford
