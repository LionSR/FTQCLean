/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Trellis.MergeRecord.Crossing
import FTQCLean.FT.Surface.Trellis.MergeRecord.Toggle

/-!
# Covariance of the entire measured round

A Pauli translation of the input shifts the reported Z syndrome.
Toggling selected physical readouts absorbs all or part of that
shift. Both the incoming data error and the second extraction
circuit are unrestricted.
-/

open Finset Matrix ZFrame SurfaceComputation
open LatticeSurgery.Seam.Persistent (shift)
open Toric.Extraction (sign_add)

namespace LatticeSurgery.Seam.Parallel.Merged.Deadline

open Memory.Extraction
open Noise (DataBits basis)

variable {m T : ℕ}

section Pauli

variable {P Q : Type} [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (x : P → F2) (H : Matrix Q P F2) (s : Q → F2)

omit [DecidableEq Q] in
theorem project_shift : shift x * project H s = project H (s + H *ᵥ x) * shift x := by
  ext y a
  rw [project, project, Matrix.mul_diagonal, Matrix.diagonal_mul,
    LatticeSurgery.Seam.Persistent.shift_apply]
  by_cases e : y = a + x
  · simp [e, Matrix.mulVec_add]
  simp [e]

theorem measure_shift : shift x * xMeas H s = xMeas H s * shift x := by
  rw [xMeas, Matrix.mul_smul, Matrix.smul_mul, Matrix.sum_mul, Matrix.mul_sum]
  apply congrArg (fun A : QubitOp P => ((2 : ℂ)⁻¹ ^ Fintype.card Q) • A)
  apply sum_congr rfl
  intro g _
  rw [Matrix.mul_smul, Matrix.smul_mul, Time.shift_mul_shift, Time.shift_mul_shift, add_comm]

variable {U : Type} [Fintype U] [DecidableEq U]

omit [DecidableEq Q] in
theorem commute (A : Matrix U P F2) (t : U → F2) (z a : P → F2) :
    shift x * (xMeas A t * (project H s * (zph z * shift a))) =
      F2.sign ℂ (z ⬝ᵥ x) •
        ((xMeas A t * (project H (s + H *ᵥ x) * (zph z * shift a))) * shift x) := by
  rw [← Matrix.mul_assoc, measure_shift, Matrix.mul_assoc, ← Matrix.mul_assoc (shift x),
    project_shift, Matrix.mul_assoc (project _ _), ← Matrix.mul_assoc (shift x),
    shift_mul_zph, Matrix.smul_mul, Matrix.mul_assoc (zph _), Time.shift_mul_shift,
    add_comm x a, ← Time.shift_mul_shift, Matrix.mul_smul, Matrix.mul_smul]
  simp only [Matrix.mul_assoc]

end Pauli

variable {P Z X : Type} [Fintype P] [DecidableEq P] [Fintype Z] [DecidableEq Z]
    [Fintype X] [DecidableEq X] (R : Round P Z X) {f g : Pattern P Z X} {u : Z → F2}

theorem translate (h : Response R f g u) (x : P → F2) (s v : Z → F2) (t : X → F2)
    (align : v + u = R.sz.check *ᵥ x) :
    ∃ b, shift x * R.native f s t = F2.sign ℂ b • (R.native g (s + v) t * shift x) := by
  have eq : s + v + R.zFlip g = s + R.zFlip f + R.sz.check *ᵥ x := by
    rw [h.fz, add_add_add_comm, align]
  refine ⟨R.phase f + (R.dataZ f ⬝ᵥ x) + R.phase g, ?_⟩
  rw [Round.native_eq, Round.native_eq, Round.record_eq, Round.record_eq, eq,
    h.dx, h.dz, h.fx, Matrix.mul_smul, commute, Matrix.smul_mul, smul_smul, smul_smul,
    sign_add _ (R.phase g), mul_assoc _ (F2.sign ℂ (R.phase g)), F2.sign_mul_self, mul_one,
      sign_add]

end LatticeSurgery.Seam.Parallel.Merged.Deadline
