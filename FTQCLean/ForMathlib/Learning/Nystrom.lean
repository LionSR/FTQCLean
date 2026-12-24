/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.Order.Star.Real

/-!
# The Nyström approximation of kernel matrices

Order the points so that the landmarks come first and write the kernel matrix as
`K = [[A, B], [Bᴴ, D]]`. The **Nyström approximation** reconstructs `K` from the landmark
columns, `K̃ = [A; Bᴴ] A⁻¹ [A, B] = [[A, B], [Bᴴ, Bᴴ A⁻¹ B]]` (`nystrom`).

* `sub_nystrom`: the error `K - K̃ = [[0, 0], [0, D - Bᴴ A⁻¹ B]]` is the Schur complement.
* `posSemidef_sub_nystrom`: for `K ⪰ 0` and `A ≻ 0`, `K̃ ⪯ K` in the Loewner order.
* `posSemidef_nystrom`: `K̃ ⪰ 0`.
* `trace_sub_nystrom`: the trace error is `tr(D - Bᴴ A⁻¹ B) ≥ 0`, the quantity that
  landmark-selection schemes (leverage scores, DPPs, greedy pivoted Cholesky) control.

## References

* C. K. I. Williams, M. Seeger, *Using the Nyström method to speed up kernel machines*,
  NeurIPS 2000.
* P. Drineas, M. W. Mahoney, *On the Nyström method for approximating a Gram matrix*, JMLR 6
  (2005).
-/

open Matrix

namespace Nystrom

variable {m n : Type*} [Fintype m] [DecidableEq m]
variable {A : Matrix m m ℝ} {B : Matrix m n ℝ} {D : Matrix n n ℝ}

/-- The **Nyström approximation** of `K = [[A, B], [Bᴴ, D]]` from the landmark block `A`:
`K̃ = [[A, B], [Bᴴ, Bᴴ A⁻¹ B]] = [A; Bᴴ] A⁻¹ [A, B]`. -/
noncomputable def nystrom (A : Matrix m m ℝ) (B : Matrix m n ℝ) : Matrix (m ⊕ n) (m ⊕ n) ℝ :=
  fromBlocks A B Bᴴ (Bᴴ * A⁻¹ * B)

/-- **The Nyström error is the Schur complement**: `K - K̃ = [[0, 0], [0, D - Bᴴ A⁻¹ B]]`. -/
theorem sub_nystrom :
    fromBlocks A B Bᴴ D - nystrom A B = fromBlocks 0 0 0 (D - Bᴴ * A⁻¹ * B) := by
  ext (i | i) (j | j) <;> simp [nystrom]

/-- The projection onto the second block. -/
def proj [DecidableEq n] : Matrix n (m ⊕ n) ℝ :=
  Matrix.of fun i j => Sum.elim (fun _ => 0) (fun k => if i = k then 1 else 0) j

omit [Fintype m] [DecidableEq m] in
theorem fromBlocks_zero_eq [Fintype n] [DecidableEq n] (S : Matrix n n ℝ) :
    fromBlocks (0 : Matrix m m ℝ) 0 0 S = (proj (m := m))ᴴ * S * proj := by
  ext (i | i) (j | j) <;> simp [proj, Matrix.mul_apply, Function.swap, Finset.sum_ite_eq']

omit [Fintype m] [DecidableEq m] in
theorem posSemidef_fromBlocks_zero [Finite m] [Finite n] {S : Matrix n n ℝ} (hS : S.PosSemidef) :
    (fromBlocks (0 : Matrix m m ℝ) 0 0 S).PosSemidef := by
  classical
  have := Fintype.ofFinite m
  have := Fintype.ofFinite n
  rw [fromBlocks_zero_eq]; exact hS.conjTranspose_mul_mul_same _

/-- **The Nyström approximation never overshoots**: if `K ⪰ 0` and the landmark block `A ≻ 0`
then `K - K̃ ⪰ 0`. -/
theorem posSemidef_sub_nystrom [Finite n] (hK : (fromBlocks A B Bᴴ D).PosSemidef) (hA : A.PosDef) :
    (fromBlocks A B Bᴴ D - nystrom A B).PosSemidef := by
  let _ : Invertible A := hA.isUnit.invertible
  rw [sub_nystrom]
  exact posSemidef_fromBlocks_zero ((PosDef.fromBlocks₁₁ B D hA).1 hK)

/-- The Nyström approximation itself is positive semidefinite (its Schur complement is `0`). -/
theorem posSemidef_nystrom [Finite n] (hA : A.PosDef) : (nystrom A B).PosSemidef := by
  let _ : Invertible A := hA.isUnit.invertible
  rw [nystrom, PosDef.fromBlocks₁₁ B _ hA, sub_self]
  exact PosSemidef.zero

/-- **Trace error**: `tr(K - K̃) = tr(D - Bᴴ A⁻¹ B) ≥ 0`. -/
theorem trace_sub_nystrom [Fintype n] (hK : (fromBlocks A B Bᴴ D).PosSemidef) (hA : A.PosDef) :
    (fromBlocks A B Bᴴ D - nystrom A B).trace = (D - Bᴴ * A⁻¹ * B).trace ∧
      0 ≤ (D - Bᴴ * A⁻¹ * B).trace := by
  let _ : Invertible A := hA.isUnit.invertible
  refine ⟨by rw [sub_nystrom]; simp [trace, Fintype.sum_sum_type], ?_⟩
  exact ((PosDef.fromBlocks₁₁ B D hA).1 hK).trace_nonneg

end Nystrom
