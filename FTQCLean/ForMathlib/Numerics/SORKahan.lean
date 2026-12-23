/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.Normed.Field.Lemmas

/-!
# Kahan's theorem for successive over-relaxation

Split `A = D - L - U` into diagonal, strictly lower and strictly upper parts. SOR with
relaxation parameter `ω` iterates `x ↦ M_ω x + c` with
`M_ω = (D - ωL)⁻¹ ((1 - ω) D + ω U)` (`sorMatrix`).

* `det_lower`, `det_upper`: both factors are triangular.
* `det_sorMatrix`: `det M_ω = (1 - ω)^n` whatever `A` is.
* `not_tendsto_zero` (**Kahan 1958**): if `|1 - ω| ≥ 1`, i.e. `ω ∉ (0, 2)`, then `M_ω^k ↛ 0`,
  so SOR cannot converge for every starting vector. The proof uses no eigenvalues: `det` is
  continuous, `det 0 = 0`, but `|det M_ω^k| = |1 - ω|^{nk} ≥ 1`.

(Ostrowski–Reich gives the converse for symmetric positive definite `A`.)

## References

* W. Kahan, *Gauss–Seidel methods of solving large systems of linear equations*, PhD thesis,
  Toronto (1958).
* Y. Saad, *Iterative Methods for Sparse Linear Systems*, 2nd ed., §4.2.
-/

open Matrix Finset Filter Topology

namespace SORKahan

variable {n : ℕ}

/-- The SOR iteration matrix `M_ω = (D - ωL)⁻¹ ((1 - ω) D + ω U)` for `A = D - L - U`. -/
noncomputable def sorMatrix (d : Fin n → ℝ) (L U : Matrix (Fin n) (Fin n) ℝ) (ω : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  (diagonal d - ω • L)⁻¹ * ((1 - ω) • diagonal d + ω • U)

variable {d : Fin n → ℝ} {L U : Matrix (Fin n) (Fin n) ℝ} {ω : ℝ}

theorem det_lower (hL : ∀ i j, i ≤ j → L i j = 0) :
    (diagonal d - ω • L).det = ∏ i, d i := by
  have hb : (diagonal d - ω • L).IsLowerTriangular := by
    intro i j hij
    have hij' : i < j := hij
    simp [diagonal_apply_ne _ hij'.ne, hL i j hij'.le]
  rw [det_of_isLowerTriangular _ hb]
  refine prod_congr rfl fun i _ => ?_
  simp [hL i i le_rfl]

theorem det_upper (hU : ∀ i j, j ≤ i → U i j = 0) :
    ((1 - ω) • diagonal d + ω • U).det = (1 - ω) ^ n * ∏ i, d i := by
  have hb : ((1 - ω) • diagonal d + ω • U).IsUpperTriangular := by
    intro i j hij
    have hij' : j < i := hij
    simp [diagonal_apply_ne _ hij'.ne', hU i j hij'.le]
  rw [det_of_isUpperTriangular hb, ← Fin.prod_const n (1 - ω), ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  simp [hU i i le_rfl]

/-- **The SOR determinant**: `det M_ω = (1 - ω)^n`, independently of `A`. -/
theorem det_sorMatrix (hd : ∀ i, d i ≠ 0) (hL : ∀ i j, i ≤ j → L i j = 0)
    (hU : ∀ i j, j ≤ i → U i j = 0) : (sorMatrix d L U ω).det = (1 - ω) ^ n := by
  have hp : ∏ i, d i ≠ 0 := prod_ne_zero_iff.2 fun i _ => hd i
  rw [sorMatrix, det_mul, det_nonsing_inv, Ring.inverse_eq_inv', det_lower hL, det_upper hU]
  field_simp

/-- **Kahan's theorem** (1958): if `ω ≤ 0` or `ω ≥ 2` then the SOR iteration matrices
`M_ω^k` do not tend to `0`, so SOR does not converge for every starting error. Indeed
`|det M_ω^k| = |1 - ω|^{nk} ≥ 1`, while `det` is continuous with `det 0 = 0`. -/
theorem not_tendsto_zero (hn : 0 < n) (hd : ∀ i, d i ≠ 0) (hL : ∀ i j, i ≤ j → L i j = 0)
    (hU : ∀ i j, j ≤ i → U i j = 0) (hω : 1 ≤ |1 - ω|) :
    ¬ Tendsto (fun k : ℕ => sorMatrix d L U ω ^ k) atTop (𝓝 0) := by
  intro h
  have hdet := ((continuous_id.matrix_det).tendsto 0).comp h
  have h0 : (0 : Matrix (Fin n) (Fin n) ℝ).det = 0 := by
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    exact det_zero
  rw [Function.comp_def, id] at hdet
  simp only [id, h0, det_pow, det_sorMatrix hd hL hU] at hdet
  have hge : ∀ k : ℕ, 1 ≤ |((1 - ω) ^ n) ^ k| := fun k => by
    rw [abs_pow, abs_pow]
    exact one_le_pow₀ (one_le_pow₀ hω)
  have := (continuous_abs.tendsto 0).comp hdet
  rw [abs_zero] at this
  have hev := this.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  obtain ⟨k, hk⟩ := hev.exists
  exact absurd (hge k) (not_le.2 hk)

end SORKahan
