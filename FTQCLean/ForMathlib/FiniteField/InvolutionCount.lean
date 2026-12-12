/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.FiniteField.ComplementCount

/-!
# Counting idempotent and involutory matrices over a finite field

Over a field with `q` elements there are `∑_{r ≤ n} [n, r]_q · q ^ ((n - r) r)` idempotent
`n × n` matrices, sorted by rank. When `2 ≠ 0`, the maps `A ↦ (1 - A) / 2` and `E ↦ 1 - 2 E` are
inverse bijections between involutions (`A * A = 1`) and idempotents. The involutions are
therefore counted by the same sum, and those whose `-1`-eigenspace has dimension `r` number
`[n, r]_q · q ^ ((n - r) r)`.

## Main results

* `InvolutionCount.card_idempotent`: the total number of idempotent matrices.
* `InvolutionCount.involutionEquiv`: involutions correspond to idempotents when `2 ≠ 0`.
* `InvolutionCount.card_involution`: the number of involutory matrices when `2 ≠ 0`.
* `InvolutionCount.card_involution_rank`: involutions with `rank (1 - A) = r`.
-/

open Module

namespace InvolutionCount

variable {K : Type*} [Field K] [Fintype K] {n : ℕ}

/-- Idempotent matrices sorted by rank. -/
noncomputable def rankEquiv :
    {A : Matrix (Fin n) (Fin n) K // IsIdempotentElem A} ≃
      Σ r : Fin (n + 1), {A : Matrix (Fin n) (Fin n) K // IsIdempotentElem A ∧ A.rank = r} where
  toFun A := ⟨⟨A.1.rank, Nat.lt_succ_of_le (A.1.rank_le_width)⟩, A.1, A.2, rfl⟩
  invFun x := ⟨x.2.1, x.2.2.1⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨r, hr'⟩, A, hA, hr⟩
    obtain rfl : A.rank = r := hr
    rfl

/-- **Idempotent matrices.** There are `∑_{r ≤ n} [n, r]_q · q ^ ((n - r) r)` idempotent `n × n`
matrices over a field with `q` elements. -/
theorem card_idempotent :
    Nat.card {A : Matrix (Fin n) (Fin n) K // IsIdempotentElem A} =
      ∑ r ∈ Finset.range (n + 1),
        QBinomial.qbinom (Fintype.card K) n r * Fintype.card K ^ ((n - r) * r) := by
  rw [Nat.card_congr rankEquiv, Nat.card_sigma,
    ← Fin.sum_univ_eq_sum_range (fun r =>
      QBinomial.qbinom (Fintype.card K) n r * Fintype.card K ^ ((n - r) * r))]
  exact Finset.sum_congr rfl fun r _ =>
    ComplementCount.card_matrix_idempotent n r (Nat.lt_succ_iff.1 r.2)

/-- When `2 ≠ 0`, involutions correspond to idempotents via `A ↦ (1 - A) / 2`. -/
noncomputable def involutionEquiv (h2 : (2 : K) ≠ 0) :
    {A : Matrix (Fin n) (Fin n) K // A * A = 1} ≃
      {E : Matrix (Fin n) (Fin n) K // IsIdempotentElem E} where
  toFun A := ⟨(2 : K)⁻¹ • (1 - A.1), by
    have hsq : (1 - A.1) * (1 - A.1) = (2 : K) • (1 - A.1) := by
      rw [sub_mul, one_mul, mul_sub, mul_one, A.2, two_smul]
      abel
    unfold IsIdempotentElem
    rw [smul_mul_smul_comm, hsq, smul_smul, mul_assoc, inv_mul_cancel₀ h2, mul_one]⟩
  invFun E := ⟨1 - (2 : K) • E.1, by
    rw [sub_mul, one_mul, mul_sub, mul_one, smul_mul_smul_comm, E.2.eq,
      show (2 : K) * 2 = 2 + 2 by norm_num, add_smul]
    abel⟩
  left_inv A := Subtype.ext (by
    simp only
    rw [smul_smul, mul_inv_cancel₀ h2, one_smul, sub_sub_cancel])
  right_inv E := Subtype.ext (by
    simp only
    rw [sub_sub_cancel, smul_smul, inv_mul_cancel₀ h2, one_smul])

/-- **Involutory matrices.** Over a field with `q` elements and `2 ≠ 0`, there are
`∑_{r ≤ n} [n, r]_q · q ^ ((n - r) r)` matrices with `A * A = 1`. -/
theorem card_involution (h2 : (2 : K) ≠ 0) :
    Nat.card {A : Matrix (Fin n) (Fin n) K // A * A = 1} =
      ∑ r ∈ Finset.range (n + 1),
        QBinomial.qbinom (Fintype.card K) n r * Fintype.card K ^ ((n - r) * r) := by
  rw [Nat.card_congr (involutionEquiv h2), card_idempotent]

/-- **Involutions by eigenspace dimension.** Over a field with `q` elements and `2 ≠ 0`, there are
`[n, r]_q · q ^ ((n - r) r)` involutions `A` with `rank (1 - A) = r`, that is, whose
`-1`-eigenspace has dimension `r`. -/
theorem card_involution_rank (h2 : (2 : K) ≠ 0) (r : ℕ) (hr : r ≤ n) :
    Nat.card {A : Matrix (Fin n) (Fin n) K // A * A = 1 ∧ (1 - A).rank = r} =
      QBinomial.qbinom (Fintype.card K) n r * Fintype.card K ^ ((n - r) * r) := by
  rw [← ComplementCount.card_matrix_idempotent n r hr]
  refine Nat.card_congr ((Equiv.subtypeSubtypeEquivSubtypeInter (fun A => A * A = 1)
    (fun A : Matrix (Fin n) (Fin n) K => (1 - A).rank = r)).symm.trans ?_)
  refine ((involutionEquiv h2).subtypeEquiv fun A => ?_).trans
    (Equiv.subtypeSubtypeEquivSubtypeInter (fun E => IsIdempotentElem E)
      (fun E : Matrix (Fin n) (Fin n) K => E.rank = r))
  simp only [involutionEquiv, Equiv.coe_fn_mk]
  rw [Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero (inv_ne_zero h2))]

end InvolutionCount
