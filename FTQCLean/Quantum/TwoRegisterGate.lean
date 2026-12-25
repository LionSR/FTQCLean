/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# A gate on two registers that leaves one unaltered acts on the other alone

Gottesman, Section 9.2.1, p. 146, explaining why the classical definition of a convolutional
code does not carry over: "Any non-trivial two-qubit gate alters both of the qubits, whereas a
gate between bits can alter one bit conditionally while leaving the other unchanged."

A unitary `U` on `A ⊗ B` leaves the register `A` unaltered when it leaves every observable of
`A` unchanged, `U† (K ⊗ 1) U = K ⊗ 1` (equivalently, the reduced state of `A` is the same for
every input). Then `U` commutes with every `K ⊗ 1`, so it lies in the commutant
`1 ⊗ M_B`: `U = 1 ⊗ V`, a gate on `B` alone (`Matrix.exists_eq_one_kronecker_of_conj_eq`). In the
same way a gate that leaves `B` unaltered is `W ⊗ 1`
(`Matrix.exists_eq_kronecker_one_of_conj_eq`). So a gate that is not a gate on one register
alone alters both registers.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 31 March
2026), Section 9.2.1, p. 146.
-/

open scoped Kronecker

namespace Matrix

variable {a b : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

/-- **A gate that leaves the first register unaltered acts on the second alone** (Gottesman,
Section 9.2.1, p. 146). If a unitary `U` on `A ⊗ B` leaves every observable `K ⊗ 1` of the first
register unchanged, `U† (K ⊗ 1) U = K ⊗ 1`, then `U = 1 ⊗ V`. -/
theorem exists_eq_one_kronecker_of_conj_eq {U : Matrix (a × b) (a × b) ℂ} (hU : U * Uᴴ = 1)
    (h : ∀ K : Matrix a a ℂ, Uᴴ * (K ⊗ₖ (1 : Matrix b b ℂ)) * U = K ⊗ₖ 1) :
    ∃ V : Matrix b b ℂ, U = 1 ⊗ₖ V := by
  have hc : ∀ K : Matrix a a ℂ, K ⊗ₖ (1 : Matrix b b ℂ) * U = U * (K ⊗ₖ 1) := fun K =>
    calc K ⊗ₖ (1 : Matrix b b ℂ) * U = U * Uᴴ * (K ⊗ₖ 1) * U := by rw [hU, Matrix.one_mul]
      _ = U * (Uᴴ * (K ⊗ₖ 1) * U) := by simp only [Matrix.mul_assoc]
      _ = U * (K ⊗ₖ 1) := by rw [h]
  -- every block `(U (p, i) (q, j))_{p q}` commutes with every matrix, so it is a scalar
  have hs : ∀ i j : b, (of fun p q => U (p, i) (q, j)) ∈ Set.range (scalar a) := fun i j =>
    mem_range_scalar_iff_commute_single'.2 fun x y => by
      rw [commute_iff_eq]
      ext p q
      have hpq := congrFun (congrFun (hc (single x y 1)) (p, i)) (q, j)
      simpa [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply]
        using hpq
  choose c hc' using hs
  refine ⟨of c, ?_⟩
  ext ⟨x, i⟩ ⟨y, j⟩
  have := congrFun (congrFun (hc' i j) x) y
  simp only [scalar_apply, diagonal_apply, of_apply] at this
  rw [← this, kroneckerMap_apply, Matrix.one_apply, of_apply]
  split_ifs <;> simp

/-- **A gate that leaves the second register unaltered acts on the first alone**: if a unitary
`U` on `A ⊗ B` leaves every observable `1 ⊗ K` of the second register unchanged, then
`U = W ⊗ 1`. -/
theorem exists_eq_kronecker_one_of_conj_eq {U : Matrix (a × b) (a × b) ℂ} (hU : U * Uᴴ = 1)
    (h : ∀ K : Matrix b b ℂ, Uᴴ * ((1 : Matrix a a ℂ) ⊗ₖ K) * U = 1 ⊗ₖ K) :
    ∃ W : Matrix a a ℂ, U = W ⊗ₖ 1 := by
  have hc : ∀ K : Matrix b b ℂ, (1 : Matrix a a ℂ) ⊗ₖ K * U = U * (1 ⊗ₖ K) := fun K =>
    calc (1 : Matrix a a ℂ) ⊗ₖ K * U = U * Uᴴ * (1 ⊗ₖ K) * U := by rw [hU, Matrix.one_mul]
      _ = U * (Uᴴ * (1 ⊗ₖ K) * U) := by simp only [Matrix.mul_assoc]
      _ = U * (1 ⊗ₖ K) := by rw [h]
  have hs : ∀ x y : a, (of fun p q => U (x, p) (y, q)) ∈ Set.range (scalar b) := fun x y =>
    mem_range_scalar_iff_commute_single'.2 fun i j => by
      rw [commute_iff_eq]
      ext p q
      have hpq := congrFun (congrFun (hc (single i j 1)) (x, p)) (y, q)
      simpa [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply]
        using hpq
  choose c hc' using hs
  refine ⟨of c, ?_⟩
  ext ⟨x, i⟩ ⟨y, j⟩
  have := congrFun (congrFun (hc' x y) i) j
  simp only [scalar_apply, diagonal_apply, of_apply] at this
  rw [← this, kroneckerMap_apply, Matrix.one_apply, of_apply]
  split_ifs <;> simp

end Matrix
