/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import QICLean.Algebra.Kronecker.PiKronecker

/-!
# Kronecker products of families of matrices: lemmas not yet in QICLean

The Kronecker product `⨂ i, K i` of a finite family of matrices is QICLean's
`Matrix.piKronecker`. This file holds the generic lemmas about it that QICLean does not have yet.
They contain no coding vocabulary and are to move upstream to QICLean
(`QICLean/Algebra/Kronecker/PiKronecker.lean`).

## Main statements

* `Matrix.piKronecker_update_apply`: an entry of a product operator with one factor replaced.
* `Matrix.piKronecker_update_add`, `Matrix.piKronecker_update_smul_eq_smul`: the product
  operator is linear in each factor.
* `Matrix.piKronecker_pi_smul`: `⨂ i, c i • K i = (∏ i, c i) • ⨂ i, K i`.
* `Matrix.piKronecker_one_add`: `⨂ i, (1 + B i)` as a sum over sets of sites.
-/

open scoped Kronecker

namespace Matrix

variable {ι : Type*} [Fintype ι] {X Y : ι → Type*}

/-- An entry of a product operator whose factor at site `i` is replaced by `M`. -/
theorem piKronecker_update_apply [DecidableEq ι] (K : ∀ i, Matrix (X i) (Y i) ℂ) (i : ι)
    (M : Matrix (X i) (Y i) ℂ) (x : ∀ i, X i) (y : ∀ i, Y i) :
    piKronecker (Function.update K i M) x y = M (x i) (y i) * ∏ j ∈ {i}ᶜ, K j (x j) (y j) := by
  rw [piKronecker_apply, Fintype.prod_eq_mul_prod_compl i, Function.update_self]
  congr 1
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  rw [Function.update_of_ne (by simpa using hj)]

/-- The product operator is additive in each factor. -/
theorem piKronecker_update_add [DecidableEq ι] (K : ∀ i, Matrix (X i) (Y i) ℂ) (i : ι)
    (M N : Matrix (X i) (Y i) ℂ) :
    piKronecker (Function.update K i (M + N)) =
      piKronecker (Function.update K i M) + piKronecker (Function.update K i N) := by
  ext x y
  simp only [add_apply, piKronecker_update_apply, add_mul]

/-- The product operator is homogeneous in each factor. Compare QICLean's
`Matrix.piKronecker_update_smul`, which rescales the factor already present. -/
theorem piKronecker_update_smul_eq_smul [DecidableEq ι] (K : ∀ i, Matrix (X i) (Y i) ℂ) (i : ι)
    (c : ℂ) (M : Matrix (X i) (Y i) ℂ) :
    piKronecker (Function.update K i (c • M)) = c • piKronecker (Function.update K i M) := by
  ext x y
  simp only [smul_apply, piKronecker_update_apply, smul_eq_mul, mul_assoc]

/-- Scalars factor out of a product operator: `⨂ i, c i • K i = (∏ i, c i) • ⨂ i, K i`. The
case of a constant scalar is QICLean's `Matrix.piKronecker_smul`. -/
theorem piKronecker_pi_smul (c : ι → ℂ) (K : ∀ i, Matrix (X i) (Y i) ℂ) :
    piKronecker (fun i ↦ c i • K i) = (∏ i, c i) • piKronecker K := by
  ext x y
  simp [Finset.prod_mul_distrib]

/-- Expansion of a product of single-site operators around the identity:
`⨂ i, (1 + B i) = ∑_S ⨂ i, (B i if i ∈ S, else 1)`, a sum over the sets `S` of sites. -/
theorem piKronecker_one_add [DecidableEq ι] [∀ i, DecidableEq (X i)]
    (B : ∀ i, Matrix (X i) (X i) ℂ) :
    piKronecker (fun i ↦ 1 + B i) =
      ∑ S : Finset ι, piKronecker fun i ↦ if i ∈ S then B i else 1 := by
  ext x y
  simp only [piKronecker_apply, add_apply, sum_apply, add_comm (1 : Matrix _ _ ℂ) _]
  rw [Finset.prod_add (fun i ↦ B i (x i) (y i)) fun i ↦ (1 : Matrix (X i) (X i) ℂ) (x i) (y i),
    Finset.powerset_univ]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [← Finset.prod_mul_prod_compl S, Finset.compl_eq_univ_sdiff]
  congr 1 <;> refine Finset.prod_congr rfl fun i hi ↦ ?_
  · rw [ite_eq_left hi]
  · rw [ite_eq_right (Finset.mem_sdiff.1 hi).2]

end Matrix
