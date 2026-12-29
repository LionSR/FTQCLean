/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Finset.Powerset

/-!
# Cauchy–Binet without ordering the intermediate index

Group the determinant expansion of a rectangular product by the
set of intermediate indices used. Repeated columns contribute zero.
The summands are determinants of products over the individual subsets,
so no choice of ordering, or matching of permutation signs, is needed.
-/

open Finset

namespace Matrix

variable {m n R : Type*} [CommRing R]

/-- Multiply through the selected intermediate coordinates only. -/
def mulOn (A : Matrix m n R) (B : Matrix n m R) (s : Finset n) : Matrix m m R :=
  of fun i j => ∑ a ∈ s, A i a * B a j

@[simp] theorem mulOn_univ [Fintype n] (A : Matrix m n R) (B : Matrix n m R) :
    mulOn A B univ = A * B := rfl

variable [DecidableEq m] [Fintype m] [Fintype n]

private theorem det_mulOn_expansion [DecidableEq n] (A : Matrix m n R)
    (B : Matrix n m R) (s : Finset n) :
    (mulOn A B s).det = ∑ f : m → n, if univ.image f ⊆ s then
      (A.submatrix id f).det * ∏ j, B (f j) j else 0 := by
  have he : Fintype.piFinset (fun _ : m => s) =
      univ.filter (fun f : m → n => univ.image f ⊆ s) := by
    ext f
    simp [Fintype.mem_piFinset, image_subset_iff]
  rw [← sum_filter]
  simp only [det_apply', mulOn, of_apply, prod_univ_sum, mul_sum, he,
    sum_mul, submatrix_apply, id_eq, mul_assoc, prod_mul_distrib]
  rw [sum_comm]

/-- **Cauchy–Binet.** The determinant of a rectangular product is
the sum of the determinants obtained by retaining exactly as many
intermediate coordinates as rows. -/
theorem det_mul_eq_sum_mulOn (A : Matrix m n R) (B : Matrix n m R) :
    (A * B).det =
      ∑ s ∈ powersetCard (Fintype.card m) (univ : Finset n), (mulOn A B s).det := by
  classical
  rw [← mulOn_univ]
  simp_rw [det_mulOn_expansion]
  rw [sum_comm (s := powersetCard _ _)]
  refine sum_congr rfl fun f _ => ?_
  rw [ite_eq_left (subset_univ _)]
  by_cases hf : Function.Injective f
  · have hc : #(univ.image f) = Fintype.card m := card_image_of_injective _ hf
    rw [sum_eq_single_of_mem (univ.image f) (mem_powersetCard.2 ⟨subset_univ _, hc⟩),
      ite_eq_left (Subset.refl _)]
    intro s hs hne
    apply ite_eq_right
    intro h
    exact hne (eq_of_subset_of_card_le h ((mem_powersetCard.1 hs).2.trans hc.symm).le).symm
  · unfold Function.Injective at hf
    push Not at hf
    obtain ⟨i, j, hij, hn⟩ := hf
    have hz : (A.submatrix id f).det = 0 :=
      det_zero_of_column_eq hn fun k => by simp [hij]
    simp [hz]

end Matrix
