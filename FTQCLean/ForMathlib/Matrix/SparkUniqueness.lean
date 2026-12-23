/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Matrix.CoherenceNSP

/-!
# Uniqueness of sparse representations from coherence

* `eq_zero_of_support_small` (**spark bound**): with unit-norm columns and coherence `μ`, any
  `v` with `A v = 0` supported on a set `T` with `(#T - 1) μ < 1` vanishes. So every set of
  fewer than `1 + 1/μ` columns is linearly independent: `spark(A) ≥ 1 + 1/μ`;
* `sparse_unique` (**Donoho–Elad**): if `(2s - 1) μ < 1`, two `s`-sparse vectors with the same
  measurements `A x = A x'` are equal.

## References

* D. L. Donoho, M. Elad, *Optimally sparse representation in general (nonorthogonal)
  dictionaries via ℓ¹ minimization*, PNAS 100 (2003).
-/

open Finset Matrix

namespace NullSpaceProperty

variable {m n : Type*} [Fintype m] [Fintype n]

/-- **Spark bound**: few columns are independent. -/
theorem eq_zero_of_support_small {A : Matrix m n ℝ} {μ : ℝ}
    (hdiag : ∀ j, gram A j j = 1) (hcoh : ∀ j k, j ≠ k → |gram A j k| ≤ μ) {T : Finset n}
    (hT : ((#T : ℝ) - 1) * μ < 1) {v : n → ℝ} (hv : A *ᵥ v = 0) (hsupp : ∀ k ∉ T, v k = 0) :
    v = 0 := by
  classical
  have hnorm : norm1 v = l1 T v := by
    rw [norm1, l1, l1, ← sum_subset (subset_univ T)]
    intro k _ hk; rw [hsupp k hk, abs_zero]
  have h := l1_le_coherence hdiag hcoh hv T
  rw [hnorm] at h
  have hl : 0 ≤ l1 T v := l1_nonneg T v
  have h0 : l1 T v = 0 := by
    by_contra hne
    have hpos : 0 < l1 T v := lt_of_le_of_ne hl (Ne.symm hne)
    nlinarith
  funext k
  by_cases hk : k ∈ T
  · have : |v k| ≤ l1 T v := single_le_sum (f := fun i => |v i|) (fun _ _ => abs_nonneg _) hk
    have : |v k| = 0 := le_antisymm (by linarith) (abs_nonneg _)
    simpa using this
  · exact hsupp k hk

/-- **Uniqueness of sparse solutions**. -/
theorem sparse_unique {A : Matrix m n ℝ} {μ : ℝ} (hμ : 0 ≤ μ)
    (hdiag : ∀ j, gram A j j = 1) (hcoh : ∀ j k, j ≠ k → |gram A j k| ≤ μ) {s : ℕ}
    (hs : (2 * s - 1 : ℝ) * μ < 1) {x x' : n → ℝ} (hx : Sparse s x) (hx' : Sparse s x')
    (hA : A *ᵥ x = A *ᵥ x') : x = x' := by
  classical
  set T := (univ.filter fun i => x i ≠ 0) ∪ univ.filter fun i => x' i ≠ 0
  have hT : (#T : ℝ) ≤ 2 * s := by
    have : #T ≤ 2 * s := by
      calc #T ≤ _ := card_union_le _ _
        _ ≤ s + s := add_le_add hx hx'
        _ = 2 * s := by ring
    exact_mod_cast this
  have hv : A *ᵥ (x - x') = 0 := by rw [mulVec_sub, hA, sub_self]
  have hsupp : ∀ k ∉ T, (x - x') k = 0 := by
    intro k hk
    simp only [T, mem_union, mem_filter, mem_univ, true_and, not_or, not_not] at hk
    simp [hk.1, hk.2]
  have h := eq_zero_of_support_small hdiag hcoh (T := T) (by nlinarith) hv hsupp
  exact sub_eq_zero.mp h

end NullSpaceProperty
