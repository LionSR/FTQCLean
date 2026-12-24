/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.LinearAlgebra.HaemersBound
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Algebra.BigOperators.Pi

/-!
# The Haemers bound on the Shannon capacity

For a matrix `M` on `V` define its `k`-th tensor power on words `Fin k → V`,
`tpow M k x y = ∏ᵢ M (x i) (y i)`.

* `rank_tpow_le`: `rank (tpow M k) ≤ (rank M)^k`. Every column of `tpow M k` is a tensor
  product of columns of `M`, which expands over a basis of the column space of `M` into a
  combination of the `(rank M)^k` tensor products of basis vectors;
* `card_le_rank_of_diag`: a set on which a matrix is diagonal with nonzero diagonal has size
  at most its rank;
* `code_card_le` (**Haemers 1979**): if `M` fits `G` then every code of length `k` with
  pairwise distinguishable words (some coordinate where the letters differ and are
  non-adjacent) has at most `(rank M)^k` words. Hence the Shannon capacity satisfies
  `Θ(G) ≤ minrank(G)`.

## References

* W. Haemers, *On some problems of Lovász concerning the Shannon capacity of a graph*,
  IEEE Trans. Inform. Theory 25 (1979).
-/

open Matrix Finset Module

namespace HaemersBound

variable {ι V K : Type*} [Fintype V] [DecidableEq V] [Field K]

/-- A matrix that is diagonal with nonzero diagonal on `s` has rank at least `#s`. -/
theorem card_le_rank_of_diag [Finite ι] (N : Matrix ι ι K) (s : Finset ι)
    (hd : ∀ i ∈ s, N i i ≠ 0) (ho : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → N i j = 0) : #s ≤ N.rank := by
  classical
  have := Fintype.ofFinite ι
  have h := rank_submatrix_le N (fun i : s => (i : ι)) (fun i : s => (i : ι))
  have e : N.submatrix (fun i : s => (i : ι)) (fun i : s => (i : ι)) =
      diagonal fun i : s => N i i := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · rw [submatrix_apply, diagonal_apply_ne _ hij]
      exact ho _ i.property _ j.property fun h => hij (Subtype.ext h)
  rw [e, rank_diagonal] at h
  have hall : (univ.filter fun i : s => N i i ≠ 0) = univ :=
    filter_true_of_mem fun i _ => hd i i.property
  have e2 : Fintype.card {i : s // N i i ≠ 0} = #s := by
    rw [Fintype.card_subtype, hall, card_univ, Fintype.card_coe]
  omega

/-- The `k`-th tensor power of a matrix. -/
def tpow (M : Matrix V V K) (k : ℕ) : Matrix (Fin k → V) (Fin k → V) K :=
  fun x y => ∏ i, M (x i) (y i)

omit [Fintype V] [DecidableEq V] in
/-- **Rank of tensor powers**: `rank (tpow M k) ≤ (rank M)^k`. -/
theorem rank_tpow_le [Finite V] (M : Matrix V V K) (k : ℕ) : (tpow M k).rank ≤ M.rank ^ k := by
  classical
  have := Fintype.ofFinite V
  set W := Submodule.span K (Set.range M.col)
  set r := finrank K W
  let b := Module.finBasis K W
  have hcol : ∀ y : V, M.col y = ∑ j, b.repr ⟨M.col y, Submodule.subset_span ⟨y, rfl⟩⟩ j •
      (b j : V → K) := by
    intro y
    have := b.sum_repr ⟨M.col y, Submodule.subset_span ⟨y, rfl⟩⟩
    have h2 := congrArg (fun w : W => (w : V → K)) this
    simp only [Submodule.coe_sum, Submodule.coe_smul] at h2
    exact h2.symm
  set c : V → Fin r → K := fun y j => b.repr ⟨M.col y, Submodule.subset_span ⟨y, rfl⟩⟩ j
  set B : (Fin k → Fin r) → (Fin k → V) → K := fun J x => ∏ i, (b (J i) : V → K) (x i)
  have hT : ∀ y : Fin k → V,
      (tpow M k).col y = ∑ J : Fin k → Fin r, (∏ i, c (y i) (J i)) • B J := by
    intro y
    funext x
    simp only [col_apply, tpow, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, B]
    have : ∀ i, M (x i) (y i) = ∑ j, c (y i) j * (b j : V → K) (x i) := by
      intro i
      have := congrFun (hcol (y i)) (x i)
      simpa [col_apply, c, Finset.sum_apply] using this
    simp only [this]
    rw [prod_univ_sum]
    rw [Fintype.piFinset_univ]
    exact sum_congr rfl fun J _ => prod_mul_distrib
  rw [← finrank_span_range_col]
  calc finrank K (Submodule.span K (Set.range (tpow M k).col))
      ≤ finrank K (Submodule.span K (Set.range B)) := by
        apply Submodule.finrank_mono
        rw [Submodule.span_le]
        rintro _ ⟨y, rfl⟩
        rw [hT y]
        exact Submodule.sum_mem _ fun J _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨J, rfl⟩)
    _ ≤ Fintype.card (Fin k → Fin r) := finrank_range_le_card B
    _ = r ^ k := by simp
    _ = M.rank ^ k := by rw [← finrank_span_range_col]

omit [Fintype V] [DecidableEq V] in
/-- **The Haemers bound on codes**: a fitting matrix bounds every distinguishable code. -/
theorem code_card_le [Finite V] {G : SimpleGraph V} {M : Matrix V V K} (hM : Fits G M) (k : ℕ)
    (C : Finset (Fin k → V))
    (hC : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → ∃ i, x i ≠ y i ∧ ¬ G.Adj (x i) (y i)) :
    #C ≤ M.rank ^ k := by
  refine le_trans (card_le_rank_of_diag (tpow M k) C ?_ ?_) (rank_tpow_le M k)
  · intro x _
    exact prod_ne_zero_iff.mpr fun i _ => hM.1 (x i)
  · intro x hx y hy hxy
    obtain ⟨i, hne, hadj⟩ := hC x hx y hy hxy
    exact prod_eq_zero (mem_univ i) (hM.2 _ _ hne hadj)

end HaemersBound
