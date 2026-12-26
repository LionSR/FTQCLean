/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.Combinatorics.SimpleGraph.Clique

/-!
# The Haemers minrank bound on the independence number

A matrix `M` over a field **fits** a graph `G` if its diagonal entries are nonzero and
`M i j = 0` whenever `i ≠ j` are non-adjacent.

* `submatrix_eq_diagonal`: on an independent set, a fitting matrix is diagonal;
* `card_le_rank` (**Haemers 1979**): every independent set `s` has `#s ≤ rank M`, so
  `α(G) ≤ minrank(G)` over any field;
* `adj_add_one_fits`: `A + I` fits `G` over every field, so `α(G) ≤ rank_K (A + I)` for every
  field `K` (`card_le_rank_adj_add_one`). Over `𝔽₂` this can be far smaller than `n`; for a
  disjoint union of `t` cliques it is `t = α`.

The bound also controls the Shannon capacity, since tensor powers of a fitting matrix fit the
strong powers of `G`; for the Petersen graph and many Kneser graphs it beats the Lovász theta
function.

## References

* W. Haemers, *On some problems of Lovász concerning the Shannon capacity of a graph*,
  IEEE Trans. Inform. Theory 25 (1979).
-/

open Matrix Finset

namespace HaemersBound

variable {V K : Type*} [Fintype V] [DecidableEq V] [Field K] (G : SimpleGraph V)

/-- `M` fits `G`. -/
def Fits (M : Matrix V V K) : Prop :=
  (∀ i, M i i ≠ 0) ∧ ∀ i j, i ≠ j → ¬ G.Adj i j → M i j = 0

variable {G}

omit [Fintype V] in
theorem submatrix_eq_diagonal {M : Matrix V V K} (hM : Fits G M) {s : Finset V}
    (hs : G.IsIndepSet (s : Set V)) :
    M.submatrix (fun i : s => (i : V)) (fun i : s => (i : V)) =
      diagonal fun i : s => M i i := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · have hne : (i : V) ≠ j := fun h => hij (Subtype.ext h)
    rw [submatrix_apply, diagonal_apply_ne _ hij]
    exact hM.2 _ _ hne (hs i.property j.property hne)

omit [Fintype V] [DecidableEq V] in
/-- **The Haemers bound**. -/
theorem card_le_rank [Finite V] {M : Matrix V V K} (hM : Fits G M) {s : Finset V}
    (hs : G.IsIndepSet (s : Set V)) : #s ≤ M.rank := by
  classical
  have := Fintype.ofFinite V
  have h := rank_submatrix_le M (fun i : s => (i : V)) (fun i : s => (i : V))
  rw [submatrix_eq_diagonal hM hs, rank_diagonal] at h
  have hall : (univ.filter fun i : s => M i i ≠ 0) = univ := filter_true_of_mem fun i _ => hM.1 i
  have e : Fintype.card {i : s // M i i ≠ 0} = #s := by
    rw [Fintype.card_subtype, hall, card_univ, Fintype.card_coe]
  omega

variable [DecidableRel G.Adj]

omit [Fintype V] in
theorem adj_add_one_fits : Fits G (G.adjMatrix K + 1) := by
  refine ⟨fun i => by simp, fun i j hij hadj => ?_⟩
  simp [SimpleGraph.adjMatrix_apply, hadj, Matrix.one_apply_ne hij]

omit [Fintype V] in
/-- `α(G) ≤ rank_K (A + I)` over every field `K`. -/
theorem card_le_rank_adj_add_one [Finite V] {s : Finset V} (hs : G.IsIndepSet (s : Set V)) :
    #s ≤ (G.adjMatrix K + 1).rank :=
  card_le_rank adj_add_one_fits hs

end HaemersBound
