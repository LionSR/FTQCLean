/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.LinearAlgebra.LaplacianCuts
import FTQCLean.ForMathlib.LinearAlgebra.LaplacianConnectivity

/-!
# Algebraic connectivity is at most the minimum degree (Fiedler)

Let `μ_{N-2}` be the algebraic connectivity (second smallest Laplacian eigenvalue) of a graph on
`N ≥ 2` vertices.

* `cut_singleton`: the cut of a single vertex is its degree;
* `mul_card_compl_le`: `|S| |Sᶜ| ≥ N - 1` for `∅ ≠ S ≠ V`;
* `le_cut` (**edge-cut bound**): `(N - 1) μ_{N-2} ≤ N e(S, Sᶜ)` for every nontrivial cut, so
  `μ_{N-2} ≤ N/(N - 1) · λ'(G)` where `λ'` is the edge connectivity;
* `le_degree` (**Fiedler 1973**): `(N - 1) μ_{N-2} ≤ N deg v` for every vertex `v`, i.e.
  `a(G) ≤ N δ(G)/(N - 1)`.

## References

* M. Fiedler, *Algebraic connectivity of graphs*, Czechoslovak Math. J. 23 (1973).
-/

open Finset LaplacianCuts

namespace FiedlerDegree

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  {n : ℕ} (hn : Module.finrank ℝ (EuclideanSpace ℝ V) = n)
  (hL : (G.lapMatrix ℝ).toEuclideanLin.IsSymmetric)

/-- The edges leaving a single vertex are exactly its incident edges. -/
lemma cut_singleton (v : V) : cut G {v} = G.degree v := by
  simp only [cut, mem_singleton]
  rw [sum_eq_single v]
  · rw [← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter]
    rw [Finset.card_filter]
    push_cast
    refine sum_congr rfl fun j _ => ?_
    by_cases h : G.Adj v j
    · simp [h, G.ne_of_adj h |>.symm]
    · simp [h]
  · intro i _ hi
    simp [hi]
  · simp

omit [DecidableEq V] in
/-- `|S| |Sᶜ| ≥ N - 1` for a nontrivial cut. -/
lemma mul_card_compl_le [DecidableEq V] {S : Finset V} (hS : S.Nonempty) (hSc : Sᶜ.Nonempty) :
    (Fintype.card V : ℝ) - 1 ≤ #S * #Sᶜ := by
  have h1 : (1 : ℝ) ≤ #S := by exact_mod_cast hS.card_pos
  have h2 : (1 : ℝ) ≤ #Sᶜ := by exact_mod_cast hSc.card_pos
  rw [← card_add_compl S]
  nlinarith

include hL in
/-- **Fiedler's edge-cut bound**: `(N - 1) μ_{N-2} ≤ N e(S, Sᶜ)` for every nontrivial cut. -/
theorem le_cut (h2 : 2 ≤ n) {S : Finset V} (hS : S.Nonempty) (hSc : Sᶜ.Nonempty) :
    ((Fintype.card V : ℝ) - 1) * hL.eigenvalues hn ⟨n - 2, by omega⟩ ≤
      Fintype.card V * cut G S := by
  have hf := fiedler_cut G hn hL h2 S
  have hm := mul_card_compl_le hS hSc
  set μ := hL.eigenvalues hn ⟨n - 2, by omega⟩
  have hμ : 0 ≤ μ := by
    have := LaplacianConnectivity.eigenvalues_nonneg (G := G) hn hL ⟨n - 2, by omega⟩
    exact this
  nlinarith

include hL in
/-- **Fiedler's degree bound**: `(N - 1) μ_{N-2} ≤ N deg v` for every vertex `v`. -/
theorem le_degree (h2 : 2 ≤ n) (v : V) :
    ((Fintype.card V : ℝ) - 1) * hL.eigenvalues hn ⟨n - 2, by omega⟩ ≤
      Fintype.card V * G.degree v := by
  have hN : Fintype.card V = n := by rw [← hn, finrank_euclideanSpace]
  have hSc : ({v} : Finset V)ᶜ.Nonempty := by
    rw [← card_pos, card_compl, card_singleton]; omega
  have := le_cut G hn hL h2 (singleton_nonempty v) hSc
  rwa [cut_singleton] at this

end FiedlerDegree
