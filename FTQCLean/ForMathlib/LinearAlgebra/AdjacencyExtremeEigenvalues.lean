/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.LinearAlgebra.HoffmanChromatic

/-!
# Elementary bounds on the smallest and second-largest adjacency eigenvalues

Let `A` be the adjacency matrix of a simple graph `G` on `n` vertices with eigenvalues
`λ₀ ≥ λ₁ ≥ ⋯ ≥ λ_{n-1}`.

* `eigenvalue_last_le_neg_one`: if `G` has an edge then `λ_{n-1} ≤ -1`
  (test vector `e_u - e_v` on an edge `uv`).
* `neg_one_le_eigenvalue_one`: if `n ≥ 2` then `λ₁ ≥ -1`.
* `eigenvalue_one_nonneg`: if two distinct vertices are non-adjacent (`G` is not complete), then
  `λ₁ ≥ 0`.

The last two use the min-max principle on the plane `span {e_u, e_v}`, on which the quadratic
form is `2 a b A_{uv}`. Together with `λ_{n-1} ≥ -λ₀` they locate the extreme eigenvalues of
every graph; for `K_n` the spectrum is `{n - 1, -1, …, -1}`, so the bounds are attained.

## References

* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Springer (2012), §3.
* D. Cvetković, P. Rowlinson and S. Simić, *An Introduction to the Theory of Graph Spectra*,
  Cambridge University Press (2010), §3.
-/

open RCLike Module Finset CourantFischer Matrix

namespace AdjacencyExtremeEigenvalues

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  {n : ℕ} (hn : finrank ℝ (EuclideanSpace ℝ V) = n)
  (hG : (G.adjMatrix ℝ).toEuclideanLin.IsSymmetric)

/-- The standard basis vector. -/
noncomputable abbrev e (u : V) : EuclideanSpace ℝ V := EuclideanSpace.single u 1

lemma inner_e_e (i j : V) :
    inner ℝ ((G.adjMatrix ℝ).toEuclideanLin (e j)) (e i) = G.adjMatrix ℝ i j := by
  simp [EuclideanSpace.inner_single_right, Matrix.toEuclideanLin]

/-- The quadratic form on `span {e_u, e_v}`. -/
lemma form_pair (u v : V) (a b : ℝ) :
    inner ℝ ((G.adjMatrix ℝ).toEuclideanLin (a • e u + b • e v)) (a • e u + b • e v) =
      2 * a * b * G.adjMatrix ℝ u v := by
  simp only [map_add, map_smul, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, inner_e_e]
  have h1 : G.adjMatrix ℝ u u = 0 := by simp
  have h2 : G.adjMatrix ℝ v v = 0 := by simp
  have h3 : G.adjMatrix ℝ v u = G.adjMatrix ℝ u v := by
    simp only [SimpleGraph.adjMatrix_apply, G.adj_comm]
  rw [h1, h2, h3]
  ring

lemma norm_pair {u v : V} (huv : u ≠ v) (a b : ℝ) : ‖a • e u + b • e v‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right,
    EuclideanSpace.inner_single_left, PiLp.single_apply, norm_smul, norm_smul]
  simp [huv]

omit [Fintype V] [DecidableEq V] in
lemma adj_le_one (u v : V) : G.adjMatrix ℝ u v ≤ 1 := by
  rw [SimpleGraph.adjMatrix_apply]; split_ifs <;> norm_num

omit [Fintype V] [DecidableEq V] in
lemma adj_nonneg (u v : V) : 0 ≤ G.adjMatrix ℝ u v := by
  rw [SimpleGraph.adjMatrix_apply]; split_ifs <;> norm_num

include hG in
/-- **`λ_min ≤ -1`** for a graph with at least one edge. -/
theorem eigenvalue_last_le_neg_one (hpos : 0 < n) {u v : V} (h : G.Adj u v) :
    hG.eigenvalues hn ⟨n - 1, by omega⟩ ≤ -1 := by
  have huv := G.ne_of_adj h
  have hm := HoffmanChromatic.min_le G hn hG hpos ((1 : ℝ) • e u + (-1 : ℝ) • e v)
  rw [form_pair G u v, norm_pair huv] at hm
  simp only [SimpleGraph.adjMatrix_apply, h, ↓reduceIte] at hm
  linarith

include hG in
/-- The min-max principle for `λ₁` on the plane `span {e_u, e_v}`. -/
lemma le_eigenvalue_one (hn2 : 2 ≤ n) {u v : V} (huv : u ≠ v) {c : ℝ}
    (hc : ∀ a b : ℝ, c * (a ^ 2 + b ^ 2) ≤ 2 * a * b * G.adjMatrix ℝ u v) :
    c ≤ hG.eigenvalues hn ⟨1, by omega⟩ := by
  set f : Fin 2 → EuclideanSpace ℝ V := ![e u, e v]
  have hli : LinearIndependent ℝ f := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    have hu' := congrArg (fun z : EuclideanSpace ℝ V => z u) hst
    have hv' := congrArg (fun z : EuclideanSpace ℝ V => z v) hst
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.single_eq_same, smul_eq_mul, mul_one,
      ne_eq, huv, not_false_eq_true, PiLp.single_eq_of_ne, mul_zero, add_zero, PiLp.zero_apply,
      huv.symm, zero_add] at hu' hv'
    exact ⟨hu', hv'⟩
  set W := Submodule.span ℝ (Set.range f)
  have hW : finrank ℝ W = 2 := by rw [finrank_span_eq_card hli]; simp
  set k : Fin n := ⟨1, by omega⟩
  set Bot := Submodule.span ℝ (Set.range fun i : (Finset.Ici k) => hG.eigenvectorBasis hn i)
  have hBot : finrank ℝ Bot = n - 1 := by
    rw [finrank_span, Fin.card_Ici]
  obtain ⟨x, hxW, hxB, hx0⟩ := exists_mem_inf_ne_zero hn W Bot (by omega)
  have hle := le_of_mem_bot hn hG k hxB
  rw [re_to_real] at hle
  obtain ⟨d, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hxW
  simp only [Fin.sum_univ_two, f, Matrix.cons_val_zero, Matrix.cons_val_one] at hle hx0
  rw [form_pair G u v, norm_pair huv] at hle
  have hpos : 0 < d 0 ^ 2 + d 1 ^ 2 := by
    rw [← norm_pair huv]; exact pow_pos (norm_pos_iff.2 hx0) 2
  have := hc (d 0) (d 1)
  by_contra hlt
  push Not at hlt
  nlinarith

include hG in
/-- **`λ₁ ≥ -1`** for every graph on at least two vertices. -/
theorem neg_one_le_eigenvalue_one (hn2 : 2 ≤ n) : -1 ≤ hG.eigenvalues hn ⟨1, by omega⟩ := by
  have hcard : 1 < Fintype.card V := by rw [← finrank_euclideanSpace (𝕜 := ℝ), hn]; omega
  obtain ⟨u, v, huv⟩ := Fintype.exists_pair_of_one_lt_card hcard
  refine le_eigenvalue_one G hn hG hn2 huv fun a b => ?_
  have h0 := adj_nonneg G u v
  have h1 := adj_le_one G u v
  nlinarith [sq_nonneg (a + b), sq_nonneg (a - b), mul_nonneg h0 (sq_nonneg (a + b)),
    mul_nonneg (sub_nonneg.2 h1) (add_nonneg (sq_nonneg a) (sq_nonneg b))]

include hG in
/-- **`λ₁ ≥ 0`** for every graph with two distinct non-adjacent vertices. -/
theorem eigenvalue_one_nonneg (hn2 : 2 ≤ n) {u v : V} (huv : u ≠ v) (hna : ¬ G.Adj u v) :
    0 ≤ hG.eigenvalues hn ⟨1, by omega⟩ := by
  refine le_eigenvalue_one G hn hG hn2 huv fun a b => ?_
  simp [SimpleGraph.adjMatrix_apply, hna]

end AdjacencyExtremeEigenvalues
