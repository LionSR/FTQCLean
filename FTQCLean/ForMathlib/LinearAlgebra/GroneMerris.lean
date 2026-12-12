/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.LinearAlgebra.LaplacianSpectrum

/-!
# The Grone–Merris lower bound `Δ + 1 ≤ μ₀`

Let `L` be the Laplacian of a simple graph `G` with largest eigenvalue `μ₀`.

* `degree_add_one_le`: `dᵥ + 1 ≤ μ₀` for every vertex `v` with `dᵥ > 0`.
* `maxDegree_add_one_le`: `Δ + 1 ≤ μ₀` whenever `G` has an edge.

This improves `LaplacianSpectrum.maxDegree_le_eigenvalue_top` (`Δ ≤ μ₀`) and is attained by the
star `K_{1,Δ}`, whose Laplacian spectrum is `{Δ + 1, 1, …, 1, 0}`.

**Proof.** Take the test vector `x` with `x_v = dᵥ`, `x_u = -1` for the neighbours `u` of `v`
and `x_w = 0` otherwise. The `2 dᵥ` ordered edges through `v` contribute `(dᵥ + 1)²` each to
`∑_{i ∼ j} (xᵢ - xⱼ)² = 2 ⟪L x, x⟫`, and the other terms are nonnegative, so
`⟪L x, x⟫ ≥ dᵥ (dᵥ + 1)²`, while `‖x‖² = dᵥ² + dᵥ = dᵥ (dᵥ + 1)`.

## References

* R. Grone and R. Merris, *The Laplacian spectrum of a graph II*, SIAM J. Discrete Math. 7
  (1994).
-/

open RCLike Module Finset CourantFischer Matrix LaplacianSpectrum

namespace GroneMerris

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  {n : ℕ} (hn : finrank ℝ (EuclideanSpace ℝ V) = n)
  (hL : (G.lapMatrix ℝ).toEuclideanLin.IsSymmetric)

/-- The test vector: `dᵥ` at `v`, `-1` at the neighbours of `v`, `0` elsewhere. -/
noncomputable def vec (v : V) : EuclideanSpace ℝ V :=
  WithLp.toLp 2 fun w => if w = v then (G.degree v : ℝ) else if G.Adj v w then -1 else 0

lemma vec_apply (v w : V) :
    vec G v w = if w = v then (G.degree v : ℝ) else if G.Adj v w then -1 else 0 := rfl

lemma vec_of_adj {v w : V} (h : G.Adj v w) : vec G v w = -1 := by
  simp [vec_apply, (G.ne_of_adj h).symm, h]

omit [DecidableEq V] in
lemma sum_ite_adj (v : V) (c : ℝ) : ∑ w, (if G.Adj v w then c else 0) = G.degree v * c := by
  rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, ← G.neighborFinset_eq_filter,
    G.card_neighborFinset_eq_degree]

lemma norm_sq_vec (v : V) : ‖vec G v‖ ^ 2 = (G.degree v : ℝ) * (G.degree v + 1) := by
  rw [LaplacianSpectrum.norm_sq]
  have : ∀ w, vec G v w ^ 2 =
      (if w = v then (G.degree v : ℝ) ^ 2 else 0) + if G.Adj v w then 1 else 0 := fun w => by
    rw [vec_apply]
    by_cases hw : w = v
    · subst hw; simp
    · by_cases ha : G.Adj v w <;> simp [hw, ha]
  simp_rw [this]
  rw [sum_add_distrib, sum_ite_eq', sum_ite_adj]
  simp only [mem_univ, ↓reduceIte]
  ring

lemma form_ge (v : V) :
    (G.degree v : ℝ) * (G.degree v + 1) ^ 2 ≤
      inner ℝ ((G.lapMatrix ℝ).toEuclideanLin (vec G v)) (vec G v) := by
  rw [LaplacianSpectrum.inner_eq]
  set x := vec G v
  set g : V → V → ℝ := fun i j => if G.Adj i j then (x i - x j) ^ 2 else 0
  have hg : ∀ i j, 0 ≤ g i j := fun i j => by simp only [g]; split_ifs <;> positivity
  have hrow : ∑ j, g v j = G.degree v * (G.degree v + 1) ^ 2 := by
    rw [← sum_ite_adj]
    refine sum_congr rfl fun j _ => ?_
    simp only [g]
    split_ifs with h
    · rw [vec_of_adj G h, show x v = G.degree v by simp [x, vec_apply]]; ring
    · rfl
  have hcol : ∑ i, g i v = G.degree v * (G.degree v + 1) ^ 2 := by
    rw [← sum_ite_adj]
    refine sum_congr rfl fun i _ => ?_
    simp only [g, G.adj_comm i v]
    split_ifs with h
    · rw [vec_of_adj G h, show x v = G.degree v by simp [x, vec_apply]]; ring
    · rfl
  have hvv : g v v = 0 := by simp [g]
  have hsplit : ∑ i, ∑ j, g i j = ∑ j, g v j + ∑ i ∈ univ.erase v, ∑ j, g i j :=
    (add_sum_erase _ _ (mem_univ v)).symm
  have hrest : ∑ i ∈ univ.erase v, g i v ≤ ∑ i ∈ univ.erase v, ∑ j, g i j :=
    sum_le_sum fun i _ => single_le_sum (fun j _ => hg i j) (mem_univ v)
  have hcol' : ∑ i ∈ univ.erase v, g i v = ∑ i, g i v := by
    rw [← add_sum_erase _ _ (mem_univ v), hvv, zero_add]
  change (G.degree v : ℝ) * (G.degree v + 1) ^ 2 ≤ (∑ i, ∑ j, g i j) / 2
  rw [hsplit]
  linarith

include hL in
/-- **Grone–Merris**: `dᵥ + 1 ≤ μ₀` for every non-isolated vertex `v`. -/
theorem degree_add_one_le (hpos : 0 < n) {v : V} (hv : 0 < G.degree v) :
    (G.degree v : ℝ) + 1 ≤ hL.eigenvalues hn ⟨0, hpos⟩ := by
  have h := le_max hn hpos hL (vec G v)
  rw [re_to_real, norm_sq_vec] at h
  have h2 := (form_ge G v).trans h
  have hd : (0 : ℝ) < G.degree v := by exact_mod_cast hv
  have hd1 : (0 : ℝ) < G.degree v * (G.degree v + 1) := by positivity
  nlinarith

include hL in
/-- **Grone–Merris**: `Δ + 1 ≤ μ₀` for a graph with at least one edge. -/
theorem maxDegree_add_one_le (hpos : 0 < n) (hΔ : 0 < G.maxDegree) :
    (G.maxDegree : ℝ) + 1 ≤ hL.eigenvalues hn ⟨0, hpos⟩ := by
  have : Nonempty V := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp [SimpleGraph.maxDegree] at hΔ
  obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
  rw [hv] at hΔ ⊢
  exact degree_add_one_le G hn hL hpos hΔ

end GroneMerris
