/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.LinearAlgebra.PerronFrobeniusSymm
import FTQCLean.ForMathlib.Combinatorics.ChromaticBounds
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

/-!
# Wilf's bound `χ(G) ≤ ⌊λ₀⌋ + 1`

Let `λ₀` be the largest adjacency eigenvalue of a simple graph `G`.

* `form_le`: `∑_{u ∼ v} x_u x_v ≤ λ₀ ∑ x_v²` for every real vector `x` (Rayleigh).
* `col_univ_wilf`: every vertex set is `(⌊λ₀⌋ + 1)`-colourable in the sense of
  `ChromaticBounds.Col`.
* `wilf`: `G` is `(⌊λ₀⌋ + 1)`-colourable.

Since `λ₀ ≤ Δ` this sharpens the greedy bound `χ ≤ Δ + 1`, and since `λ₀` is at least the
average degree it sits between the two. The combinatorial core
(`ChromaticBounds.col_of_form`) is the Szekeres–Wilf degeneracy argument; this file supplies the
spectral hypothesis.

## References

* H. S. Wilf, *The eigenvalues of a graph and its chromatic number*, J. London Math. Soc. 42
  (1967).
-/

open RCLike Module Finset CourantFischer Matrix

namespace WilfEigenvalue

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  {n : ℕ} (hn : finrank ℝ (EuclideanSpace ℝ V) = n)
  (hG : (G.adjMatrix ℝ).toEuclideanLin.IsSymmetric)

include hG in
/-- The adjacency form is at most `λ₀ ‖x‖²`. -/
theorem form_le (hpos : 0 < n) (x : V → ℝ) :
    ∑ u, ∑ v, (if G.Adj u v then x u * x v else 0) ≤
      hG.eigenvalues hn ⟨0, hpos⟩ * ∑ v, x v ^ 2 := by
  have h := le_max hn hpos hG (WithLp.toLp 2 x)
  rw [re_to_real, PerronFrobeniusSymm.inner_toEuclideanLin, EuclideanSpace.norm_sq_eq] at h
  refine le_of_eq_of_le (sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_) (h.trans_eq ?_)
  · simp only [SimpleGraph.adjMatrix_apply]
    split_ifs <;> simp [mul_comm]
  · simp

include hG in
/-- **Wilf**: every vertex set is `(⌊λ₀⌋ + 1)`-colourable. -/
theorem col_wilf (hpos : 0 < n) (s : Finset V) :
    PerfectGraph.Col G s (⌊hG.eigenvalues hn ⟨0, hpos⟩⌋₊ + 1) :=
  ChromaticBounds.col_of_form (form_le G hn hG hpos) s

include hG in
/-- **Wilf's theorem**: `χ(G) ≤ ⌊λ₀⌋ + 1`. -/
theorem wilf (hpos : 0 < n) : G.Colorable (⌊hG.eigenvalues hn ⟨0, hpos⟩⌋₊ + 1) := by
  obtain ⟨f, hfk, hf⟩ := col_wilf G hn hG hpos univ
  exact ⟨SimpleGraph.Coloring.mk (fun v => ⟨f v, hfk v (mem_univ v)⟩) fun {u v} h huv =>
    hf u (mem_univ u) v (mem_univ v) h (congrArg Fin.val huv)⟩

end WilfEigenvalue
