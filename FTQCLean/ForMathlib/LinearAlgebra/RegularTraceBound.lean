/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.LinearAlgebra.GraphSpectrumBounds
import FTQCLean.ForMathlib.LinearAlgebra.SpectralRadiusDegrees
import FTQCLean.ForMathlib.LinearAlgebra.PerronFrobeniusSymm

/-!
# Regular graphs: the trivial eigenvalue and the trace lower bound on the second eigenvalue

Let `G` be `d`-regular on `n` vertices with adjacency eigenvalues `λ₀ ≥ ⋯ ≥ λ_{n-1}`.

* `eigenvalue_top_eq`: `λ₀ = d`;
* `sum_sq_eigenvalues_regular`: `∑ⱼ λⱼ² = n d`;
* `sum_sq_nontrivial`: `∑_{j ≠ 0} λⱼ² = d (n - d)`;
* `trace_bound` (**weak Alon–Boppana**): if `|λⱼ| ≤ β` for every non-trivial eigenvalue, then
  `(n - 1) β² ≥ d (n - d)`; so `β ≥ √(d (n - d)/(n - 1))`, which tends to `√d` as `n → ∞`.
  In particular no family of `d`-regular graphs has non-trivial eigenvalues bounded by
  `(1 - ε)√d`. The true limit, `2√(d - 1)`, is the Alon–Boppana bound behind Ramanujan graphs;
* `card_le_of_trace_bound`: equivalently `n (d - β²) ≤ d² - β²`, so a `d`-regular graph with
  all non-trivial eigenvalues of size `β < √d` has at most `(d² - β²)/(d - β²)` vertices.

## References

* N. Alon, *Eigenvalues and expanders*, Combinatorica 6 (1986).
* S. Hoory, N. Linial, A. Wigderson, *Expander graphs and their applications*, Bull. AMS 43
  (2006), §5.2.
-/

open Finset Module

namespace RegularTraceBound

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  {n : ℕ} (hn : finrank ℝ (EuclideanSpace ℝ V) = n)
  (hG : (G.adjMatrix ℝ).toEuclideanLin.IsSymmetric) {d : ℕ}

omit [DecidableEq V] in
lemma card_eq (hn : finrank ℝ (EuclideanSpace ℝ V) = n) : Fintype.card V = n := by
  rw [← hn, finrank_euclideanSpace]

omit [DecidableEq V] in
lemma two_mul_card_edges (hreg : G.IsRegularOfDegree d) :
    2 * (#G.edgeFinset : ℝ) = Fintype.card V * d := by
  have h := G.sum_degrees_eq_twice_card_edges
  simp only [hreg.degree_eq, sum_const, card_univ, smul_eq_mul] at h
  exact_mod_cast h.symm

include hG in
/-- The largest eigenvalue of a `d`-regular graph is `d`. -/
theorem eigenvalue_top_eq (hreg : G.IsRegularOfDegree d) (hpos : 0 < n) :
    hG.eigenvalues hn ⟨0, hpos⟩ = d := by
  apply le_antisymm
  · have := PerronFrobeniusSymm.eigenvalue_le_maxDegree hn G hG hpos
    exact this.trans (by exact_mod_cast G.maxDegree_le_of_forall_degree_le d fun v =>
      (hreg.degree_eq v).le)
  · have h := SpectralRadiusDegrees.two_mul_card_edges_le G hn hG hpos
    rw [two_mul_card_edges G hreg, card_eq hn] at h
    have : (0 : ℝ) < n := by exact_mod_cast hpos
    exact le_of_mul_le_mul_left h this

include hG in
theorem sum_sq_eigenvalues_regular (hreg : G.IsRegularOfDegree d) :
    ∑ j, hG.eigenvalues hn j ^ 2 = n * d := by
  rw [GraphSpectrumBounds.sum_sq_eigenvalues G hn hG, two_mul_card_edges G hreg, card_eq hn]

include hG in
/-- The non-trivial eigenvalues carry `d (n - d)` of the trace of `A²`. -/
theorem sum_sq_nontrivial (hreg : G.IsRegularOfDegree d) (hpos : 0 < n) :
    ∑ j ∈ univ.erase ⟨0, hpos⟩, hG.eigenvalues hn j ^ 2 = d * ((n : ℝ) - d) := by
  have h := sum_sq_eigenvalues_regular G hn hG hreg
  rw [← sum_erase_add _ _ (mem_univ ⟨0, hpos⟩), eigenvalue_top_eq G hn hG hreg hpos] at h
  linarith

include hG in
/-- **Trace bound** (weak Alon–Boppana): `(n - 1) β² ≥ d (n - d)` whenever `β` bounds all
non-trivial eigenvalues in absolute value. -/
theorem trace_bound (hreg : G.IsRegularOfDegree d) (hpos : 0 < n) {β : ℝ}
    (hβ : ∀ j : Fin n, j ≠ ⟨0, hpos⟩ → |hG.eigenvalues hn j| ≤ β) :
    d * ((n : ℝ) - d) ≤ ((n : ℝ) - 1) * β ^ 2 := by
  rw [← sum_sq_nontrivial G hn hG hreg hpos]
  calc ∑ j ∈ univ.erase (⟨0, hpos⟩ : Fin n), hG.eigenvalues hn j ^ 2
      ≤ ∑ _j ∈ univ.erase (⟨0, hpos⟩ : Fin n), β ^ 2 := sum_le_sum fun j hj => by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hβ j (ne_of_mem_erase hj)) 2
    _ = ((n : ℝ) - 1) * β ^ 2 := by
        rw [sum_const, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_sub (by omega)]
        simp

include hG in
/-- **Order bound**: `n (d - β²) ≤ d² - β²`. For `β² < d` this caps the number of vertices
of a `d`-regular graph whose non-trivial eigenvalues are at most `β` in absolute value. -/
theorem card_le_of_trace_bound (hreg : G.IsRegularOfDegree d) (hpos : 0 < n) {β : ℝ}
    (hβ : ∀ j : Fin n, j ≠ ⟨0, hpos⟩ → |hG.eigenvalues hn j| ≤ β) :
    (n : ℝ) * (d - β ^ 2) ≤ (d : ℝ) ^ 2 - β ^ 2 := by
  have := trace_bound G hn hG hreg hpos hβ
  nlinarith

end RegularTraceBound
