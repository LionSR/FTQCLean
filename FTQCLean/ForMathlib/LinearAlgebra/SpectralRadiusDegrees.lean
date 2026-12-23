/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.LinearAlgebra.PerronFrobeniusSymm
import FTQCLean.ForMathlib.LinearAlgebra.RichardsonIteration

/-!
# Degree lower bounds on the spectral radius

For a graph `G` on `N` vertices with `m` edges, degrees `d(v)` and largest adjacency eigenvalue
`λ₀`:

* `two_mul_card_edges_le`: `2 m ≤ N λ₀`, i.e. `λ₀` is at least the average degree;
* `hofmeister`: `∑ᵥ d(v)² ≤ N λ₀²` (Hofmeister 1988), i.e. `λ₀` is at least the quadratic mean
  of the degrees.

Both come from testing the all-ones vector `𝟙`: `⟨A 𝟙, 𝟙⟩ = ∑ d(v) = 2 m`, and
`‖A 𝟙‖² = ∑ d(v)² ≤ λ₀² ‖𝟙‖²` because `|λⱼ| ≤ λ₀` (Perron–Frobenius).

## References

* M. Hofmeister, *Spectral radius and degree sequence*, Math. Nachr. 139 (1988).
* A. J. Collatz and U. Sinogowitz, *Spektren endlicher Grafen*, Abh. Math. Sem. Univ. Hamburg 21
  (1957).
-/

open RCLike Module Finset Matrix

namespace SpectralRadiusDegrees

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  {n : ℕ} (hn : finrank ℝ (EuclideanSpace ℝ V) = n)
  (hG : (G.adjMatrix ℝ).toEuclideanLin.IsSymmetric)

/-- The all-ones vector. -/
noncomputable def one : EuclideanSpace ℝ V := WithLp.toLp 2 fun _ => 1

omit [Fintype V] [DecidableEq V] in
lemma Matrix.one_apply (v : V) : one (V := V) v = 1 := rfl

omit [DecidableEq V] in
lemma norm_sq_one : ‖one (V := V)‖ ^ 2 = Fintype.card V := by
  rw [EuclideanSpace.norm_sq_eq]; simp [one]

lemma adj_one (v : V) : (G.adjMatrix ℝ).toEuclideanLin one v = G.degree v := by
  simp [one]

include hG in
/-- `λ₀` is at least the average degree: `2 m ≤ N λ₀`. -/
theorem two_mul_card_edges_le (hpos : 0 < n) :
    2 * (#G.edgeFinset : ℝ) ≤ Fintype.card V * hG.eigenvalues hn ⟨0, hpos⟩ := by
  have h := CourantFischer.le_max hn hpos hG (one (V := V))
  rw [norm_sq_one, re_to_real, PiLp.inner_apply] at h
  simp only [adj_one, Matrix.one_apply, RCLike.inner_apply, conj_trivial, one_mul] at h
  have hsum : (∑ v, (G.degree v : ℝ)) = 2 * #G.edgeFinset := by
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  rw [hsum] at h
  linarith

include hG in
/-- **Hofmeister's bound**: `∑ᵥ d(v)² ≤ N λ₀²`. -/
theorem hofmeister (hpos : 0 < n) :
    (∑ v, (G.degree v : ℝ) ^ 2) ≤ Fintype.card V * hG.eigenvalues hn ⟨0, hpos⟩ ^ 2 := by
  set l0 := hG.eigenvalues hn ⟨0, hpos⟩
  have habs : ∀ j, |hG.eigenvalues hn j| ≤ l0 := fun j =>
    PerronFrobeniusSymm.abs_eigenvalue_le hn hG (PerronFrobeniusSymm.adjMatrix_nonneg G) hpos j
  have hl0 : 0 ≤ l0 := (abs_nonneg _).trans (habs ⟨0, hpos⟩)
  have h := RichardsonIteration.norm_apply_le hn hG hl0 habs (one (V := V))
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [mul_pow, norm_sq_one, EuclideanSpace.norm_sq_eq] at h2
  simp only [adj_one, Real.norm_eq_abs, sq_abs] at h2
  linarith

end SpectralRadiusDegrees
