/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.LinearAlgebra.PerronFrobeniusSymm
import FTQCLean.ForMathlib.LinearAlgebra.LaplacianSpectrum

/-!
# Anderson–Morley and Merris bounds on the Laplacian spectral radius

* `eigenvalue_top_le_of_abs_le`: if `|L i j| ≤ Q i j` entrywise (both symmetric), then
  `λ_max(L) ≤ λ_max(Q)`. Test the Rayleigh quotient of `Q` on `|u|`, where `u` is a top
  eigenvector of `L`.
* `merris` (Merris 1998): if `G` has no isolated vertices and
  `d(v)² + ∑_{u ∼ v} d(u) ≤ c d(v)` for all `v`, i.e. `d(v) + m(v) ≤ c` where `m(v)` is the
  average degree of the neighbours of `v`, then the largest Laplacian eigenvalue is `≤ c`.
  The Laplacian is dominated entrywise in absolute value by the signless Laplacian `D + A`, and
  the Collatz–Wielandt bound for `D + A` with the test vector `d` gives the claim.
* `anderson_morley` (Anderson–Morley 1985): if `d(u) + d(v) ≤ c` for every edge `uv` (and no
  vertex is isolated), then the largest Laplacian eigenvalue is `≤ c`.

## References

* W. N. Anderson and T. D. Morley, *Eigenvalues of the Laplacian of a graph*, Linear Multilinear
  Algebra 18 (1985).
* R. Merris, *A note on Laplacian graph eigenvalues*, Linear Algebra Appl. 285 (1998).
-/

open RCLike Module Finset Matrix

namespace AndersonMorley

variable {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
  (hn : finrank ℝ (EuclideanSpace ℝ V) = n)

section General

variable {L Q : Matrix V V ℝ} (hL : L.toEuclideanLin.IsSymmetric)
  (hQ : Q.toEuclideanLin.IsSymmetric)

include hL hQ in
/-- Entrywise domination `|L i j| ≤ Q i j` bounds the top eigenvalue. -/
theorem eigenvalue_top_le_of_abs_le (h : ∀ i j, |L i j| ≤ Q i j) (hpos : 0 < n) :
    hL.eigenvalues hn ⟨0, hpos⟩ ≤ hQ.eigenvalues hn ⟨0, hpos⟩ := by
  set u := hL.eigenvectorBasis hn ⟨0, hpos⟩
  have hu : ‖u‖ = 1 := (hL.eigenvectorBasis hn).orthonormal.1 _
  have h1 : inner ℝ (L.toEuclideanLin u) u = hL.eigenvalues hn ⟨0, hpos⟩ := by
    rw [hL.apply_eigenvectorBasis, real_inner_smul_left, real_inner_self_eq_norm_sq, hu]
    simp
  have h2 : inner ℝ (L.toEuclideanLin u) u ≤
      inner ℝ (Q.toEuclideanLin (PerronFrobeniusSymm.absv u)) (PerronFrobeniusSymm.absv u) := by
    rw [PerronFrobeniusSymm.inner_toEuclideanLin, PerronFrobeniusSymm.inner_toEuclideanLin]
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    simp only [PerronFrobeniusSymm.absv_apply]
    calc L i j * u j * u i ≤ |L i j * u j * u i| := le_abs_self _
      _ = |L i j| * |u j| * |u i| := by rw [abs_mul, abs_mul]
      _ ≤ Q i j * |u j| * |u i| := by gcongr; exact h i j
  have h3 := CourantFischer.le_max hn hpos hQ (PerronFrobeniusSymm.absv u)
  rw [re_to_real, PerronFrobeniusSymm.norm_absv, hu, one_pow, mul_one] at h3
  linarith

end General

variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The signless Laplacian `D + A`. -/
noncomputable def signless : Matrix V V ℝ := G.degMatrix ℝ + G.adjMatrix ℝ

lemma abs_lap_le (i j : V) : |G.lapMatrix ℝ i j| ≤ signless G i j := by
  by_cases hij : i = j
  · subst hij; simp [signless, SimpleGraph.lapMatrix, SimpleGraph.degMatrix]
  · simp [signless, SimpleGraph.lapMatrix, SimpleGraph.degMatrix, hij,
      SimpleGraph.adjMatrix_apply]
    split_ifs <;> simp

lemma signless_nonneg (i j : V) : 0 ≤ signless G i j := by
  by_cases hij : i = j
  · subst hij; simp [signless, SimpleGraph.degMatrix]
  · rw [signless, Matrix.add_apply, SimpleGraph.degMatrix, diagonal_apply_ne _ hij, zero_add]
    exact PerronFrobeniusSymm.adjMatrix_nonneg G i j

lemma signless_mulVec_degree (v : V) :
    (signless G *ᵥ fun u => (G.degree u : ℝ)) v =
      G.degree v * G.degree v + ∑ u ∈ G.neighborFinset v, (G.degree u : ℝ) := by
  rw [signless, add_mulVec, Pi.add_apply, SimpleGraph.degMatrix_mulVec_apply,
    SimpleGraph.adjMatrix_mulVec_apply]

variable (hL : (G.lapMatrix ℝ).toEuclideanLin.IsSymmetric)
  (hQ : (signless G).toEuclideanLin.IsSymmetric)

include hL hQ in
/-- **Merris' bound**: `μ_max ≤ max_v (d(v) + m(v))`. -/
theorem merris (hpos : 0 < n) (hdeg : ∀ v, 0 < G.degree v) {c : ℝ}
    (hc : ∀ v, (G.degree v : ℝ) * G.degree v + ∑ u ∈ G.neighborFinset v, (G.degree u : ℝ) ≤
      c * G.degree v) :
    hL.eigenvalues hn ⟨0, hpos⟩ ≤ c := by
  refine (eigenvalue_top_le_of_abs_le hn hL hQ (abs_lap_le G) hpos).trans ?_
  refine PerronFrobeniusSymm.eigenvalue_le_of_mulVec_le hn hQ (signless_nonneg G) hpos
    (x := fun u => (G.degree u : ℝ)) (fun v => by exact_mod_cast hdeg v) fun v => ?_
  rw [signless_mulVec_degree]
  exact hc v

include hL hQ in
/-- **Anderson–Morley**: `μ_max ≤ max_{uv ∈ E} (d(u) + d(v))`. -/
theorem anderson_morley (hpos : 0 < n) (hdeg : ∀ v, 0 < G.degree v) {c : ℝ}
    (hc : ∀ u v, G.Adj u v → (G.degree u : ℝ) + G.degree v ≤ c) :
    hL.eigenvalues hn ⟨0, hpos⟩ ≤ c := by
  refine merris hn G hL hQ hpos hdeg fun v => ?_
  have h : ∑ u ∈ G.neighborFinset v, ((G.degree v : ℝ) + G.degree u) ≤
      ∑ u ∈ G.neighborFinset v, c :=
    sum_le_sum fun u hu => hc v u ((G.mem_neighborFinset v u).1 hu)
  rw [sum_add_distrib, sum_const, sum_const, G.card_neighborFinset_eq_degree, nsmul_eq_mul,
    nsmul_eq_mul] at h
  linarith

end AndersonMorley
