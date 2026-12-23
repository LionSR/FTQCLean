/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.LinearAlgebra.PerronFrobeniusSymm
import FTQCLean.ForMathlib.LinearAlgebra.SchurMajorization

/-!
# The spectrum of a bipartite graph is symmetric at the extremes

Let `A` be a real symmetric nonnegative matrix that is *bipartite*: there is a colouring
`c : V → Bool` with `A i j = 0` whenever `c i = c j` (e.g. the adjacency matrix of a
bipartite graph).  Flipping the sign of the coordinates of one colour class negates the
quadratic form (`inner_flip`).  Hence:

* `eigenvalue_last_eq_neg` : `λ_min = -λ_max`.

The proof combines `λ_min ‖x‖² ≤ ⟪A x, x⟫` at the flipped top eigenvector with the
Perron–Frobenius bound `|λⱼ| ≤ λ_max`.  For a graph this applies to
`A = G.adjMatrix ℝ` with a proper 2-colouring (`adjMatrix_bipartite`).
-/

open RCLike Module Finset CourantFischer Matrix PerronFrobeniusSymm

namespace BipartiteSpectrum

variable {V : Type*} [Fintype V] [DecidableEq V] {A : Matrix V V ℝ}
  {n : ℕ} (hn : finrank ℝ (EuclideanSpace ℝ V) = n) (hA : A.toEuclideanLin.IsSymmetric)

/-- Flip the sign of the coordinates with colour `false`. -/
noncomputable def flip (c : V → Bool) (x : EuclideanSpace ℝ V) : EuclideanSpace ℝ V :=
  WithLp.toLp 2 fun i => if c i then x i else -x i

omit [Fintype V] [DecidableEq V] in
@[simp] lemma flip_apply (c : V → Bool) (x : EuclideanSpace ℝ V) (i : V) :
    flip c x i = if c i then x i else -x i := rfl

omit [DecidableEq V] in
lemma norm_flip (c : V → Bool) (x : EuclideanSpace ℝ V) : ‖flip c x‖ = ‖x‖ := by
  simp only [EuclideanSpace.norm_eq, flip_apply]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  split_ifs <;> simp

/-- Flipping one colour class negates the quadratic form of a bipartite matrix. -/
lemma inner_flip (c : V → Bool) (hc : ∀ i j, c i = c j → A i j = 0) (x : EuclideanSpace ℝ V) :
    inner ℝ (A.toEuclideanLin (flip c x)) (flip c x) = -inner ℝ (A.toEuclideanLin x) x := by
  rw [inner_toEuclideanLin, inner_toEuclideanLin, ← sum_neg_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases hij : c i = c j
  · rw [hc i j hij]; ring
  · simp only [flip_apply]
    cases hi : c i <;> cases hj : c j <;> simp_all

/-- **Bipartite spectral symmetry**: `λ_min = -λ_max`. -/
theorem eigenvalue_last_eq_neg (hnn : ∀ i j, 0 ≤ A i j) (c : V → Bool)
    (hc : ∀ i j, c i = c j → A i j = 0) (hpos : 0 < n) :
    hA.eigenvalues hn ⟨n - 1, by omega⟩ = -hA.eigenvalues hn ⟨0, hpos⟩ := by
  apply le_antisymm
  · set u := hA.eigenvectorBasis hn ⟨0, hpos⟩
    have hu : ‖u‖ = 1 := (hA.eigenvectorBasis hn).orthonormal.1 _
    have h := SchurMajorization.min_le hn hA hpos (flip c u)
    rw [norm_flip, hu, one_pow, mul_one, re_to_real, inner_flip c hc,
      inner_eigenvector hn hA] at h
    linarith
  · have := abs_eigenvalue_le hn hA hnn hpos ⟨n - 1, by omega⟩
    linarith [neg_abs_le (hA.eigenvalues hn ⟨n - 1, by omega⟩)]

omit [Fintype V] [DecidableEq V] in
/-- A proper 2-colouring makes the adjacency matrix bipartite. -/
lemma adjMatrix_bipartite (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → Bool)
    (hc : ∀ i j, G.Adj i j → c i ≠ c j) (i j : V) (hij : c i = c j) :
    G.adjMatrix ℝ i j = 0 := by
  have h : ¬ G.Adj i j := fun h => hc i j h hij
  simp [h]

end BipartiteSpectrum
