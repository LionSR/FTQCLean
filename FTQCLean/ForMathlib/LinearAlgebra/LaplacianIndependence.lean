/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.LinearAlgebra.LaplacianCuts
import Mathlib.Combinatorics.SimpleGraph.Clique

/-!
# A Laplacian bound on the independence number

**Theorem** (`card_indepSet_mul_le`). Let `G` have `N` vertices, minimum degree `δ` and largest
Laplacian eigenvalue `μ₀`. Every nonempty independent set `S` satisfies
`|S| μ₀ ≤ N (μ₀ - δ)`, i.e. `α(G) ≤ N (1 - δ/μ₀)`.

**Proof.** Every edge at a vertex of `S` leaves `S`, so `e(S, Sᶜ) = ∑_{v ∈ S} d(v) ≥ δ |S|`. Test
the Rayleigh quotient on `x = N 𝟙_S - |S| 𝟙`, which takes the value `N - |S|` on `S` and `-|S|`
off `S`: `⟨L x, x⟩ = N² e(S, Sᶜ)` and `‖x‖² = N |S| (N - |S|)`, so
`N δ |S| ≤ N e(S, Sᶜ) ≤ μ₀ |S| (N - |S|)`.

## References

* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Springer (2012), Theorem 3.5.2 (for
  regular graphs this is Hoffman's ratio bound).
-/

open RCLike Module Finset Matrix LaplacianCuts

namespace LaplacianIndependence

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  {n : ℕ} (hn : finrank ℝ (EuclideanSpace ℝ V) = n)
  (hL : (G.lapMatrix ℝ).toEuclideanLin.IsSymmetric)

/-- For an independent set, the edges leaving `S` are all edges at `S`. -/
lemma cut_eq_sum_degree {S : Finset V} (hS : G.IsIndepSet (S : Set V)) :
    cut G S = ∑ i ∈ S, (G.degree i : ℝ) := by
  rw [cut, ← sum_filter_add_sum_filter_not univ (· ∈ S)]
  simp only [filter_mem_eq_inter, univ_inter]
  rw [sum_eq_zero (s := filter (· ∉ S) univ) fun i hi => by
    rw [mem_filter] at hi
    exact sum_eq_zero fun j _ => by simp [hi.2], add_zero]
  refine sum_congr rfl fun i hi => ?_
  rw [G.degree_eq_sum_if_adj (R := ℝ) i]
  refine sum_congr rfl fun j _ => ?_
  by_cases hij : G.Adj i j
  · have hj : j ∉ S := fun hj => hS (mem_coe.2 hi) (mem_coe.2 hj) (G.ne_of_adj hij) hij
    simp [hij, hi, hj]
  · simp [hij]

include hL in
/-- `|S| μ₀ ≤ N (μ₀ - δ)` for a nonempty independent set `S`. -/
theorem card_indepSet_mul_le (hpos : 0 < n) {S : Finset V} (hS : G.IsIndepSet (S : Set V))
    (hne : S.Nonempty) :
    (#S : ℝ) * hL.eigenvalues hn ⟨0, hpos⟩ ≤
      Fintype.card V * (hL.eigenvalues hn ⟨0, hpos⟩ - G.minDegree) := by
  set μ := hL.eigenvalues hn ⟨0, hpos⟩
  set N : ℝ := (Fintype.card V : ℝ)
  set s : ℝ := ((#S : ℕ) : ℝ)
  have hN : N = s + #Sᶜ := (card_add_compl S).symm
  have hs : 0 < s := Nat.cast_pos.2 hne.card_pos
  have h := CourantFischer.le_max hn hpos hL (vec S (N - s) (-s))
  rw [re_to_real, inner_vec, norm_sq_vec] at h
  have hcut : (G.minDegree : ℝ) * s ≤ cut G S := by
    rw [cut_eq_sum_degree G hS, mul_comm, ← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun i _ => by exact_mod_cast G.minDegree_le_degree i
  have hNpos : 0 < N := by rw [hN]; positivity
  have hc : (#Sᶜ : ℝ) = N - s := by linarith
  rw [hc, show N - s - -s = N by ring] at h
  -- `N² cut ≤ μ N s (N - s)`
  have h2 : N * cut G S ≤ μ * (s * (N - s)) := by
    have e : (N - s) ^ 2 * s + (-s) ^ 2 * (N - s) = N * (s * (N - s)) := by ring
    rw [e] at h
    nlinarith
  have h3 : N * (G.minDegree * s) ≤ μ * (s * (N - s)) :=
    (mul_le_mul_of_nonneg_left hcut hNpos.le).trans h2
  nlinarith

end LaplacianIndependence
