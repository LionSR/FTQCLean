/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.LinearAlgebra.RankOneInterlacing
import FTQCLean.ForMathlib.LinearAlgebra.LaplacianSpectrum

/-!
# Laplacian eigenvalues under adding edges

Let `G ≤ H` be graphs on the same vertex set, with Laplacian eigenvalues
`μ₀(G) ≥ μ₁(G) ≥ ⋯` and `μ₀(H) ≥ μ₁(H) ≥ ⋯`.

* `lap_mono`: `μₖ(G) ≤ μₖ(H)` for every `k`: adding edges raises every Laplacian eigenvalue
  (in particular the algebraic connectivity).
* `lap_interlace_edge`: if `H` is `G` plus the single edge `uv`, then `μ_{k+1}(H) ≤ μₖ(G)`, so
  `μ₀(H) ≥ μ₀(G) ≥ μ₁(H) ≥ μ₁(G) ≥ ⋯`. The Laplacian quadratic forms differ by `(x_u - x_v)²`,
  which vanishes on `(e_u - e_v)^⊥`.

## References

* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Springer (2012), Proposition 3.5.1.
-/

open RCLike Module Finset Matrix RankOneInterlacing

namespace LaplacianEdgeInterlacing

variable {V : Type*} [Fintype V] [DecidableEq V] {G H : SimpleGraph V} [DecidableRel G.Adj]
  [DecidableRel H.Adj] {n : ℕ} (hn : finrank ℝ (EuclideanSpace ℝ V) = n)
  (hLG : (G.lapMatrix ℝ).toEuclideanLin.IsSymmetric)
  (hLH : (H.lapMatrix ℝ).toEuclideanLin.IsSymmetric)

include hLG hLH in
/-- Adding edges raises every Laplacian eigenvalue. -/
theorem lap_mono (hGH : G ≤ H) (k : Fin n) : hLG.eigenvalues hn k ≤ hLH.eigenvalues hn k := by
  refine mono_of_form hn hLG hLH (fun x => ?_) k
  rw [re_to_real, re_to_real, LaplacianSpectrum.inner_eq, LaplacianSpectrum.inner_eq]
  gcongr with i _ j _
  by_cases hG : G.Adj i j
  · simp [hG, hGH hG]
  · rw [ite_eq_right hG]; split_ifs <;> positivity

include hLG hLH in
/-- Adding a single edge `uv` interlaces the Laplacian spectra: `μ_{k+1}(H) ≤ μₖ(G)`. -/
theorem lap_interlace_edge (u v : V) (hGH : G ≤ H)
    (hnew : ∀ i j, H.Adj i j → ¬G.Adj i j → (i = u ∧ j = v) ∨ (i = v ∧ j = u))
    (k : ℕ) (hk : k + 1 < n) :
    hLH.eigenvalues hn ⟨k + 1, hk⟩ ≤ hLG.eigenvalues hn ⟨k, by omega⟩ := by
  refine interlace_of_form hn hLG hLH (EuclideanSpace.single u 1 - EuclideanSpace.single v 1)
    (fun x hx => ?_) k hk
  rw [inner_sub_left, EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_left] at hx
  simp only [map_one, one_mul, sub_eq_zero] at hx
  rw [re_to_real, re_to_real, LaplacianSpectrum.inner_eq, LaplacianSpectrum.inner_eq]
  congr 1
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases hG : G.Adj i j
  · simp [hG, hGH hG]
  · by_cases hH : H.Adj i j
    · rcases hnew i j hH hG with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hG, hH, hx]
    · simp [hG, hH]

end LaplacianEdgeInterlacing
