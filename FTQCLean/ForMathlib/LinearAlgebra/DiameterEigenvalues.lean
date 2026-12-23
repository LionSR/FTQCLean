/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.LinearAlgebra.GraphWalks
import FTQCLean.ForMathlib.Numerics.ChebyshevAcceleration
import Mathlib.Combinatorics.SimpleGraph.Diam

/-!
# Diameter and distinct eigenvalues

**Theorem** (`dist_lt_card_spec`). If `u` and `v` are joined by a path in `G`, then the distance
between them is smaller than the number `d` of distinct adjacency eigenvalues. In particular a
connected graph has diameter at most `d - 1` (`diam_lt_card_spec`).

**Proof.** Let `p = ∏_{μ ∈ spec A} (X - μ)`, of degree at most `d`, and `D = dist(u, v)`.
If `D ≥ d`, write `X^D = r + p q` with `deg r < d ≤ D`. Since `p` vanishes on the spectrum,
`A^D e_v = ∑_{i < D} rᵢ A^i e_v` (compare eigencoordinates). The `u`-entry of the left side is
the number of walks of length `D` from `v` to `u`, which is positive, while every
`(A^i)_{uv}` with `i < D` vanishes since there is no shorter walk. Contradiction.

## References

* N. Biggs, *Algebraic Graph Theory*, 2nd ed., Cambridge University Press (1993), Corollary 2.7.
-/

open RCLike Module Finset Matrix Polynomial CourantFischer ChebyshevAcceleration

namespace DiameterEigenvalues

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  {n : ℕ} (hn : finrank ℝ (EuclideanSpace ℝ V) = n)
  (hG : (G.adjMatrix ℝ).toEuclideanLin.IsSymmetric)

/-- The distinct adjacency eigenvalues. -/
noncomputable def spec : Finset ℝ := univ.image (hG.eigenvalues hn)

/-- `∏_{μ} (X - μ)`. -/
noncomputable def annih : ℝ[X] := ∏ μ ∈ spec G hn hG, (X - C μ)

lemma annih_monic : (annih G hn hG).Monic := monic_prod_of_monic _ _ fun μ _ => monic_X_sub_C μ

lemma natDegree_annih : (annih G hn hG).natDegree ≤ #(spec G hn hG) := by
  rw [annih, natDegree_prod_of_monic _ _ fun μ _ => monic_X_sub_C μ, card_eq_sum_ones]
  exact sum_le_sum fun μ _ => (natDegree_X_sub_C μ).le

lemma eval_annih (j : Fin n) : (annih G hn hG).eval (hG.eigenvalues hn j) = 0 := by
  rw [annih, eval_prod]
  exact prod_eq_zero (mem_image_of_mem _ (mem_univ j)) (by simp)

lemma pow_apply_single (i : ℕ) (u v : V) :
    ((G.adjMatrix ℝ).toEuclideanLin ^ i) (EuclideanSpace.single v 1) u =
      (G.adjMatrix ℝ ^ i) u v := by
  rw [← GraphWalks.toEuclideanLin_pow]
  simp only [ofLp_toLpLin, PiLp.ofLp_single, toLin'_apply', mulVecLin_apply, mulVec_single,
    MulOpposite.op_one,
    Pi.smul_apply, col_apply, one_smul]

lemma pow_apply_eq_zero {i : ℕ} {u v : V} (hi : i < G.dist v u) : (G.adjMatrix ℝ ^ i) v u = 0 := by
  rw [SimpleGraph.adjMatrix_pow_apply_eq_card_walk, Nat.cast_eq_zero, Fintype.card_eq_zero_iff]
  exact ⟨fun ⟨p, hp⟩ => by
    have := G.dist_le p
    simp only [Set.mem_ofPred_eq] at hp
    omega⟩

/-- **Diameter bound**: `dist(u, v) < #(distinct eigenvalues)` for reachable `u, v`. -/
theorem dist_lt_card_spec {u v : V} (hr : G.Reachable v u) : G.dist v u < #(spec G hn hG) := by
  by_contra hD
  push Not at hD
  set D := G.dist v u
  set T := (G.adjMatrix ℝ).toEuclideanLin
  set x : EuclideanSpace ℝ V := EuclideanSpace.single u 1
  set p := annih G hn hG
  set r := X ^ D %ₘ p
  have hpos : 0 < #(spec G hn hG) := by
    rw [card_pos]
    have hn0 : 0 < n := by
      rw [← hn, finrank_euclideanSpace]; exact Fintype.card_pos_iff.2 ⟨u⟩
    exact ⟨_, mem_image_of_mem _ (mem_univ ⟨0, hn0⟩)⟩
  have hdegr : r.natDegree < D := by
    by_cases hr0 : r = 0
    · rw [hr0, natDegree_zero]; omega
    · have h1 := degree_modByMonic_lt (X ^ D) (annih_monic G hn hG)
      rw [natDegree_lt_iff_degree_lt hr0]
      refine h1.trans_le ((degree_le_natDegree).trans ?_)
      exact_mod_cast (natDegree_annih G hn hG).trans hD
  have hevalr : ∀ j, hG.eigenvalues hn j ^ D = r.eval (hG.eigenvalues hn j) := fun j => by
    have h := congrArg (eval (hG.eigenvalues hn j)) (modByMonic_add_div (X ^ D) p)
    rw [eval_add, eval_mul, eval_annih, zero_mul, add_zero, eval_pow, eval_X] at h
    exact h.symm
  have hvec : (T ^ D) x = ∑ i ∈ range D, r.coeff i • (T ^ i) x := by
    refine (hG.eigenvectorBasis hn).repr.injective (PiLp.ext fun j => ?_)
    change coord hn hG _ j = coord hn hG _ j
    rw [coord_pow hn hG, coord_sum hn hG]
    simp only [coord_smul hn hG, coord_pow hn hG, RCLike.ofReal_real_eq_id, id_eq]
    rw [hevalr j, eval_eq_sum_range' hdegr, sum_mul]
    exact sum_congr rfl fun i _ => by ring
  have hu := congrArg (fun y : EuclideanSpace ℝ V => y v) hvec
  simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul] at hu
  simp only [x, T, pow_apply_single] at hu
  rw [sum_eq_zero fun i hi => by rw [pow_apply_eq_zero G (mem_range.1 hi), mul_zero]] at hu
  obtain ⟨w, hw⟩ := hr.exists_walk_length_eq_dist
  have hpos' : (0 : ℝ) < (G.adjMatrix ℝ ^ D) v u := by
    rw [SimpleGraph.adjMatrix_pow_apply_eq_card_walk, Nat.cast_pos, Fintype.card_pos_iff]
    exact ⟨⟨w, hw⟩⟩
  linarith

/-- **Diameter bound**: a connected graph has diameter less than its number of distinct
adjacency eigenvalues. -/
theorem diam_lt_card_spec (hconn : G.Connected) : G.diam < #(spec G hn hG) := by
  have := hconn.nonempty
  obtain ⟨u, v, huv⟩ := G.exists_dist_eq_diam
  rw [← huv]
  exact dist_lt_card_spec G hn hG (hconn u v)

end DiameterEigenvalues
