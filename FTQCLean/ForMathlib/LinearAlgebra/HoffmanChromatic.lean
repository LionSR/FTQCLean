/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.LinearAlgebra.PerronFrobeniusSymm
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

/-!
# Hoffman's chromatic number bound

**Theorem** (`hoffman`; Hoffman 1970). If a graph `G` has a proper `k`-colouring, `k ≥ 1`, then its
largest and smallest adjacency eigenvalues satisfy `λ_max + (k - 1) λ_min ≤ 0`. Hence
`χ(G) ≥ 1 + λ_max / (-λ_min)`. No regularity is assumed.

**Proof** (`key`). Let `x` be a unit top eigenvector and `xᵢ` its restriction to the `i`-th colour
class. Then `∑ xᵢ = x`, `⟨x, xᵢ⟩ = ‖xᵢ‖²` and `⟨A xᵢ, xᵢ⟩ = 0` since colour classes are
independent. Summing `λ_min ‖x - k xᵢ‖² ≤ ⟨A (x - k xᵢ), x - k xᵢ⟩` over `i` gives
`λ_min (k² - k) ≤ k λ_max - 2 k λ_max`.

## References

* A. J. Hoffman, *On eigenvalues and colorings of graphs*, in Graph Theory and its Applications,
  Academic Press (1970).
* V. Nikiforov, *Chromatic number and spectral radius*, Linear Algebra Appl. 426 (2007).
-/

open RCLike Module Finset Matrix

namespace HoffmanChromatic

section General

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {T : E →ₗ[ℝ] E}
  (hT : T.IsSymmetric)

include hT in
/-- The abstract inequality behind Hoffman's bound. -/
theorem key {k : ℕ} (hk : 0 < k) {lmin lmax : ℝ}
    (hmin : ∀ y, lmin * ‖y‖ ^ 2 ≤ inner ℝ (T y) y) (x : E) (xs : Fin k → E)
    (hsum : ∑ i, xs i = x) (hx : ‖x‖ = 1) (hR : inner ℝ (T x) x = lmax)
    (hxi : ∀ i, inner ℝ x (xs i) = ‖xs i‖ ^ 2) (hzero : ∀ i, inner ℝ (T (xs i)) (xs i) = 0) :
    lmax + (k - 1) * lmin ≤ 0 := by
  have hnorm : ∑ i, ‖xs i‖ ^ 2 = 1 := by
    rw [← sum_congr rfl fun i _ => hxi i, ← inner_sum, hsum, real_inner_self_eq_norm_sq, hx,
      one_pow]
  have hTx : ∑ i, inner ℝ (T x) (xs i) = lmax := by rw [← inner_sum, hsum, hR]
  have hi : ∀ i, lmin * (1 - 2 * k * inner ℝ x (xs i) + (k : ℝ) ^ 2 * ‖xs i‖ ^ 2) ≤
      lmax - 2 * k * inner ℝ (T x) (xs i) := fun i => by
    have h := hmin (x - (k : ℝ) • xs i)
    have e1 : ‖x - (k : ℝ) • xs i‖ ^ 2 =
        1 - 2 * k * inner ℝ x (xs i) + (k : ℝ) ^ 2 * ‖xs i‖ ^ 2 := by
      rw [norm_sub_sq_real, hx, inner_smul_right, norm_smul, mul_pow, Real.norm_natCast]
      ring
    have e2 : inner ℝ (T (x - (k : ℝ) • xs i)) (x - (k : ℝ) • xs i) =
        lmax - 2 * k * inner ℝ (T x) (xs i) := by
      rw [map_sub, map_smul, inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left,
        inner_smul_right, inner_smul_left, inner_smul_right, hR, hzero,
        real_inner_comm x (T (xs i)),        ← hT x (xs i)]
      simp only [conj_trivial]
      ring
    rwa [e1, e2] at h
  have hs := sum_le_sum fun i (_ : i ∈ univ) => hi i
  rw [← mul_sum, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, sum_const,
    sum_sub_distrib, ← mul_sum, sum_const] at hs
  simp only [card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hs
  rw [sum_congr rfl fun i _ => hxi i, hnorm, hTx] at hs
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  nlinarith

end General

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  {n : ℕ} (hn : finrank ℝ (EuclideanSpace ℝ V) = n)
  (hG : (G.adjMatrix ℝ).toEuclideanLin.IsSymmetric)

include hG in
/-- The smallest eigenvalue bounds the Rayleigh quotient from below. -/
lemma min_le (hpos : 0 < n) (y : EuclideanSpace ℝ V) :
    hG.eigenvalues hn ⟨n - 1, by omega⟩ * ‖y‖ ^ 2 ≤
      inner ℝ ((G.adjMatrix ℝ).toEuclideanLin y) y := by
  have h := CourantFischer.re_inner_eq hn hG y
  rw [re_to_real] at h
  rw [h, CourantFischer.norm_sq_eq hn hG y, mul_sum]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
    (hG.eigenvalues_antitone hn (show i ≤ ⟨n - 1, by omega⟩ from Nat.le_sub_one_of_lt i.2))
    (sq_nonneg _)

/-- The restriction of `x` to colour class `i`. -/
noncomputable def restrict {k : ℕ} (C : V → Fin k) (x : EuclideanSpace ℝ V) (i : Fin k) :
    EuclideanSpace ℝ V :=
  WithLp.toLp 2 fun v => if C v = i then x v else 0

include hG in
/-- **Hoffman's bound**: a proper `k`-colouring forces `λ_max + (k - 1) λ_min ≤ 0`. -/
theorem hoffman (hpos : 0 < n) {k : ℕ} (hk : 0 < k) (C : G.Coloring (Fin k)) :
    hG.eigenvalues hn ⟨0, hpos⟩ + (k - 1) * hG.eigenvalues hn ⟨n - 1, by omega⟩ ≤ 0 := by
  set x := hG.eigenvectorBasis hn ⟨0, hpos⟩
  have hx : ‖x‖ = 1 := (hG.eigenvectorBasis hn).orthonormal.1 _
  have hR : inner ℝ ((G.adjMatrix ℝ).toEuclideanLin x) x = hG.eigenvalues hn ⟨0, hpos⟩ := by
    rw [hG.apply_eigenvectorBasis, real_inner_smul_left, real_inner_self_eq_norm_sq, hx]
    simp
  refine key hG hk (min_le G hn hG hpos) x (restrict C x) ?_ hx hR (fun i => ?_) (fun i => ?_)
  · ext v
    simp [restrict]
  · rw [EuclideanSpace.norm_sq_eq, PiLp.inner_apply]
    refine sum_congr rfl fun v _ => ?_
    simp only [restrict, RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs]
    split_ifs <;> ring
  · rw [PerronFrobeniusSymm.inner_toEuclideanLin]
    refine sum_eq_zero fun u _ => sum_eq_zero fun v _ => ?_
    simp only [restrict]
    by_cases hu : C u = i
    · by_cases hv : C v = i
      · have hnadj : ¬G.Adj u v := fun h => C.valid h (hu.trans hv.symm)
        simp [SimpleGraph.adjMatrix_apply, hnadj]
      · simp [hv]
    · simp [hu]

end HoffmanChromatic
