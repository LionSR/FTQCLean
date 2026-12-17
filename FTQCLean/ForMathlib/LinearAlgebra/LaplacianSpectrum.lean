/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.LinearAlgebra.SchurMajorization
import Mathlib.Combinatorics.SimpleGraph.LapMatrix

/-!
# Spectral bounds for the graph Laplacian

Let `L = D - A` be the Laplacian of a simple graph `G` on `n` vertices, with eigenvalues
`μ₀ ≥ μ₁ ≥ ⋯ ≥ μ_{n-1} = 0`, maximum degree `Δ` and minimum degree `δ`.

* `inner_eq`: `⟪L x, x⟫ = ½ ∑_{i ∼ j} (xᵢ - xⱼ)²`;
* `form_le`: `⟪L x, x⟫ ≤ 2 ∑ᵢ dᵢ xᵢ² ≤ 2 Δ ‖x‖²`, hence `μ₀ ≤ 2Δ` (`eigenvalue_top_le`);
* `maxDegree_le_eigenvalue_top`: `Δ ≤ μ₀` (test vector `e_v` at a vertex of maximum degree);
* `fiedler` (**Fiedler's bound** on the algebraic connectivity `a(G) = μ_{n-2}`):
  `a(G) ≤ n/(n-1) · dᵥ` for every vertex `v`, so `a(G) ≤ n δ / (n - 1)`.

The Fiedler bound uses the max-min principle on the plane `span {𝟙, e_v}`: `L 𝟙 = 0`, so the
form there is `b² dᵥ` at `a 𝟙 + b e_v`, while `‖a 𝟙 + b e_v‖² ≥ b² (n - 1)/n`.

## References

* M. Fiedler, *Algebraic connectivity of graphs*, Czechoslovak Math. J. 23 (1973).
* W. N. Anderson and T. D. Morley, *Eigenvalues of the Laplacian of a graph*, Linear
  Multilinear Algebra 18 (1985).
-/

open RCLike Module Finset CourantFischer Matrix

namespace LaplacianSpectrum

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  {n : ℕ} (hn : finrank ℝ (EuclideanSpace ℝ V) = n)
  (hL : (G.lapMatrix ℝ).toEuclideanLin.IsSymmetric)

/-- The Laplacian quadratic form. -/
lemma inner_eq (x : EuclideanSpace ℝ V) :
    inner ℝ ((G.lapMatrix ℝ).toEuclideanLin x) x =
      (∑ i, ∑ j, if G.Adj i j then (x i - x j) ^ 2 else 0) / 2 := by
  rw [← SimpleGraph.lapMatrix_toLinearMap₂']
  simp [PiLp.inner_apply, Matrix.toLinearMap₂'_apply', dotProduct, mul_comm]

omit [DecidableEq V] in
lemma norm_sq (x : EuclideanSpace ℝ V) : ‖x‖ ^ 2 = ∑ i, x i ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp

omit [DecidableEq V] in
lemma sum_adj_mul (f : V → ℝ) :
    ∑ i, ∑ j, (if G.Adj i j then f i else 0) = ∑ i, (G.degree i : ℝ) * f i := by
  refine sum_congr rfl fun i _ => ?_
  rw [G.degree_eq_sum_if_adj (R := ℝ) i, sum_mul]
  exact sum_congr rfl fun j _ => by split_ifs <;> simp

/-- `⟪L x, x⟫ ≤ 2 ∑ᵢ dᵢ xᵢ²`. -/
lemma form_le (x : EuclideanSpace ℝ V) :
    inner ℝ ((G.lapMatrix ℝ).toEuclideanLin x) x ≤ 2 * ∑ i, (G.degree i : ℝ) * x i ^ 2 := by
  rw [inner_eq]
  have h1 : ∑ i, ∑ j, (if G.Adj i j then (x i - x j) ^ 2 else 0) ≤
      ∑ i, ∑ j, ((if G.Adj i j then 2 * x i ^ 2 else 0) +
        (if G.Adj i j then 2 * x j ^ 2 else 0)) :=
    sum_le_sum fun i _ => sum_le_sum fun j _ => by
      split_ifs <;> nlinarith [sq_nonneg (x i + x j)]
  have h2 : ∑ i, ∑ j, (if G.Adj i j then 2 * x j ^ 2 else 0) =
      ∑ i, ∑ j, (if G.Adj i j then 2 * x i ^ 2 else 0) := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
      rw [if_congr (G.adj_comm j i) rfl rfl]
  simp only [sum_add_distrib] at h1
  rw [h2, sum_adj_mul G (fun i => 2 * x i ^ 2)] at h1
  have : ∑ i, (G.degree i : ℝ) * (2 * x i ^ 2) = 2 * ∑ i, (G.degree i : ℝ) * x i ^ 2 := by
    rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
  rw [this] at h1
  linarith

include hL in
/-- `μ₀ ≤ 2Δ`. -/
theorem eigenvalue_top_le (hpos : 0 < n) : hL.eigenvalues hn ⟨0, hpos⟩ ≤ 2 * G.maxDegree := by
  set u := hL.eigenvectorBasis hn ⟨0, hpos⟩
  have hu : ‖u‖ = 1 := (hL.eigenvectorBasis hn).orthonormal.1 _
  have h1 : inner ℝ ((G.lapMatrix ℝ).toEuclideanLin u) u = hL.eigenvalues hn ⟨0, hpos⟩ := by
    rw [hL.apply_eigenvectorBasis, real_inner_smul_left, real_inner_self_eq_norm_sq, hu]
    simp
  have h2 := form_le G u
  have h3 : ∑ i, (G.degree i : ℝ) * u i ^ 2 ≤ G.maxDegree * ∑ i, u i ^ 2 := by
    rw [mul_sum]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
      (by exact_mod_cast G.degree_le_maxDegree i) (sq_nonneg _)
  rw [← norm_sq, hu] at h3
  linarith

lemma inner_single (v : V) :
    inner ℝ ((G.lapMatrix ℝ).toEuclideanLin (EuclideanSpace.single v 1))
      (EuclideanSpace.single v 1) = G.degree v := by
  simp [EuclideanSpace.inner_single_right, SimpleGraph.lapMatrix, SimpleGraph.degMatrix]

include hL in
/-- `Δ ≤ μ₀`. -/
theorem maxDegree_le_eigenvalue_top [Nonempty V] (hpos : 0 < n) :
    (G.maxDegree : ℝ) ≤ hL.eigenvalues hn ⟨0, hpos⟩ := by
  obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
  have h := le_max hn hpos hL (EuclideanSpace.single v (1 : ℝ))
  have h1 : ‖EuclideanSpace.single v (1 : ℝ)‖ = 1 := by simp
  rw [re_to_real, inner_single, h1, one_pow, mul_one] at h
  rw [hv]; exact h

/-- The all-ones vector. -/
noncomputable def one : EuclideanSpace ℝ V := WithLp.toLp 2 fun _ => 1

lemma lap_one : (G.lapMatrix ℝ).toEuclideanLin (one (V := V)) = 0 := by
  ext i
  simp [one, ← Pi.one_def, SimpleGraph.lapMatrix_mulVec_one_eq_zero]



include hL in
/-- **Fiedler's bound**: `a(G) (n - 1) ≤ n dᵥ` for every vertex `v`, where `a(G) = μ_{n-2}`. -/
theorem fiedler (hn2 : 2 ≤ n) (v : V) :
    hL.eigenvalues hn ⟨n - 2, by omega⟩ * ((n : ℝ) - 1) ≤ n * G.degree v := by
  have hcard : Fintype.card V = n := by rw [← hn, finrank_euclideanSpace]
  set e : EuclideanSpace ℝ V := EuclideanSpace.single v 1
  set f : Fin 2 → EuclideanSpace ℝ V := ![one, e]
  obtain ⟨w, hw⟩ := Fintype.exists_ne_of_one_lt_card (by omega : 1 < Fintype.card V) v
  have hli : LinearIndependent ℝ f := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    have hw' := congrArg (fun z : EuclideanSpace ℝ V => z w) hst
    have hv' := congrArg (fun z : EuclideanSpace ℝ V => z v) hst
    simp only [one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mul_one, ne_eq, hw,
      not_false_eq_true, PiLp.single_eq_of_ne, mul_zero, add_zero, PiLp.zero_apply,
      PiLp.single_eq_same, e] at hw' hv'
    exact ⟨hw', by linarith⟩
  set W := Submodule.span ℝ (Set.range f)
  have hW : finrank ℝ W = 2 := by rw [finrank_span_eq_card hli]; simp
  set k : Fin n := ⟨n - 2, by omega⟩
  set Top := Submodule.span ℝ (Set.range fun i : (Finset.Iic k) => hL.eigenvectorBasis hn i)
  have hTop : finrank ℝ Top = n - 1 := by
    rw [finrank_span, Fin.card_Iic]; simp only [k]; omega
  obtain ⟨x, hxW, hxT, hx0⟩ := exists_mem_inf_ne_zero hn W Top (by omega)
  have hle := le_of_mem_top hn hL k hxT
  rw [re_to_real] at hle
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hxW
  simp only [Fin.sum_univ_two, f, Matrix.cons_val_zero, Matrix.cons_val_one] at hle hx0
  set s := c 0
  set t := c 1
  have hform : inner ℝ ((G.lapMatrix ℝ).toEuclideanLin (s • one + t • e)) (s • one + t • e) =
      t ^ 2 * G.degree v := by
    rw [map_add, map_smul, map_smul, lap_one, smul_zero, zero_add, real_inner_smul_left,
      inner_add_right, real_inner_smul_right, real_inner_smul_right, hL e one, lap_one,
      inner_zero_right, inner_single]
    ring
  have hnorm : ‖s • one + t • e‖ ^ 2 = n * s ^ 2 + 2 * s * t + t ^ 2 := by
    rw [norm_sq]
    simp [one, e, add_sq, sum_add_distrib, hcard]
  have hx2 : 0 < ‖s • one + t • e‖ ^ 2 := by
    have := norm_pos_iff.2 hx0
    positivity
  rw [hform] at hle
  rw [hnorm] at hle hx2
  set l := hL.eigenvalues hn k
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hd : (0 : ℝ) ≤ G.degree v := Nat.cast_nonneg _
  rcases le_or_gt l 0 with hl | hl
  · nlinarith
  · have hkey : (n : ℝ) * (n * s ^ 2 + 2 * s * t + t ^ 2) = (n * s + t) ^ 2 + (n - 1) * t ^ 2 := by
      ring
    rcases eq_or_ne t 0 with ht | ht
    · subst_vars
      simp only [ht] at hle hx2
      nlinarith
    · have ht2 : 0 < t ^ 2 := by positivity
      have h1 : l * ((n - 1) * t ^ 2) ≤ n * (t ^ 2 * G.degree v) := by
        nlinarith [sq_nonneg (n * s + t),
          mul_le_mul_of_nonneg_left hle (show (0:ℝ) ≤ n by linarith)]
      nlinarith

end LaplacianSpectrum
