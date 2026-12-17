/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.LinearAlgebra.ChungDiameter
import Mathlib.Algebra.Order.Chebyshev

/-!
# Tanner's spectral bound on vertex expansion

Let `G` be `d`-regular on `n` vertices with adjacency eigenvalues `d = λ₀ ≥ λ₁ ≥ ⋯` and
`|λⱼ| ≤ β` for `j ≥ 1`. For `S ⊆ V` let `N(S)` be the set of vertices with a neighbour in `S`.

* `norm_sq_apply_le`: `‖A 𝟙_S‖² ≤ d² |S|²/n + β² (|S| - |S|²/n)`: split `𝟙_S` into its mean
  `|S|/n · 𝟙` and a part orthogonal to `𝟙`, which `A` shrinks by `β`;
* `sq_le_card_mul_norm_sq`: `(d |S|)² ≤ |N(S)| · ‖A 𝟙_S‖²` (Cauchy–Schwarz on the support
  `N(S)` of `A 𝟙_S`, whose entries sum to `d |S|`);
* `tanner` (**Tanner 1984**): `d² |S|² ≤ |N(S)| (d² |S|²/n + β² (|S| - |S|²/n))`, i.e.
  `|N(S)| ≥ d² |S| / (β² + (d² - β²) |S|/n)`. For small sets this gives expansion factor about
  `d²/β²`, which for Ramanujan graphs is about `d/4`.

## References

* R. M. Tanner, *Explicit concentrators from generalized N-gons*, SIAM J. Algebraic Discrete
  Methods 5 (1984).
* S. Hoory, N. Linial, A. Wigderson, *Expander graphs and their applications*, Bull. AMS 43
  (2006), Thm. 4.6.
-/

open RCLike Module Finset ChungDiameter

namespace TannerVertexExpansion

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  {n : ℕ} (hn : finrank ℝ (EuclideanSpace ℝ V) = n)
  (hG : (G.adjMatrix ℝ).toEuclideanLin.IsSymmetric) {d : ℕ}

set_option quotPrecheck false in
local notation "T" => (G.adjMatrix ℝ).toEuclideanLin

set_option quotPrecheck false in
local notation "𝟙" => SpectralRadiusDegrees.one (V := V)

/-- The indicator vector of `S`. -/
noncomputable def ind (S : Finset V) : EuclideanSpace ℝ V := ∑ s ∈ S, EuclideanSpace.single s 1

/-- The vertices with a neighbour in `S`. -/
def nbhd (S : Finset V) : Finset V := univ.filter fun v => ∃ s ∈ S, G.Adj v s

lemma ind_eq (S : Finset V) :
    ind S = ((#S : ℝ) * (Fintype.card V : ℝ)⁻¹) • 𝟙 + ∑ s ∈ S, w s := by
  simp only [ind, ChungDiameter.single_eq (V := V), sum_add_distrib, sum_const, smul_smul,
    ← Nat.cast_smul_eq_nsmul ℝ]

lemma apply_ind (S : Finset V) (v : V) :
    (T (ind S)) v = ∑ s ∈ S, if G.Adj v s then (1 : ℝ) else 0 := by
  simp only [ind, map_sum, WithLp.ofLp_sum, Finset.sum_apply]
  refine sum_congr rfl fun s _ => ?_
  have := DiameterEigenvalues.pow_apply_single G 1 v s
  simp only [pow_one] at this
  rw [this, SimpleGraph.adjMatrix_apply]

omit [DecidableEq V] in
lemma pyth {x y : EuclideanSpace ℝ V} (h : inner ℝ x y = 0) :
    ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  rw [sq, sq, sq]; exact norm_add_sq_eq_norm_sq_add_norm_sq_real h

omit [DecidableEq V] in
lemma norm_sq_smul_one (c : ℝ) : ‖c • 𝟙‖ ^ 2 = c ^ 2 * Fintype.card V := by
  rw [norm_smul, mul_pow, SpectralRadiusDegrees.norm_sq_one, Real.norm_eq_abs, sq_abs]

include hG in
/-- The contraction estimate `‖A 𝟙_S‖² ≤ d²|S|²/n + β²(|S| - |S|²/n)`. -/
theorem norm_sq_apply_le (hreg : G.IsRegularOfDegree d) (hpos : 0 < n) {β : ℝ} (hβ0 : 0 ≤ β)
    (hβd : β < d) (hβ : ∀ j : Fin n, j ≠ ⟨0, hpos⟩ → |hG.eigenvalues hn j| ≤ β)
    (S : Finset V) :
    ‖T (ind S)‖ ^ 2 ≤ (d : ℝ) ^ 2 * (#S : ℝ) ^ 2 / n + β ^ 2 * (#S - (#S : ℝ) ^ 2 / n) := by
  have hcard : Fintype.card V = n := RegularTraceBound.card_eq hn
  have : Nonempty V := Fintype.card_pos_iff.1 (hcard ▸ hpos)
  have hN : (n : ℝ) ≠ 0 := by exact_mod_cast hpos.ne'
  set y := ∑ s ∈ S, w s
  have hy : inner ℝ 𝟙 y = 0 := by
    rw [inner_sum]; exact sum_eq_zero fun s _ => inner_one_w s
  have hTy : inner ℝ 𝟙 (T y) = 0 :=
    SpectralGapMixing.inner_apply_eq_zero hG (μ := d) (by rw [T_one G hreg]; simp) hy
  -- `‖y‖² = |S| - |S|²/n`
  have hy2 : ‖y‖ ^ 2 = #S - (#S : ℝ) ^ 2 / n := by
    have hind : ‖ind S‖ ^ 2 = #S := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [ind, WithLp.ofLp_sum, Finset.sum_apply, PiLp.single_apply, Real.norm_eq_abs,
        sq_abs]
      rw [← sum_filter_add_sum_filter_not univ (· ∈ S)]
      have h1 : ∀ v ∈ univ.filter (· ∈ S), (∑ s ∈ S, if v = s then (1 : ℝ) else 0) ^ 2 = 1 :=
        fun v hv => by rw [sum_ite_eq]; simp [(mem_filter.1 hv).2]
      have h2 : ∀ v ∈ univ.filter (· ∉ S), (∑ s ∈ S, if v = s then (1 : ℝ) else 0) ^ 2 = 0 :=
        fun v hv => by rw [sum_ite_eq]; simp [(mem_filter.1 hv).2]
      rw [sum_congr rfl h1, sum_congr rfl h2, sum_const, sum_const_zero, add_zero,
        filter_mem_eq_inter, univ_inter]
      simp
    have hpy := pyth (x := ((#S : ℝ) * (Fintype.card V : ℝ)⁻¹) • 𝟙) (y := y)
      (by rw [real_inner_smul_left, hy, mul_zero])
    rw [← ind_eq, hind, norm_sq_smul_one, hcard] at hpy
    have e : ((#S : ℝ) * (n : ℝ)⁻¹) ^ 2 * n = (#S : ℝ) ^ 2 / n := by
      have h := inv_mul_cancel₀ hN
      calc ((#S : ℝ) * (n : ℝ)⁻¹) ^ 2 * n = (#S : ℝ) ^ 2 * (n : ℝ)⁻¹ * ((n : ℝ)⁻¹ * n) := by
            ring
        _ = (#S : ℝ) ^ 2 / n := by rw [h, mul_one, div_eq_mul_inv]
    linarith
  have hsimple : ∀ j : Fin n, j ≠ ⟨0, hpos⟩ → hG.eigenvalues hn j ≠ (d : ℝ) := fun j hj h => by
    have := hβ j hj; rw [h, abs_of_nonneg (Nat.cast_nonneg _)] at this; linarith
  have hone0 : 𝟙 ≠ 0 := fun h => by
    have := congrArg (fun x : EuclideanSpace ℝ V => x (Classical.arbitrary V)) h
    simp [SpectralRadiusDegrees.one] at this
  have hTyb := SpectralGapMixing.norm_pow_apply_le_of_orthogonal hn hG hone0 (μ := d)
    (by rw [T_one G hreg]; simp) hsimple hβ0 hβ 1 hy
  simp only [pow_one] at hTyb
  have hdec : T (ind S) = (((#S : ℝ) * (n : ℝ)⁻¹) * d) • 𝟙 + T y := by
    rw [ind_eq, map_add, map_smul, T_one G hreg, smul_smul, hcard]
  have hpy := pyth (x := (((#S : ℝ) * (n : ℝ)⁻¹) * d) • 𝟙) (y := T y)
    (by rw [real_inner_smul_left, hTy, mul_zero])
  rw [← hdec, norm_sq_smul_one, hcard] at hpy
  rw [hpy]
  have h2 : ‖T y‖ ^ 2 ≤ β ^ 2 * ‖y‖ ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hTyb 2
  rw [hy2] at h2
  have e : ((#S : ℝ) * (n : ℝ)⁻¹ * d) ^ 2 * n = (d : ℝ) ^ 2 * (#S : ℝ) ^ 2 / n := by
    have h := inv_mul_cancel₀ hN
    calc ((#S : ℝ) * (n : ℝ)⁻¹ * d) ^ 2 * n =
          (d : ℝ) ^ 2 * (#S : ℝ) ^ 2 * (n : ℝ)⁻¹ * ((n : ℝ)⁻¹ * n) := by ring
      _ = (d : ℝ) ^ 2 * (#S : ℝ) ^ 2 / n := by rw [h, mul_one, div_eq_mul_inv]
  linarith

/-- Cauchy–Schwarz on the support: `(d |S|)² ≤ |N(S)| ‖A 𝟙_S‖²`. -/
theorem sq_le_card_mul_norm_sq (hreg : G.IsRegularOfDegree d) (S : Finset V) :
    ((d : ℝ) * #S) ^ 2 ≤ #(nbhd G S) * ‖T (ind S)‖ ^ 2 := by
  have hsum : ∑ v, (T (ind S)) v = d * #S := by
    simp only [apply_ind]
    rw [sum_comm]
    have : ∀ s ∈ S, (∑ v, if G.Adj v s then (1 : ℝ) else 0) = d := fun s _ => by
      rw [sum_boole]
      have h := hreg.degree_eq s
      rw [← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter] at h
      simp only [G.adj_comm _ s]
      exact_mod_cast h
    rw [sum_congr rfl this, sum_const, nsmul_eq_mul, mul_comm]
  have hsupp : ∑ v, (T (ind S)) v = ∑ v ∈ nbhd G S, (T (ind S)) v := by
    rw [← sum_subset (subset_univ _)]
    intro v _ hv
    rw [apply_ind]
    simp only [nbhd, mem_filter, mem_univ, true_and, not_exists, not_and] at hv
    exact sum_eq_zero fun s hs => by simp [hv s hs]
  have hcs := sq_sum_le_card_mul_sum_sq (s := nbhd G S) (f := fun v => (T (ind S)) v)
  have hsq : ∑ v ∈ nbhd G S, (T (ind S)) v ^ 2 ≤ ‖T (ind S)‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
  rw [← hsupp, hsum] at hcs
  calc ((d : ℝ) * #S) ^ 2 ≤ _ := hcs
    _ ≤ _ := mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg _)

include hG in
/-- **Tanner's bound**: `d² |S|² ≤ |N(S)| (d² |S|²/n + β² (|S| - |S|²/n))`. -/
theorem tanner (hreg : G.IsRegularOfDegree d) (hpos : 0 < n) {β : ℝ} (hβ0 : 0 ≤ β)
    (hβd : β < d) (hβ : ∀ j : Fin n, j ≠ ⟨0, hpos⟩ → |hG.eigenvalues hn j| ≤ β)
    (S : Finset V) :
    (d : ℝ) ^ 2 * (#S : ℝ) ^ 2 ≤
      #(nbhd G S) * ((d : ℝ) ^ 2 * (#S : ℝ) ^ 2 / n + β ^ 2 * (#S - (#S : ℝ) ^ 2 / n)) := by
  have h1 := sq_le_card_mul_norm_sq G hreg S
  have h2 := norm_sq_apply_le G hn hG hreg hpos hβ0 hβd hβ S
  rw [mul_pow] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _))

end TannerVertexExpansion
