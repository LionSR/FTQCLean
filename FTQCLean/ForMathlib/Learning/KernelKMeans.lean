/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Learning.KMeans

/-!
# Kernel `k`-means and the scatter decomposition

For a finite set `S` of points `xᵢ` in a real inner product space with centroid `μ_S`, write
`W(S) = ∑_{i ∈ S} ‖xᵢ - μ_S‖²` for its within-cluster scatter.

* `KernelKMeans.sum_pair_sq`: `∑_{i, j ∈ S} ‖xᵢ - xⱼ‖² = 2 |S| W(S)`, so the `k`-means cost is
  a sum of within-cluster pairwise distances.
* `KernelKMeans.scatter_gram` (**kernel trick**):
  `W(S) = ∑_{i ∈ S} ⟨xᵢ, xᵢ⟩ - (1/|S|) ∑_{i, j ∈ S} ⟨xᵢ, xⱼ⟩`. The `k`-means objective depends on
  the data only through the Gram matrix, so it can be run with any positive-definite kernel
  in place of `⟨·, ·⟩` (kernel `k`-means).
* `KernelKMeans.total_scatter` (**total = within + between**): for any partition of the data
  into clusters by `a : ι → κ`,
  `∑ᵢ ‖xᵢ - y‖² = ∑ⱼ W(Cⱼ) + ∑ⱼ |Cⱼ| ‖μ_{Cⱼ} - y‖²`; minimizing the within-cluster scatter is
  the same as maximizing the between-cluster scatter.

## References

* B. Schölkopf, A. Smola, K.-R. Müller, *Nonlinear component analysis as a kernel eigenvalue
  problem*, Neural Comput. 10 (1998), 1299–1319.
* I. S. Dhillon, Y. Guan, B. Kulis, *Kernel k-means, spectral clustering and normalized cuts*,
  KDD (2004).
-/

open Finset

namespace KernelKMeans

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {κ : Type*}

/-- The centroid of a finite set of points (`0` for the empty set). -/
noncomputable def centroid (S : Finset κ) (x : κ → E) : E := (#S : ℝ)⁻¹ • ∑ j ∈ S, x j

/-- The within-cluster scatter. -/
noncomputable def scatter (S : Finset κ) (x : κ → E) : ℝ := ∑ i ∈ S, ‖x i - centroid S x‖ ^ 2

/-- Huygens' identity, valid also for the empty set. -/
theorem sum_sq_eq (S : Finset κ) (x : κ → E) (y : E) :
    ∑ i ∈ S, ‖x i - y‖ ^ 2 = scatter S x + #S * ‖centroid S x - y‖ ^ 2 := by
  rcases S.eq_empty_or_nonempty with h | h
  · subst h; simp [scatter]
  · exact KMeans.sum_sq_eq S h x y

/-- **Pairwise form of the scatter.** -/
theorem sum_pair_sq (S : Finset κ) (x : κ → E) :
    ∑ i ∈ S, ∑ j ∈ S, ‖x i - x j‖ ^ 2 = 2 * #S * scatter S x := by
  rw [sum_comm]
  simp only [sum_sq_eq S x, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
  have : ∑ j ∈ S, ‖centroid S x - x j‖ ^ 2 = scatter S x := by
    rw [scatter]; exact sum_congr rfl fun j _ => by rw [norm_sub_rev]
  rw [this]
  ring

/-- **The kernel trick for `k`-means**: the scatter depends only on inner products. -/
theorem scatter_gram (S : Finset κ) (hS : S.Nonempty) (x : κ → E) :
    scatter S x = ∑ i ∈ S, inner ℝ (x i) (x i) -
      (#S : ℝ)⁻¹ * ∑ i ∈ S, ∑ j ∈ S, inner ℝ (x i) (x j) := by
  have hN : (#S : ℝ) ≠ 0 := by exact_mod_cast hS.card_pos.ne'
  have h := sum_pair_sq S x
  have expand : ∑ i ∈ S, ∑ j ∈ S, ‖x i - x j‖ ^ 2 =
      2 * #S * ∑ i ∈ S, inner ℝ (x i) (x i) - 2 * ∑ i ∈ S, ∑ j ∈ S, inner ℝ (x i) (x j) := by
    have : ∀ i j, ‖x i - x j‖ ^ 2 =
        inner ℝ (x i) (x i) + inner ℝ (x j) (x j) - 2 * inner ℝ (x i) (x j) := by
      intro i j
      rw [@norm_sub_sq_real, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
      ring
    simp only [this, sum_sub_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
    ring
  rw [expand] at h
  field_simp
  linarith

/-- **Total scatter = within-cluster + between-cluster scatter.** -/
theorem total_scatter {ι : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] (x : ι → E)
    (a : ι → κ) (y : E) :
    ∑ i, ‖x i - y‖ ^ 2 = ∑ j, scatter (univ.filter fun i => a i = j) x +
      ∑ j, #(univ.filter fun i => a i = j) *
        ‖centroid (univ.filter fun i => a i = j) x - y‖ ^ 2 := by
  rw [← sum_add_distrib, ← sum_fiberwise_of_maps_to (g := a) (t := univ) fun _ _ => mem_univ _]
  exact sum_congr rfl fun j _ => sum_sq_eq _ x y

end KernelKMeans
