/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Learning.KrasnoselskiiMann
import Mathlib.Topology.Sequences
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Convergence of Fejér monotone sequences in finite dimension

A sequence `x_k` is *Fejér monotone* with respect to a set `C` if `‖x_{k+1} - p‖ ≤ ‖x_k - p‖` for
every `p ∈ C`. All the splitting methods in this library (Krasnoselskii–Mann, proximal point,
Douglas–Rachford, alternating projections, extragradient) produce Fejér monotone sequences.

* `Fejer.tendsto_of_fejer`: in a proper space (e.g. a finite-dimensional inner product space),
  a Fejér monotone sequence with respect to a nonempty `C` all of whose subsequential limits
  lie in `C` converges to a point of `C`.
* `Fejer.km_tendsto`: as an application, for a nonexpansive `R` with a fixed point and
  `0 < t < 1`, the Krasnoselskii–Mann iterates `x_{k+1} = (1 - t) x_k + t R x_k` converge to
  a fixed point of `R`.

## References

* H. H. Bauschke, P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*, Springer (2011), Theorems 5.5 and 5.15.
-/

open Filter Topology Finset

namespace Fejer

section Proper

variable {E : Type*} [NormedAddCommGroup E] [ProperSpace E]

/-- **Fejér monotone sequences converge.** -/
theorem tendsto_of_fejer {x : ℕ → E} {C : Set E} {p₀ : E} (hp₀ : p₀ ∈ C)
    (hF : ∀ p ∈ C, ∀ k, ‖x (k + 1) - p‖ ≤ ‖x k - p‖)
    (hclu : ∀ y (φ : ℕ → ℕ), StrictMono φ → Tendsto (x ∘ φ) atTop (𝓝 y) → y ∈ C) :
    ∃ y ∈ C, Tendsto x atTop (𝓝 y) := by
  -- the sequence is bounded, so it has a convergent subsequence
  have hanti : ∀ p ∈ C, Antitone fun k => ‖x k - p‖ := fun p hp =>
    antitone_nat_of_succ_le (hF p hp)
  have hmem : ∀ k, x k ∈ Metric.closedBall p₀ ‖x 0 - p₀‖ := fun k => by
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact hanti p₀ hp₀ (Nat.zero_le k)
  obtain ⟨y, -, φ, hφ, hlim⟩ := (isCompact_closedBall p₀ ‖x 0 - p₀‖).tendsto_subseq hmem
  have hyC := hclu y φ hφ hlim
  refine ⟨y, hyC, ?_⟩
  -- the distances to `y` decrease, and tend to `0` along the subsequence
  have hd : Tendsto (fun k => ‖x k - y‖) atTop (𝓝 (⨅ k, ‖x k - y‖)) :=
    tendsto_atTop_ciInf (hanti y hyC) ⟨0, by rintro _ ⟨k, rfl⟩; exact norm_nonneg _⟩
  have hd0 : Tendsto (fun k => ‖x (φ k) - y‖) atTop (𝓝 0) := by
    have := (hlim.sub_const y).norm
    simpa using this
  have hsub : Tendsto (fun k => ‖x (φ k) - y‖) atTop (𝓝 (⨅ k, ‖x k - y‖)) :=
    hd.comp hφ.tendsto_atTop
  have h0 : (⨅ k, ‖x k - y‖) = 0 := tendsto_nhds_unique hsub hd0
  rw [h0] at hd
  exact tendsto_iff_norm_sub_tendsto_zero.2 hd

end Proper

section KM

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]

/-- **Krasnoselskii–Mann iterates converge to a fixed point.** -/
theorem km_tendsto {R : E → E} (hR : ∀ x y, ‖R x - R y‖ ≤ ‖x - y‖) {p : E} (hp : R p = p)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (x₀ : E) :
    ∃ y, R y = y ∧ Tendsto (KM.iter R t x₀) atTop (𝓝 y) := by
  set x := KM.iter R t x₀
  -- residuals tend to zero
  have hc : 0 < t * (1 - t) := mul_pos ht0 (by linarith)
  have hsum : Summable fun k => ‖x k - R (x k)‖ ^ 2 := by
    refine summable_of_sum_range_le (c := ‖x₀ - p‖ ^ 2 / (t * (1 - t)))
      (fun k => sq_nonneg _) fun K => ?_
    rw [le_div_iff₀ hc, mul_comm]
    exact KM.sum_residual_le hR hp ht0.le x₀ K
  have hres : Tendsto (fun k => x k - R (x k)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k => ‖x k - R (x k)‖ ^ 2) atTop (𝓝 0) := hsum.tendsto_atTop_zero
    have h2 : Tendsto (fun k => ‖x k - R (x k)‖) atTop (𝓝 0) := by
      have := h1.sqrt
      simpa [Real.sqrt_sq (norm_nonneg _)] using this
    exact tendsto_zero_iff_norm_tendsto_zero.2 h2
  have hRc : Continuous R :=
    LipschitzWith.continuous (K := 1) (LipschitzWith.of_dist_le_mul fun x y => by
      simp only [NNReal.coe_one, one_mul, dist_eq_norm]; exact hR x y)
  obtain ⟨y, hy, hlim⟩ := tendsto_of_fejer (C := {q | R q = q}) (x := x) hp
    (fun q hq k => by
      have h := KM.step_dist hR hq ht0.le (x k)
      have hle : ‖x (k + 1) - q‖ ^ 2 ≤ ‖x k - q‖ ^ 2 := by
        change ‖((1 - t) • x k + t • R (x k)) - q‖ ^ 2 ≤ _
        nlinarith [sq_nonneg ‖x k - R (x k)‖]
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 hle)
    (fun y φ hφ hlim => by
      have h1 : Tendsto (fun k => x (φ k) - R (x (φ k))) atTop (𝓝 0) :=
        hres.comp hφ.tendsto_atTop
      have h2 : Tendsto (fun k => x (φ k) - R (x (φ k))) atTop (𝓝 (y - R y)) :=
        hlim.sub ((hRc.tendsto y).comp hlim)
      have := tendsto_nhds_unique h2 h1
      exact (sub_eq_zero.1 this).symm)
  exact ⟨y, hy, hlim⟩

end KM

end Fejer
