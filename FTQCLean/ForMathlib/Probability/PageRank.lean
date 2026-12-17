/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Probability.Doeblin

/-!
# PageRank

Given a stochastic "link" matrix `P`, a teleportation distribution `ν` and a damping factor
`α ∈ [0, 1)`, the **Google matrix** is `G = α P + (1 - α) 𝟙 νᵀ`. It satisfies Doeblin's
minorisation condition with constant `1 - α`, so (`Doeblin`):

* `PageRank.exists_unique`: there is a unique **PageRank vector** `π` (a probability vector with
  `π G = π`);
* `PageRank.power_method`: the power method converges geometrically,
  `‖μ Gᵗ - π‖₁ ≤ 2 αᵗ` for every starting distribution `μ`.

## References

* S. Brin, L. Page, *The anatomy of a large-scale hypertextual Web search engine* (1998).
* A. N. Langville, C. D. Meyer, *Google's PageRank and Beyond* (2006), ch. 4.
-/

open Finset Matrix Doeblin

namespace PageRank

variable {n : Type*} [Fintype n]

/-- The Google matrix `α P + (1 - α) 𝟙 νᵀ`. -/
def google (P : Matrix n n ℝ) (ν : n → ℝ) (α : ℝ) : Matrix n n ℝ :=
  fun i j => α * P i j + (1 - α) * ν j

variable {P : Matrix n n ℝ} {ν : n → ℝ} {α : ℝ}

lemma stochastic (hP : Stochastic P) (hν : IsProb ν) (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    Stochastic (google P ν α) := by
  refine ⟨fun i j => ?_, fun i => ?_⟩
  · have := hP.1 i j
    have := hν.1 j
    unfold google
    have : 0 ≤ 1 - α := by linarith
    positivity
  · simp only [google, sum_add_distrib, ← mul_sum, hP.2 i, hν.2]
    ring

lemma minor (hP : Stochastic P) (hν : IsProb ν) (h0 : 0 ≤ α) :
    Minor (google P ν α) (1 - α) ν :=
  ⟨hν.2, fun i j => by
    unfold google
    have := mul_nonneg h0 (hP.1 i j)
    linarith⟩

/-- **Existence and uniqueness of PageRank.** -/
theorem exists_unique [Nonempty n] (hP : Stochastic P) (hν : IsProb ν) (h0 : 0 ≤ α)
    (h1 : α < 1) : ∃! π : n → ℝ, IsProb π ∧ π ᵥ* google P ν α = π := by
  obtain ⟨π, hπ, hst⟩ := exists_stationary (stochastic hP hν h0 h1.le)
  refine ⟨π, ⟨hπ, hst⟩, fun π' ⟨hπ', hst'⟩ => ?_⟩
  exact stationary_unique (stochastic hP hν h0 h1.le) (minor hP hν h0) (by linarith) hπ' hπ
    hst' hst

/-- **The power method converges geometrically** at rate `α`. -/
theorem power_method (hP : Stochastic P) (hν : IsProb ν) (h0 : 0 ≤ α) (h1 : α ≤ 1)
    {π μ : n → ℝ} (hπ : IsProb π) (hst : π ᵥ* google P ν α = π) (hμ : IsProb μ) (t : ℕ) :
    norm1 (step (google P ν α) μ t - π) ≤ 2 * α ^ t := by
  have := convergence_two (stochastic hP hν h0 h1) (minor hP hν h0) (by linarith) hπ hst hμ t
  rwa [sub_sub_cancel] at this

end PageRank
