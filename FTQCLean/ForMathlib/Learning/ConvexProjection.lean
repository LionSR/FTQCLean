/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Learning.MoreauDecomposition
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal

/-!
# Existence of metric projections, the bipolar theorem and Farkas' alternative

The results in `FTQCLean.ForMathlib.Learning.MoreauDecomposition` and the splitting methods
built on it take a projection map as a hypothesis. Here we show such maps exist for every
nonempty complete convex set (via Mathlib's Hilbert projection theorem), and draw
consequences for cones.

* `Proj.exists_isProj`: a nonempty complete convex set has a projection map.
* `Proj.separate` (**strict separation**): if `x ∉ C`, then `y = x - P x` satisfies
  `⟨y, k⟩ < ⟨y, x⟩` for every `k ∈ C`.
* `Proj.bipolar` (**bipolar theorem**): for a complete convex cone, `K°° = K`.
* `Proj.farkas` (**Farkas' alternative** for complete convex cones): either `b ∈ K`, or some
  `y ∈ K°` has `⟨y, b⟩ > 0`.

## References

* H. H. Bauschke, P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*, Springer (2011), Theorem 3.16 and Corollary 6.34.
-/

namespace Proj

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {C : Set E}

/-- **Projections onto complete convex sets exist.** -/
theorem exists_isProj (hne : C.Nonempty) (hcomp : IsComplete C) (hconv : Convex ℝ C) :
    ∃ P : E → E, ∀ x, IsProj C x (P x) := by
  choose P hPC hP using exists_norm_eq_iInf_of_complete_convex hne hcomp hconv
  exact ⟨P, fun x => ⟨hPC x, (norm_eq_iInf_iff_real_inner_le_zero hconv (hPC x)).1 (hP x)⟩⟩

/-- **Strict separation.** -/
theorem separate {x p : E} (h : IsProj C x p) (hx : x ∉ C) (k : E) (hk : k ∈ C) :
    inner ℝ (x - p) k < inner ℝ (x - p) x := by
  have h1 := h.2 k hk
  have hne : x - p ≠ 0 := fun h0 => hx (sub_eq_zero.1 h0 ▸ h.1)
  have h2 : 0 < ‖x - p‖ ^ 2 := by positivity
  rw [inner_sub_right] at h1
  have e : inner ℝ (x - p) x = inner ℝ (x - p) p + ‖x - p‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← inner_add_right, add_sub_cancel]
  linarith

theorem mem_polar_polar (K : Set E) {x : E} (hx : x ∈ K) : x ∈ polar (polar K) :=
  fun y hy => by rw [real_inner_comm]; exact hy x hx

/-- **Bipolar theorem.** -/
theorem bipolar {K : Set E} (hne : K.Nonempty) (hcomp : IsComplete K) (hconv : Convex ℝ K)
    (hK : ∀ t : ℝ, 0 ≤ t → ∀ k ∈ K, t • k ∈ K) : polar (polar K) = K := by
  obtain ⟨P, hP⟩ := exists_isProj hne hcomp hconv
  ext x
  refine ⟨fun hx => ?_, mem_polar_polar K⟩
  have hpol := mem_polar hK (hP x)
  have h1 : inner ℝ x (x - P x) ≤ 0 := hx _ hpol
  have h0 := inner_eq_zero hK (hP x)
  have e : inner ℝ x (x - P x) = ‖x - P x‖ ^ 2 := by
    have := inner_sub_left (𝕜 := ℝ) x (P x) (x - P x)
    rw [real_inner_self_eq_norm_sq, real_inner_comm (x - P x) (P x), h0] at this
    linarith
  have : ‖x - P x‖ = 0 := by nlinarith [sq_nonneg ‖x - P x‖, norm_nonneg (x - P x)]
  rw [norm_eq_zero, sub_eq_zero] at this
  exact this ▸ (hP x).1

/-- **Farkas' alternative.** -/
theorem farkas {K : Set E} (hne : K.Nonempty) (hcomp : IsComplete K) (hconv : Convex ℝ K)
    (hK : ∀ t : ℝ, 0 ≤ t → ∀ k ∈ K, t • k ∈ K) (b : E) :
    b ∈ K ∨ ∃ y ∈ polar K, 0 < inner ℝ y b := by
  by_cases hb : b ∈ K
  · exact Or.inl hb
  · right
    rw [← bipolar hne hcomp hconv hK] at hb
    simp only [polar, Set.mem_ofPred_eq, not_forall, not_le] at hb
    obtain ⟨y, hy, hyb⟩ := hb
    exact ⟨y, hy, by rw [real_inner_comm]; exact hyb⟩

end Proj
