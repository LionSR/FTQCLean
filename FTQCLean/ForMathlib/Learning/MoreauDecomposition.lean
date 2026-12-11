/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Learning.FirmlyNonexpansive

/-!
# Metric projections onto convex sets and Moreau's cone decomposition

For a set `K` in a real inner product space, `p` is a *projection* of `x` onto `K` when `p ∈ K`
and the variational inequality `⟨x - p, k - p⟩ ≤ 0` holds for all `k ∈ K`. (For closed convex
`K` this characterises the nearest point.)

* `Proj.dist_le`: a projection is a nearest point of `K`.
* `Proj.unique`: projections are unique.
* `Proj.firmly`: any projection map is **firmly nonexpansive**, so the projection method and
  the results of `FTQCLean.ForMathlib.Learning.FirmlyNonexpansive` apply.
* For a cone `K` (closed under addition is not needed, only under nonnegative scaling):
  `Proj.inner_eq_zero` (`x - p ⊥ p`) and `Proj.mem_polar` (`x - p` lies in the polar cone
  `K° = {y | ∀ k ∈ K, ⟨y, k⟩ ≤ 0}`).
* `Proj.moreau` (**Moreau decomposition**): if `p` is the projection of `x` onto the cone `K`,
  then `x - p` is the projection of `x` onto `K°`; moreover `x = p + (x - p)` with
  `⟨p, x - p⟩ = 0` and `‖x‖² = ‖p‖² + ‖x - p‖²` (`Proj.pythagoras`).
* `Proj.of_decomp`: conversely, any orthogonal decomposition `x = a + b`, `a ∈ K`, `b ∈ K°`
  has `a` the projection of `x` onto `K`.
* `Proj.smul`: projection onto a cone is positively homogeneous.

## References

* J.-J. Moreau, *Décomposition orthogonale d'un espace hilbertien selon deux cônes mutuellement
  polaires*, C. R. Acad. Sci. Paris 255 (1962).
* H. H. Bauschke, P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*, Springer (2011), §3.2 and Theorem 6.30.
-/

namespace Proj

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `p` is a projection of `x` onto `K`. -/
def IsProj (K : Set E) (x p : E) : Prop := p ∈ K ∧ ∀ k ∈ K, inner ℝ (x - p) (k - p) ≤ 0

/-- The polar cone. -/
def polar (K : Set E) : Set E := {y | ∀ k ∈ K, inner ℝ y k ≤ 0}

variable {K : Set E} {x p q : E}

/-- **Projections are nearest points.** -/
theorem dist_le (h : IsProj K x p) {k : E} (hk : k ∈ K) : ‖x - p‖ ≤ ‖x - k‖ := by
  have e : x - k = (x - p) - (k - p) := by abel
  have hsq : ‖x - p‖ ^ 2 ≤ ‖x - k‖ ^ 2 := by
    have := norm_sub_sq_real (x - p) (k - p)
    rw [e]
    nlinarith [h.2 k hk, sq_nonneg ‖k - p‖]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 hsq

/-- The key two-point inequality: `‖p - q‖² ≤ ⟨x - y, p - q⟩`. -/
theorem two_point {y : E} (hp : IsProj K x p) (hq : IsProj K y q) :
    ‖p - q‖ ^ 2 ≤ inner ℝ (x - y) (p - q) := by
  have h1 := hp.2 q hq.1
  have h2 := hq.2 p hp.1
  have e : inner ℝ (x - y) (p - q) =
      inner ℝ (p - q) (p - q) + inner ℝ (x - p) (p - q) - inner ℝ (y - q) (p - q) := by
    rw [← inner_add_left, ← inner_sub_left]; congr 1; abel
  rw [show q - p = -(p - q) by abel, inner_neg_right] at h1
  rw [e, real_inner_self_eq_norm_sq]; linarith

/-- **Projections are unique.** -/
theorem unique (hp : IsProj K x p) (hq : IsProj K x q) : p = q := by
  have := two_point hp hq
  rw [sub_self, inner_zero_left] at this
  have : ‖p - q‖ = 0 := by nlinarith [sq_nonneg ‖p - q‖, norm_nonneg (p - q)]
  exact sub_eq_zero.1 (norm_eq_zero.1 this)

/-- **Projection maps are firmly nonexpansive.** -/
theorem firmly {P : E → E} (hP : ∀ x, IsProj K x (P x)) : FNE.Firmly P := fun x y => by
  exact two_point (hP x) (hP y)

section Cone

variable (hK : ∀ t : ℝ, 0 ≤ t → ∀ k ∈ K, t • k ∈ K)
include hK

/-- For a cone, `x - p ⊥ p`. -/
theorem inner_eq_zero (h : IsProj K x p) : inner ℝ (x - p) p = 0 := by
  have h0 := h.2 _ (hK 0 le_rfl p h.1)
  have h2 := h.2 _ (hK 2 (by norm_num) p h.1)
  rw [zero_smul, zero_sub, inner_neg_right] at h0
  rw [two_smul, add_sub_cancel_right] at h2
  linarith

/-- For a cone, `x - p` lies in the polar cone. -/
theorem mem_polar (h : IsProj K x p) : x - p ∈ polar K := by
  intro k hk
  have := h.2 k hk
  rw [inner_sub_right, inner_eq_zero hK h] at this
  linarith

/-- **Moreau decomposition.** -/
theorem moreau (h : IsProj K x p) : IsProj (polar K) x (x - p) := by
  refine ⟨mem_polar hK h, fun y hy => ?_⟩
  rw [sub_sub_cancel, inner_sub_right, real_inner_comm (x - p) p, inner_eq_zero hK h,
    sub_zero, real_inner_comm]
  exact hy p h.1

theorem pythagoras (h : IsProj K x p) : ‖x‖ ^ 2 = ‖p‖ ^ 2 + ‖x - p‖ ^ 2 := by
  have e : x = p + (x - p) := by abel
  conv_lhs => rw [e]
  rw [@norm_add_sq_real, real_inner_comm, inner_eq_zero hK h]
  ring

omit hK in
/-- **Orthogonal decompositions are projections.** -/
theorem of_decomp {a b : E} (ha : a ∈ K) (hb : b ∈ polar K) (hab : inner ℝ a b = 0)
    (hx : x = a + b) : IsProj K x a := by
  refine ⟨ha, fun k hk => ?_⟩
  rw [hx, add_sub_cancel_left, inner_sub_right, real_inner_comm a b, hab, sub_zero]
  exact hb k hk

/-- **Projection onto a cone is positively homogeneous.** -/
theorem smul {t : ℝ} (ht : 0 ≤ t) (h : IsProj K x p) : IsProj K (t • x) (t • p) := by
  refine of_decomp (hK t ht p h.1) ?_ ?_ (by rw [← smul_add, add_sub_cancel])
  · intro k hk
    rw [real_inner_smul_left]
    exact mul_nonpos_of_nonneg_of_nonpos ht (mem_polar hK h k hk)
  · rw [real_inner_smul_left, real_inner_smul_right, real_inner_comm,
      inner_eq_zero hK h, mul_zero, mul_zero]

end Cone

end Proj
