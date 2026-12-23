/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# The Cauchy point of a trust-region subproblem

A trust-region method minimises the quadratic model `m(p) = ⟨g, p⟩ + ½ ⟨B p, p⟩` over the ball
`‖p‖ ≤ Δ`. The **Cauchy point** minimises `m` along the steepest descent direction `-g` within
the ball. Its decrease is the basic estimate behind the global convergence of every
trust-region method.

* `model_smul`: `m(-t g) = -t ‖g‖² + ½ t² ⟨B g, g⟩`;
* `cauchy_decrease` (Nocedal–Wright, Lemma 4.3): if `g ≠ 0`, `Δ > 0` and `⟨B v, v⟩ ≤ β ‖v‖²`
  with `β > 0`, some `p` with `‖p‖ ≤ Δ` along `-g` has
  `m(p) ≤ -½ ‖g‖ min(Δ, ‖g‖/β)`.

## References

* J. Nocedal and S. J. Wright, *Numerical Optimization*, §4.1 (2nd ed., Springer, 2006).
* A. R. Conn, N. I. M. Gould and Ph. L. Toint, *Trust-Region Methods*, §6.3 (SIAM, 2000).
-/

open RealInnerProductSpace

namespace TrustRegionCauchy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (B : E →ₗ[ℝ] E) (g : E)

/-- The quadratic model. -/
noncomputable def model (p : E) : ℝ := ⟪g, p⟫ + ⟪B p, p⟫ / 2

theorem model_smul (t : ℝ) :
    model B g (-t • g) = -t * ‖g‖ ^ 2 + t ^ 2 * ⟪B g, g⟫ / 2 := by
  simp only [model, map_smul, inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq,
    RCLike.conj_to_real]
  ring

/-- **The Cauchy decrease condition**. -/
theorem cauchy_decrease {Δ β : ℝ} (hg : g ≠ 0) (hΔ : 0 < Δ) (hβ : 0 < β)
    (hB : ∀ v, ⟪B v, v⟫ ≤ β * ‖v‖ ^ 2) :
    ∃ t : ℝ, 0 ≤ t ∧ ‖-t • g‖ ≤ Δ ∧
      model B g (-t • g) ≤ -(‖g‖ * min Δ (‖g‖ / β)) / 2 := by
  have hn : 0 < ‖g‖ := norm_pos_iff.2 hg
  set c := ⟪B g, g⟫
  have hc : c ≤ β * ‖g‖ ^ 2 := hB g
  have hnorm : ∀ t, 0 ≤ t → ‖-t • g‖ = t * ‖g‖ := by
    intro t ht; rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg ht]
  have hmin1 : min Δ (‖g‖ / β) ≤ Δ := min_le_left _ _
  have hmin2 : min Δ (‖g‖ / β) ≤ ‖g‖ / β := min_le_right _ _
  -- the boundary step `t = Δ / ‖g‖`
  set tb := Δ / ‖g‖
  have htb : 0 ≤ tb := (div_pos hΔ hn).le
  have htbn : tb * ‖g‖ = Δ := div_mul_cancel₀ _ hn.ne'
  by_cases hcase : c * Δ ≤ ‖g‖ ^ 3
  · -- the boundary point is good enough
    refine ⟨tb, htb, by rw [hnorm tb htb, htbn], ?_⟩
    rw [model_smul]
    have h1 : tb ^ 2 * c = Δ * (c * Δ) / ‖g‖ ^ 2 := by
      simp only [tb]; field_simp
    have h2 : tb * ‖g‖ ^ 2 = Δ * ‖g‖ := by
      simp only [tb]; field_simp
    have h3 : Δ * (c * Δ) / ‖g‖ ^ 2 ≤ Δ * ‖g‖ := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    have : -tb * ‖g‖ ^ 2 + tb ^ 2 * c / 2 ≤ -(Δ * ‖g‖) / 2 := by
      have : -tb * ‖g‖ ^ 2 = -(Δ * ‖g‖) := by rw [neg_mul, h2]
      rw [this, show tb ^ 2 * c / 2 = (tb ^ 2 * c) / 2 by ring, h1]
      linarith
    refine this.trans ?_
    have : ‖g‖ * min Δ (‖g‖ / β) ≤ Δ * ‖g‖ := by
      rw [mul_comm Δ]; exact mul_le_mul_of_nonneg_left hmin1 hn.le
    linarith
  · -- the interior minimiser `t* = ‖g‖² / c`
    push Not at hcase
    have hcpos : 0 < c := by
      by_contra h
      push Not at h
      have : c * Δ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h hΔ.le
      have : 0 < ‖g‖ ^ 3 := by positivity
      linarith
    set ts := ‖g‖ ^ 2 / c
    have hts : 0 ≤ ts := by positivity
    refine ⟨ts, hts, ?_, ?_⟩
    · rw [hnorm ts hts]
      simp only [ts]
      rw [div_mul_eq_mul_div, div_le_iff₀ hcpos]
      nlinarith
    · rw [model_smul]
      have h1 : -ts * ‖g‖ ^ 2 + ts ^ 2 * c / 2 = -(‖g‖ ^ 4 / c) / 2 := by
        simp only [ts]; field_simp; ring
      rw [h1]
      have h2 : ‖g‖ ^ 2 / β ≤ ‖g‖ ^ 4 / c := by
        rw [div_le_div_iff₀ hβ hcpos]
        nlinarith [sq_nonneg ‖g‖]
      have h3 : ‖g‖ * min Δ (‖g‖ / β) ≤ ‖g‖ ^ 2 / β := by
        calc ‖g‖ * min Δ (‖g‖ / β) ≤ ‖g‖ * (‖g‖ / β) := mul_le_mul_of_nonneg_left hmin2 hn.le
          _ = ‖g‖ ^ 2 / β := by ring
      linarith

end TrustRegionCauchy
