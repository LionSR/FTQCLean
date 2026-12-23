/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# The BFGS update

Quasi-Newton methods maintain an approximation `B` of the Hessian.  After a step `s` with
gradient change `y`, the BFGS update is
`B⁺ v = B v - (⟪B s, v⟫ / ⟪B s, s⟫) B s + (⟪y, v⟫ / ⟪y, s⟫) y`,
i.e. `B⁺ = B - B s sᵀ B / (sᵀ B s) + y yᵀ / (yᵀ s)`.

## Main results

* `secant`: `B⁺ s = y` (the secant / quasi-Newton equation).
* `symm`: `B⁺` is self-adjoint whenever `B` is.
* `cauchy_schwarz`: `⟪B s, v⟫² ≤ ⟪B s, s⟫ ⟪B v, v⟫` for positive semidefinite self-adjoint `B`.
* `posDef`: if `B` is positive definite and the curvature condition `⟪y, s⟫ > 0` holds, then
  `B⁺` is positive definite.  This keeps BFGS directions descent directions.
-/

open RealInnerProductSpace

namespace BFGS

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The BFGS update of `B` along step `s` and gradient change `y`. -/
noncomputable def update (B : E → E) (s y : E) (v : E) : E :=
  B v - (⟪B s, v⟫ / ⟪B s, s⟫) • B s + (⟪y, v⟫ / ⟪y, s⟫) • y

/-- **Secant equation.** -/
theorem secant (B : E → E) {s y : E} (hBs : ⟪B s, s⟫ ≠ 0) (hys : ⟪y, s⟫ ≠ 0) :
    update B s y s = y := by
  simp only [update, div_self hBs, div_self hys, one_smul, sub_self, zero_add]

/-- Self-adjointness for a map `E → E`. -/
def Symm (B : E → E) : Prop := ∀ u v, ⟪B u, v⟫ = ⟪u, B v⟫

/-- **The update preserves symmetry.** -/
theorem symm {B : E → E} (hB : Symm B) (s y : E) : Symm (update B s y) := by
  intro u v
  simp only [update, inner_add_left, inner_sub_left, inner_smul_left, inner_add_right,
    inner_sub_right, inner_smul_right, RCLike.conj_to_real, hB u v]
  rw [real_inner_comm (B s) u, real_inner_comm y u]
  ring

/-- `B`-weighted Cauchy–Schwarz. -/
theorem cauchy_schwarz {B : E → E} (hBl : ∀ (a : ℝ) u v, B (u - a • v) = B u - a • B v)
    (hB : Symm B) (hpsd : ∀ v, 0 ≤ ⟪B v, v⟫) (s v : E) (hs : 0 < ⟪B s, s⟫) :
    ⟪B s, v⟫ ^ 2 ≤ ⟪B s, s⟫ * ⟪B v, v⟫ := by
  set a := ⟪B s, s⟫
  set β := ⟪B s, v⟫
  have hsv : ⟪B v, s⟫ = β := by rw [hB, real_inner_comm]
  have h := hpsd (v - (β / a) • s)
  rw [hBl, inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_left,
    inner_smul_right, inner_smul_right, hsv] at h
  simp only [RCLike.conj_to_real] at h
  have key : 0 ≤ ⟪B v, v⟫ - β ^ 2 / a := by
    have : ⟪B v, v⟫ - β / a * β - (β / a * β - β / a * (β / a * a)) = ⟪B v, v⟫ - β ^ 2 / a := by
      field_simp; ring
    linarith
  have : β ^ 2 / a ≤ ⟪B v, v⟫ := by linarith
  rwa [div_le_iff₀ hs, mul_comm] at this

/-- **BFGS preserves positive definiteness** under the curvature condition `⟪y, s⟫ > 0`. -/
theorem posDef {B : E → E} (hBl : ∀ (a : ℝ) u v, B (u - a • v) = B u - a • B v)
    (hB : Symm B) (hpd : ∀ v, v ≠ 0 → 0 < ⟪B v, v⟫) {s y : E} (hys : 0 < ⟪y, s⟫) :
    ∀ v, v ≠ 0 → 0 < ⟪update B s y v, v⟫ := by
  have hpsd : ∀ v, 0 ≤ ⟪B v, v⟫ := by
    intro v
    by_cases hv : v = 0
    · have := hBl 1 0 0
      simp only [one_smul, sub_self] at this
      rw [hv, this, inner_zero_left]
    · exact (hpd v hv).le
  have hs0 : s ≠ 0 := by rintro rfl; simp at hys
  have ha := hpd s hs0
  intro v hv
  set a := ⟪B s, s⟫
  set β := ⟪B s, v⟫
  have hq : ⟪update B s y v, v⟫ = (⟪B v, v⟫ - β ^ 2 / a) + ⟪y, v⟫ ^ 2 / ⟪y, s⟫ := by
    simp only [update, inner_add_left, inner_sub_left, inner_smul_left, RCLike.conj_to_real]
    ring
  rw [hq]
  have hcs := cauchy_schwarz hBl hB hpsd s v ha
  have h1 : 0 ≤ ⟪B v, v⟫ - β ^ 2 / a := by
    rw [sub_nonneg, div_le_iff₀ ha, mul_comm]; exact hcs
  have h2 : 0 ≤ ⟪y, v⟫ ^ 2 / ⟪y, s⟫ := by positivity
  -- either `v` is not parallel to `s`, or the curvature term is positive
  by_cases hw : v - (β / a) • s = 0
  · have hvs : v = (β / a) • s := sub_eq_zero.1 hw
    have hβ : β ≠ 0 := by
      intro h0
      rw [h0, zero_div, zero_smul] at hvs
      exact hv hvs
    have : 0 < ⟪y, v⟫ ^ 2 / ⟪y, s⟫ := by
      rw [hvs, inner_smul_right]
      have : β / a * ⟪y, s⟫ ≠ 0 := mul_ne_zero (div_ne_zero hβ ha.ne') hys.ne'
      positivity
    linarith
  · have hpos := hpd _ hw
    have hsv : ⟪B v, s⟫ = β := by rw [hB, real_inner_comm]
    rw [hBl, inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left,
      inner_smul_left, inner_smul_right, inner_smul_right, hsv] at hpos
    simp only [RCLike.conj_to_real] at hpos
    have : ⟪B v, v⟫ - β / a * β - (β / a * β - β / a * (β / a * a)) = ⟪B v, v⟫ - β ^ 2 / a := by
      field_simp; ring
    linarith

end BFGS
