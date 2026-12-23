/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Field

/-!
# Radon's inequality

For `xᵢ ≥ 0`, `yᵢ > 0` and real `p ≥ 0`,
`∑ xᵢ^{p+1} / yᵢ^p ≥ (∑ xᵢ)^{p+1} / (∑ yᵢ)^p`.

* `radon`: the inequality, from Jensen's inequality for the convex map `t ↦ t^{p+1}` with
  weights `yᵢ / ∑ y` at the points `xᵢ / yᵢ`;
* `bergstrom`: the case `p = 1`, **Bergström's (Engel's, Titu's) inequality**
  `∑ xᵢ² / yᵢ ≥ (∑ xᵢ)² / ∑ yᵢ`, here for real `xᵢ` of any sign;
* `power_mean`: the case `yᵢ = 1`: `n^p ∑ xᵢ^{p+1} ≥ (∑ xᵢ)^{p+1}`.

## References
* J. Radon, *Über die absolut additiven Mengenfunktionen*, Wiener Sitzungsber. 122 (1913).
-/

open Finset Real

namespace RadonInequality

variable {ι : Type*} {s : Finset ι} {x y : ι → ℝ}

/-- **Radon's inequality**. -/
theorem radon (hx : ∀ i ∈ s, 0 ≤ x i) (hy : ∀ i ∈ s, 0 < y i) (hs : s.Nonempty) {p : ℝ}
    (hp : 0 ≤ p) :
    (∑ i ∈ s, x i) ^ (p + 1) / (∑ i ∈ s, y i) ^ p ≤ ∑ i ∈ s, x i ^ (p + 1) / y i ^ p := by
  set Y := ∑ i ∈ s, y i
  have hY : 0 < Y := sum_pos hy hs
  have hconv : ConvexOn ℝ (Set.Ici 0) fun t : ℝ => t ^ (p + 1) :=
    convexOn_rpow (by linarith)
  have hw0 : ∀ i ∈ s, 0 ≤ y i / Y := fun i hi => div_nonneg (hy i hi).le hY.le
  have hw1 : ∑ i ∈ s, y i / Y = 1 := by rw [← sum_div, div_self hY.ne']
  have hmem : ∀ i ∈ s, x i / y i ∈ Set.Ici (0 : ℝ) := fun i hi =>
    Set.mem_Ici.mpr (div_nonneg (hx i hi) (hy i hi).le)
  have hJ := hconv.map_sum_le hw0 hw1 hmem
  simp only [smul_eq_mul] at hJ
  have hl : ∑ i ∈ s, y i / Y * (x i / y i) = (∑ i ∈ s, x i) / Y := by
    rw [sum_div]
    exact sum_congr rfl fun i hi => by field_simp [(hy i hi).ne']
  have hr : ∀ i ∈ s, y i / Y * (x i / y i) ^ (p + 1) = x i ^ (p + 1) / y i ^ p / Y := by
    intro i hi
    have hyi := hy i hi
    rw [div_rpow (hx i hi) hyi.le, rpow_add hyi, rpow_one]
    field_simp
  rw [hl, sum_congr rfl hr, ← sum_div, div_rpow (sum_nonneg hx) hY.le, rpow_add hY, rpow_one,
    ← div_div, div_le_div_iff_of_pos_right hY] at hJ
  exact hJ

/-- **Bergström's inequality** `∑ xᵢ² / yᵢ ≥ (∑ xᵢ)² / ∑ yᵢ`, for real `xᵢ` of any sign. -/
theorem bergstrom (hy : ∀ i ∈ s, 0 < y i) (hs : s.Nonempty) :
    (∑ i ∈ s, x i) ^ 2 / ∑ i ∈ s, y i ≤ ∑ i ∈ s, x i ^ 2 / y i := by
  have hY : 0 < ∑ i ∈ s, y i := sum_pos hy hs
  rw [div_le_iff₀ hY]
  -- Cauchy–Schwarz: `(∑ xᵢ)² = (∑ (xᵢ/√yᵢ) √yᵢ)² ≤ (∑ xᵢ²/yᵢ)(∑ yᵢ)`
  have hcs := sum_mul_sq_le_sq_mul_sq s (fun i => x i / √(y i)) (fun i => √(y i))
  have h1 : ∑ i ∈ s, x i / √(y i) * √(y i) = ∑ i ∈ s, x i :=
    sum_congr rfl fun i hi => div_mul_cancel₀ _ (Real.sqrt_pos.mpr (hy i hi)).ne'
  have h2 : ∑ i ∈ s, (x i / √(y i)) ^ 2 = ∑ i ∈ s, x i ^ 2 / y i :=
    sum_congr rfl fun i hi => by rw [div_pow, Real.sq_sqrt (hy i hi).le]
  have h3 : ∑ i ∈ s, √(y i) ^ 2 = ∑ i ∈ s, y i :=
    sum_congr rfl fun i hi => Real.sq_sqrt (hy i hi).le
  rw [h1, h2, h3] at hcs
  exact hcs

/-- **Power-mean form**: `(∑ xᵢ)^{p+1} ≤ n^p ∑ xᵢ^{p+1}` for `xᵢ ≥ 0`. -/
theorem power_mean (hx : ∀ i ∈ s, 0 ≤ x i) (hs : s.Nonempty) {p : ℝ} (hp : 0 ≤ p) :
    (∑ i ∈ s, x i) ^ (p + 1) ≤ (#s : ℝ) ^ p * ∑ i ∈ s, x i ^ (p + 1) := by
  have h := radon (y := fun _ => 1) hx (fun _ _ => one_pos) hs hp
  simp only [one_rpow, div_one, sum_const, nsmul_eq_mul, mul_one] at h
  have hn : (0 : ℝ) < #s := by exact_mod_cast hs.card_pos
  rwa [div_le_iff₀ (rpow_pos_of_pos hn p), mul_comm] at h

end RadonInequality
