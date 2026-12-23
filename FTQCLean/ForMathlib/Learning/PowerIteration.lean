/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp

/-!
# The power method for a symmetric matrix

We work in an orthonormal eigenbasis of a symmetric matrix `A`, with eigenvalues `λᵢ`, so a
vector is its coordinate vector `v` and `Aᵏ v` has coordinates `λᵢᵏ vᵢ` (`PowerIteration.iter`).
Let `j` be a dominant index: `|λᵢ| ≤ ρ < |λⱼ|` for `i ≠ j`, and `cⱼ ≠ 0` for the start `c`.

* `PowerIteration.tan_sq_iter`: the squared tangent of the angle between the iterate and the
  dominant eigenvector, `tan² θ(v) = ∑_{i ≠ j} vᵢ² / vⱼ²`, decays geometrically:
  `tan² θₖ ≤ (ρ / |λⱼ|)^{2k} tan² θ₀`; it tends to `0` (`PowerIteration.tendsto_tan_sq`).
* `PowerIteration.rayleigh_le` (**Rayleigh–Ritz**): the Rayleigh quotient
  `R(v) = ∑ λᵢ vᵢ² / ∑ vᵢ²` lies below the top eigenvalue.
* `PowerIteration.abs_rayleigh_sub_le`: `|λⱼ - R(v)| ≤ D tan² θ(v)` with
  `D = max_i |λⱼ - λᵢ|`, so the eigenvalue estimate converges at the *squared* rate
  `(ρ / |λⱼ|)^{2k}` (`PowerIteration.rayleigh_iter`).

## References

* R. von Mises, H. Pollaczek-Geiringer, *Praktische Verfahren der Gleichungsauflösung*,
  ZAMM 9 (1929), 152–164.
* G. H. Golub, C. F. Van Loan, *Matrix Computations*, 4th ed., JHU Press (2013), §8.2.1.
-/

open Finset Filter Topology

namespace PowerIteration

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The `k`-th power iterate `Aᵏ c` in eigen-coordinates. -/
def iter (lam c : ι → ℝ) (k : ℕ) : ι → ℝ := fun i => lam i ^ k * c i

/-- The squared tangent of the angle to the `j`-th eigenvector. -/
noncomputable def tanSq (j : ι) (v : ι → ℝ) : ℝ := (∑ i ∈ univ.erase j, v i ^ 2) / v j ^ 2

/-- The Rayleigh quotient. -/
noncomputable def rayleigh (lam v : ι → ℝ) : ℝ := (∑ i, lam i * v i ^ 2) / ∑ i, v i ^ 2

/-- **Geometric decay of the tangent.** -/
theorem tan_sq_iter {lam c : ι → ℝ} {j : ι} {ρ : ℝ}
    (hdom : ∀ i ≠ j, |lam i| ≤ ρ) (hj : lam j ≠ 0) (hc : c j ≠ 0) (k : ℕ) :
    tanSq j (iter lam c k) ≤ (ρ / |lam j|) ^ (2 * k) * tanSq j c := by
  have hcj : c j ^ 2 ≠ 0 := by positivity
  have hlj : lam j ^ k ≠ 0 := pow_ne_zero _ hj
  rw [tanSq, tanSq, sum_div, sum_div, mul_sum]
  refine sum_le_sum fun i hi => ?_
  have hi' := hdom i (ne_of_mem_erase hi)
  have hr : |lam i / lam j| ≤ ρ / |lam j| := by
    rw [abs_div]; exact div_le_div_of_nonneg_right hi' (abs_nonneg _)
  have h1 : ((lam i / lam j) ^ k) ^ 2 ≤ (ρ / |lam j|) ^ (2 * k) := by
    rw [← sq_abs, abs_pow, mul_comm, pow_mul]
    exact pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (abs_nonneg _) hr k) 2
  have e : (iter lam c k i) ^ 2 / (iter lam c k j) ^ 2 =
      ((lam i / lam j) ^ k) ^ 2 * (c i ^ 2 / c j ^ 2) := by
    simp only [iter, div_pow]
    field_simp
  rw [e]
  exact mul_le_mul_of_nonneg_right h1 (div_nonneg (sq_nonneg _) (sq_nonneg _))

theorem tendsto_tan_sq {lam c : ι → ℝ} {j : ι} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hdom : ∀ i ≠ j, |lam i| ≤ ρ) (hgap : ρ < |lam j|) (hc : c j ≠ 0) :
    Tendsto (fun k => tanSq j (iter lam c k)) atTop (𝓝 0) := by
  have hj : lam j ≠ 0 := abs_pos.1 (hρ.trans_lt hgap)
  have hr0 : 0 ≤ ρ / |lam j| := div_nonneg hρ (abs_nonneg _)
  have hr1 : ρ / |lam j| < 1 := (div_lt_one (hρ.trans_lt hgap)).2 hgap
  have hgeo : Tendsto (fun k => ((ρ / |lam j|) ^ 2) ^ k * tanSq j c) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      (by nlinarith : (ρ / |lam j|) ^ 2 < 1)).mul_const (tanSq j c)
  refine squeeze_zero (fun k => ?_) (fun k => ?_) hgeo
  · rw [tanSq]
    exact div_nonneg (sum_nonneg fun i _ => sq_nonneg _) (sq_nonneg _)
  · rw [← pow_mul]
    exact tan_sq_iter hdom hj hc k

omit [DecidableEq ι] in
/-- **Rayleigh–Ritz**: the Rayleigh quotient is at most the largest eigenvalue. -/
theorem rayleigh_le {lam v : ι → ℝ} {j : ι} (htop : ∀ i, lam i ≤ lam j)
    (hv : 0 < ∑ i, v i ^ 2) : rayleigh lam v ≤ lam j := by
  rw [rayleigh, div_le_iff₀ hv, mul_sum]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (htop i) (sq_nonneg _)

/-- **Eigenvalue error is quadratic in the tangent.** -/
theorem abs_rayleigh_sub_le {lam v : ι → ℝ} {j : ι} {D : ℝ}
    (hD : ∀ i, |lam j - lam i| ≤ D) (hv : v j ≠ 0) :
    |lam j - rayleigh lam v| ≤ D * tanSq j v := by
  have hpos : 0 < ∑ i, v i ^ 2 :=
    lt_of_lt_of_le (by positivity) (single_le_sum (fun i _ => sq_nonneg (v i)) (mem_univ j))
  have h : lam j - rayleigh lam v = (∑ i ∈ univ.erase j, (lam j - lam i) * v i ^ 2) /
      ∑ i, v i ^ 2 := by
    rw [rayleigh, eq_div_iff hpos.ne', sub_mul, div_mul_cancel₀ _ hpos.ne', mul_sum,
      ← sum_sub_distrib, ← sum_erase_add _ _ (mem_univ j), sub_self, add_zero]
    exact sum_congr rfl fun i _ => by ring
  have hD0 : 0 ≤ D := (abs_nonneg _).trans (hD j)
  rw [h, abs_div, abs_of_pos hpos, tanSq, div_le_iff₀ hpos]
  calc |∑ i ∈ univ.erase j, (lam j - lam i) * v i ^ 2|
      ≤ ∑ i ∈ univ.erase j, D * v i ^ 2 := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
        rw [abs_mul, abs_of_nonneg (sq_nonneg (v i))]
        exact mul_le_mul_of_nonneg_right (hD i) (sq_nonneg _)
    _ = D * ((∑ i ∈ univ.erase j, v i ^ 2) / v j ^ 2) * v j ^ 2 := by
        rw [← mul_sum]; field_simp
    _ ≤ D * ((∑ i ∈ univ.erase j, v i ^ 2) / v j ^ 2) * ∑ i, v i ^ 2 := by
        refine mul_le_mul_of_nonneg_left
          (single_le_sum (fun i _ => sq_nonneg (v i)) (mem_univ j)) ?_
        exact mul_nonneg hD0 (div_nonneg (sum_nonneg fun i _ => sq_nonneg _) (sq_nonneg _))

/-- **The power method's eigenvalue estimate converges at the squared rate.** -/
theorem rayleigh_iter {lam c : ι → ℝ} {j : ι} {ρ D : ℝ}
    (hdom : ∀ i ≠ j, |lam i| ≤ ρ) (hj : lam j ≠ 0) (hc : c j ≠ 0)
    (hD : ∀ i, |lam j - lam i| ≤ D) (k : ℕ) :
    |lam j - rayleigh lam (iter lam c k)| ≤ D * ((ρ / |lam j|) ^ (2 * k) * tanSq j c) := by
  have hD0 : 0 ≤ D := (abs_nonneg _).trans (hD j)
  refine (abs_rayleigh_sub_le hD (by simp [iter, hj, hc])).trans ?_
  exact mul_le_mul_of_nonneg_left (tan_sq_iter hdom hj hc k) hD0

end PowerIteration
