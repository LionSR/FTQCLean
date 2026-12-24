/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Rényi divergence of finite distributions

For probability vectors `p, q` with full support on a finite set, the Rényi divergence of order
`α ≠ 1` is
`D_α(p ‖ q) = log (∑ᵢ pᵢ^α qᵢ^(1-α)) / (α - 1)`.
We write `pᵢ^α qᵢ^(1-α) = qᵢ exp (α log (pᵢ/qᵢ))` and set `F(α) = log ∑ᵢ qᵢ exp (α log (pᵢ/qᵢ))`,
the cumulant generating function of the log-likelihood ratio under `q`. Then `F(0) = F(1) = 0`
and `D_α = (F(α) - F(1)) / (α - 1)` is a slope of `F`.

* `convexOn_F` : `F` is convex (Hölder, via the weighted AM–GM inequality).
* `renyi_monotoneOn` : `α ↦ D_α` is nondecreasing on `ℝ \ {1}`.
* `renyi_nonneg` : `D_α ≥ 0` for `α > 0`.
* `tendsto_renyi_one` : `D_α → KL(p ‖ q) = ∑ pᵢ log (pᵢ/qᵢ)` as `α → 1`.
* `renyi_two` : `D₂ = log ∑ pᵢ²/qᵢ = log (1 + χ²(p ‖ q))`.

## References

* A. Rényi, *On measures of entropy and information*, Proc. 4th Berkeley Symp. (1961).
* T. van Erven, P. Harremoës, *Rényi divergence and Kullback–Leibler divergence*, IEEE Trans.
  Inf. Theory 60 (2014).
-/

open Finset Real Filter Topology

namespace RenyiDivergence

variable {ι : Type*} [Fintype ι] (p q : ι → ℝ)

/-- `M(α) = ∑ᵢ qᵢ exp (α log (pᵢ/qᵢ)) = ∑ᵢ pᵢ^α qᵢ^(1-α)`. -/
noncomputable def M (α : ℝ) : ℝ := ∑ i, q i * exp (α * log (p i / q i))

/-- `F(α) = log M(α)`. -/
noncomputable def F (α : ℝ) : ℝ := log (M p q α)

/-- The Rényi divergence of order `α`. -/
noncomputable def renyi (α : ℝ) : ℝ := F p q α / (α - 1)

/-- The Kullback–Leibler divergence. -/
noncomputable def kl : ℝ := ∑ i, p i * log (p i / q i)

variable {p q}

theorem M_pos (hq : ∀ i, 0 < q i) (hq1 : ∑ i, q i = 1) (α : ℝ) : 0 < M p q α := by
  have hne : (univ : Finset ι).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    rw [h, sum_empty] at hq1
    exact zero_ne_one hq1
  exact sum_pos (fun i _ => mul_pos (hq i) (exp_pos _)) hne

theorem M_zero (hq1 : ∑ i, q i = 1) : M p q 0 = 1 := by simp [M, hq1]

theorem M_one (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i) (hp1 : ∑ i, p i = 1) : M p q 1 = 1 := by
  calc M p q 1 = ∑ i, p i := by
        refine sum_congr rfl fun i _ => ?_
        rw [one_mul, exp_log (div_pos (hp i) (hq i))]
        field_simp [(hq i).ne']
    _ = 1 := hp1

theorem F_zero (hq1 : ∑ i, q i = 1) : F p q 0 = 0 := by rw [F, M_zero hq1, log_one]

theorem F_one (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i) (hp1 : ∑ i, p i = 1) : F p q 1 = 0 := by
  rw [F, M_one hp hq hp1, log_one]

/-- Hölder's inequality in the form `M(a x + b y) ≤ M(x)^a M(y)^b`. -/
theorem M_le (hq : ∀ i, 0 < q i) (hq1 : ∑ i, q i = 1) {x y a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) : M p q (a * x + b * y) ≤ M p q x ^ a * M p q y ^ b := by
  set A := M p q x
  set B := M p q y
  have hA := M_pos (p := p) hq hq1 x
  have hB := M_pos (p := p) hq hq1 y
  have hterm : ∀ i, q i * exp ((a * x + b * y) * log (p i / q i)) ≤
      A ^ a * B ^ b * (a * (q i * exp (x * log (p i / q i)) / A) +
        b * (q i * exp (y * log (p i / q i)) / B)) := by
    intro i
    set u := exp (x * log (p i / q i))
    set v := exp (y * log (p i / q i))
    have hu : 0 < u := exp_pos _
    have hv : 0 < v := exp_pos _
    have he : exp ((a * x + b * y) * log (p i / q i)) = u ^ a * v ^ b := by
      rw [← exp_mul, ← exp_mul, ← exp_add]
      congr 1
      ring
    have hgm := geom_mean_le_arith_mean2_weighted ha hb (div_pos hu hA).le (div_pos hv hB).le hab
    rw [div_rpow hu.le hA.le, div_rpow hv.le hB.le] at hgm
    have hAa : 0 < A ^ a := rpow_pos_of_pos hA a
    have hBb : 0 < B ^ b := rpow_pos_of_pos hB b
    rw [he]
    have key : u ^ a * v ^ b ≤ A ^ a * B ^ b * (a * (u / A) + b * (v / B)) := by
      have e : u ^ a / A ^ a * (v ^ b / B ^ b) * (A ^ a * B ^ b) = u ^ a * v ^ b := by
        field_simp
      rw [← e, mul_comm (A ^ a * B ^ b)]
      exact mul_le_mul_of_nonneg_right hgm (mul_pos hAa hBb).le
    have hq0 := (hq i).le
    calc q i * (u ^ a * v ^ b) ≤ q i * (A ^ a * B ^ b * (a * (u / A) + b * (v / B))) :=
          mul_le_mul_of_nonneg_left key hq0
      _ = _ := by ring
  calc M p q (a * x + b * y) ≤ ∑ i, A ^ a * B ^ b * (a * (q i * exp (x * log (p i / q i)) / A) +
        b * (q i * exp (y * log (p i / q i)) / B)) := sum_le_sum fun i _ => hterm i
    _ = A ^ a * B ^ b * (a * (A / A) + b * (B / B)) := by
        rw [← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum, ← sum_div, ← sum_div]
        rfl
    _ = A ^ a * B ^ b := by rw [div_self hA.ne', div_self hB.ne', mul_one, mul_one, hab, mul_one]

/-- `F` is convex. -/
theorem convexOn_F (hq : ∀ i, 0 < q i) (hq1 : ∑ i, q i = 1) :
    ConvexOn ℝ Set.univ (F p q) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  simp only [smul_eq_mul, F]
  have hA := M_pos (p := p) hq hq1 x
  have hB := M_pos (p := p) hq hq1 y
  calc log (M p q (a * x + b * y)) ≤ log (M p q x ^ a * M p q y ^ b) :=
        log_le_log (M_pos hq hq1 _) (M_le hq hq1 ha hb hab)
    _ = a * log (M p q x) + b * log (M p q y) := by
        rw [log_mul (rpow_pos_of_pos hA a).ne' (rpow_pos_of_pos hB b).ne', log_rpow hA,
          log_rpow hB]

theorem renyi_eq_slope (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i) (hp1 : ∑ i, p i = 1) :
    renyi p q = slope (F p q) 1 := by
  funext α
  rw [slope_def_field, F_one hp hq hp1, sub_zero, renyi]

/-- **Monotonicity in the order**: `α ↦ D_α(p ‖ q)` is nondecreasing on `ℝ \ {1}`. -/
theorem renyi_monotoneOn (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i) (hp1 : ∑ i, p i = 1)
    (hq1 : ∑ i, q i = 1) : MonotoneOn (renyi p q) (Set.univ \ {1}) := by
  rw [renyi_eq_slope hp hq hp1]
  exact (convexOn_F hq hq1).slope_mono (Set.mem_univ 1)

/-- **Nonnegativity**: `D_α(p ‖ q) ≥ 0` for `α > 0`. -/
theorem renyi_nonneg (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i) (hp1 : ∑ i, p i = 1)
    (hq1 : ∑ i, q i = 1) {α : ℝ} (hα : 0 < α) : 0 ≤ renyi p q α := by
  rcases eq_or_ne α 1 with rfl | hα1
  · simp [renyi]
  have h0 : renyi p q 0 = 0 := by rw [renyi, F_zero hq1, zero_div]
  rw [← h0]
  exact renyi_monotoneOn hp hq hp1 hq1 ⟨Set.mem_univ _, by norm_num⟩
    ⟨Set.mem_univ _, hα1⟩ hα.le

theorem hasDerivAt_F (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i) (hp1 : ∑ i, p i = 1) :
    HasDerivAt (F p q) (kl p q) 1 := by
  have hM : HasDerivAt (M p q) (∑ i, q i * (exp (1 * log (p i / q i)) * log (p i / q i))) 1 := by
    have : ∀ i ∈ (univ : Finset ι), HasDerivAt (fun α => q i * exp (α * log (p i / q i)))
        (q i * (exp (1 * log (p i / q i)) * log (p i / q i))) 1 := by
      intro i _
      have h1 : HasDerivAt (fun α : ℝ => α * log (p i / q i)) (log (p i / q i)) 1 := by
        simpa using (hasDerivAt_id (1 : ℝ)).mul_const (log (p i / q i))
      exact (h1.exp).const_mul (q i)
    exact HasDerivAt.fun_sum this
  have h : HasDerivAt (F p q) _ 1 := hM.log (by rw [M_one hp hq hp1]; exact one_ne_zero)
  rw [M_one hp hq hp1, div_one] at h
  convert h using 1
  rw [kl]
  refine sum_congr rfl fun i _ => ?_
  rw [one_mul, exp_log (div_pos (hp i) (hq i))]
  field_simp [(hq i).ne']

/-- **Rényi divergence tends to the Kullback–Leibler divergence** as `α → 1`. -/
theorem tendsto_renyi_one (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i) (hp1 : ∑ i, p i = 1) :
    Tendsto (renyi p q) (𝓝[≠] 1) (𝓝 (kl p q)) := by
  rw [renyi_eq_slope hp hq hp1]
  exact (hasDerivAt_F hp hq hp1).tendsto_slope

/-- `D₂(p ‖ q) = log ∑ pᵢ²/qᵢ`. -/
theorem renyi_two (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i) :
    renyi p q 2 = log (∑ i, p i ^ 2 / q i) := by
  rw [renyi, F, M, show (2 : ℝ) - 1 = 1 by norm_num, div_one]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, exp_natCast_mul, exp_log (div_pos (hp i) (hq i))]
  field_simp [(hq i).ne']

end RenyiDivergence
