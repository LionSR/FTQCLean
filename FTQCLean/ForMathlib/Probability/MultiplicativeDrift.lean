/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Probability.FosterLyapunov
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The multiplicative drift theorem

Let `P` be a stochastic matrix on a finite state space and `V ≥ 0` a potential taking values in
`{0} ∪ [s_min, ∞)` with `s_min > 0`. If `V` shrinks by a factor `1 - δ` in expectation,
`∑_y P x y V y ≤ (1 - δ) V x` whenever `V x ≠ 0`, then the expected time to reach `V = 0`
from `x` is at most `(1 + ln (V x / s_min)) / δ`.

* `g`: the transformed potential, `0` on `V = 0` and `1 + ln (V / s_min)` elsewhere;
* `g_le`: the concavity step `g y ≤ g x + V y / V x - 1`, from `ln t ≤ t - 1`;
* `g_drift`: `g` has additive drift `δ`;
* `hit_le` (**Doerr–Johannsen–Winzen**): `E_x[min(τ, n)] ≤ (1 + ln (V x / s_min)) / δ`,
  by Foster's criterion (`FosterLyapunov.hit_le_of_drift`) applied to `g`.

This is the standard tool for runtime analysis of randomized search heuristics, such as the
`O(n log n)` bound for the (1+1) evolutionary algorithm on OneMax.

## References

* B. Doerr, D. Johannsen, C. Winzen, *Multiplicative drift analysis*, Algorithmica 64 (2012).
-/

open Finset Real

namespace MultiplicativeDrift

variable {S : Type*} [Fintype S] {P : S → S → ℝ} {V : S → ℝ} {smin δ : ℝ}

/-- The transformed potential. -/
noncomputable def g (V : S → ℝ) (smin : ℝ) (y : S) : ℝ :=
  if V y = 0 then 0 else 1 + log (V y / smin)

omit [Fintype S] in
theorem g_le (hs : 0 < smin) (hV : ∀ x, V x = 0 ∨ smin ≤ V x) {x : S} (hx : V x ≠ 0) (y : S) :
    g V smin y ≤ g V smin x + V y / V x - 1 := by
  have hVx : smin ≤ V x := (hV x).resolve_left hx
  have hxpos : 0 < V x := lt_of_lt_of_le hs hVx
  simp only [g, hx, ↓reduceIte]
  split_ifs with hy
  · rw [hy, zero_div]
    have : 0 ≤ log (V x / smin) := log_nonneg ((one_le_div hs).mpr hVx)
    linarith
  · have hVy : smin ≤ V y := (hV y).resolve_left hy
    have hypos : 0 < V y := lt_of_lt_of_le hs hVy
    have e : log (V y / smin) = log (V x / smin) + log (V y / V x) := by
      rw [← log_mul (by positivity) (by positivity)]
      congr 1; field_simp
    have := log_le_sub_one_of_pos (show 0 < V y / V x by positivity)
    linarith

theorem g_drift (hP0 : ∀ x y, 0 ≤ P x y) (hP1 : ∀ x, ∑ y, P x y = 1) (hs : 0 < smin)
    (hV : ∀ x, V x = 0 ∨ smin ≤ V x)
    (hdrift : ∀ x, V x ≠ 0 → ∑ y, P x y * V y ≤ (1 - δ) * V x) {x : S} (hx : V x ≠ 0) :
    ∑ y, P x y * g V smin y ≤ g V smin x - δ := by
  have hxpos : 0 < V x := lt_of_lt_of_le hs ((hV x).resolve_left hx)
  calc ∑ y, P x y * g V smin y ≤ ∑ y, P x y * (g V smin x - 1 + V y / V x) :=
        sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (by linarith [g_le hs hV hx y]) (hP0 x y)
    _ = (g V smin x - 1) * ∑ y, P x y + (∑ y, P x y * V y) / V x := by
        rw [mul_sum, div_eq_mul_inv, sum_mul, ← sum_add_distrib]
        exact sum_congr rfl fun y _ => by ring
    _ ≤ (g V smin x - 1) * 1 + (1 - δ) * V x / V x := by
        rw [hP1 x]; gcongr; exact hdrift x hx
    _ = g V smin x - δ := by field_simp; ring

open scoped Classical in
/-- **The multiplicative drift theorem**. -/
theorem hit_le (hP0 : ∀ x y, 0 ≤ P x y) (hP1 : ∀ x, ∑ y, P x y = 1) (hs : 0 < smin)
    (hV : ∀ x, V x = 0 ∨ smin ≤ V x) (hδ : 0 < δ)
    (hdrift : ∀ x, V x ≠ 0 → ∑ y, P x y * V y ≤ (1 - δ) * V x) (n : ℕ) {x : S}
    (hx : V x ≠ 0) :
    FosterLyapunov.hit P (fun y => V y = 0) n x ≤ (1 + log (V x / smin)) / δ := by
  have hg0 : ∀ y, 0 ≤ g V smin y := by
    intro y
    rw [g]
    split_ifs with hy
    · exact le_rfl
    · have := log_nonneg ((one_le_div hs).mpr ((hV y).resolve_left hy))
      linarith
  have h := FosterLyapunov.hit_le_of_drift (fun y => V y = 0) hP0 hg0 hδ
    (fun y hy => g_drift hP0 hP1 hs hV hdrift hy) n x
  simpa only [g, hx, ↓reduceIte] using h

end MultiplicativeDrift
