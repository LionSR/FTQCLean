/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Learning.Lasso
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Convex.Function

/-!
# The Huber loss

The Huber loss with threshold `t ≥ 0` is quadratic near zero and linear in the tails:
`ρ_t(x) = x²/2` for `|x| ≤ t` and `t|x| - t²/2` otherwise.

* `Huber.huber_eq_env` (**Moreau envelope**): `ρ_t` is the Moreau envelope of `t|·|`,
  `ρ_t(x) = min_y ((x - y)²/2 + t|y|)`, attained at the soft-threshold `y = S_t(x)`
  (`Huber.huber_le_env`).
* `Huber.psi`: the *influence function* `ψ_t(x) = x - S_t(x)` is `x` clipped to `[-t, t]`
  (`Huber.psi_eq`).
* `Huber.subgrad` and `Huber.smooth_upper`: `ρ_t` is sandwiched between its tangent line and
  the tangent parabola: `ψ_t(x)(y-x) ≤ ρ_t(y) - ρ_t(x) ≤ ψ_t(x)(y-x) + (y-x)²/2`.
  Hence `ρ_t` is convex (`Huber.convexOn`) and differentiable with derivative `ψ_t`
  (`Huber.hasDerivAt`): a bounded-influence, `1`-smooth convex loss.
* `Huber.huber_le_sq`, `Huber.huber_le_abs`: `ρ_t(x) ≤ x²/2` and `ρ_t(x) ≤ t|x|`.

## References

* P. J. Huber, *Robust estimation of a location parameter*, Ann. Math. Statist. 35 (1964),
  73–101.
* J.-J. Moreau, *Proximité et dualité dans un espace hilbertien*, Bull. SMF 93 (1965).
-/

open Lasso Asymptotics Filter Topology

namespace Huber

/-- The Huber loss. -/
noncomputable def huber (t x : ℝ) : ℝ := if |x| ≤ t then x ^ 2 / 2 else t * |x| - t ^ 2 / 2

/-- The influence function `ψ_t(x) = x - S_t(x)`. -/
noncomputable def psi (t x : ℝ) : ℝ := x - soft t x

/-- `ψ_t` clips to `[-t, t]`. -/
theorem psi_eq {t : ℝ} (ht : 0 ≤ t) (x : ℝ) : psi t x = max (-t) (min t x) := by
  rw [psi]
  rcases lt_or_ge t x with h | h
  · rw [soft_of_gt h, min_eq_left h.le, max_eq_right (by linarith)]; ring
  rcases lt_or_ge x (-t) with h' | h'
  · rw [soft_of_lt ht h', min_eq_right h, max_eq_left (by linarith)]; ring
  · rw [soft_of_abs_le (abs_le.2 ⟨h', h⟩), min_eq_right h, max_eq_right h']; ring

theorem abs_psi_le {t : ℝ} (ht : 0 ≤ t) (x : ℝ) : |psi t x| ≤ t := by
  rw [psi_eq ht, abs_le]
  constructor
  · exact le_max_left _ _
  · exact max_le (by linarith) (min_le_left _ _)

theorem psi_mul_soft {t : ℝ} (ht : 0 ≤ t) (x : ℝ) : psi t x * soft t x = t * |soft t x| := by
  rw [psi]
  rcases lt_or_ge t x with h | h
  · rw [soft_of_gt h, abs_of_pos (by linarith)]; ring
  rcases lt_or_ge x (-t) with h' | h'
  · rw [soft_of_lt ht h', abs_of_neg (by linarith)]; ring
  · rw [soft_of_abs_le (abs_le.2 ⟨h', h⟩)]; simp

/-- **The Huber loss is the Moreau envelope of `t|·|`**, attained at the soft threshold. -/
theorem huber_eq_env {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    huber t x = (x - soft t x) ^ 2 / 2 + t * |soft t x| := by
  rw [huber]
  rcases lt_or_ge t x with h | h
  · have hn : ¬ |x| ≤ t := by rw [abs_of_pos (by linarith)]; linarith
    simp only [hn, ↓reduceIte]
    rw [soft_of_gt h, abs_of_pos (by linarith), abs_of_pos (by linarith)]
    ring
  rcases lt_or_ge x (-t) with h' | h'
  · have hn : ¬ |x| ≤ t := by rw [abs_of_neg (by linarith)]; linarith
    simp only [hn, ↓reduceIte]
    rw [soft_of_lt ht h', abs_of_neg (by linarith), abs_of_neg (by linarith)]
    ring
  · simp only [abs_le.2 ⟨h', h⟩, ↓reduceIte, soft_of_abs_le (abs_le.2 ⟨h', h⟩)]
    simp

theorem huber_eq_psi {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    huber t x = psi t x ^ 2 / 2 + psi t x * soft t x := by
  rw [huber_eq_env ht, psi_mul_soft ht, psi]

/-- **The envelope inequality**: `ρ_t(x) ≤ (x - y)²/2 + t|y|` for every `y`. -/
theorem huber_le_env {t : ℝ} (ht : 0 ≤ t) (x y : ℝ) : huber t x ≤ (x - y) ^ 2 / 2 + t * |y| := by
  have := soft_isMin ht x y
  rw [huber_eq_env ht]
  nlinarith [sq_nonneg (y - soft t x), sq_nonneg (x - soft t x), sq_nonneg (x - y)]

theorem huber_le_sq {t : ℝ} (ht : 0 ≤ t) (x : ℝ) : huber t x ≤ x ^ 2 / 2 := by
  simpa using huber_le_env ht x 0

theorem huber_le_abs {t : ℝ} (ht : 0 ≤ t) (x : ℝ) : huber t x ≤ t * |x| := by
  simpa using huber_le_env ht x x

theorem huber_nonneg {t : ℝ} (ht : 0 ≤ t) (x : ℝ) : 0 ≤ huber t x := by
  rw [huber_eq_env ht]
  have := abs_nonneg (soft t x)
  positivity

/-- **The subgradient inequality**: `ρ_t(y) ≥ ρ_t(x) + ψ_t(x) (y - x)`. -/
theorem subgrad {t : ℝ} (ht : 0 ≤ t) (x y : ℝ) :
    huber t x + psi t x * (y - x) ≤ huber t y := by
  set c := psi t x
  set s := soft t x
  set z := soft t y
  have hx : x = c + s := by simp only [c, s, psi]; ring
  have hc : |c| ≤ t := abs_psi_le ht x
  have hcs : c * s = t * |s| := psi_mul_soft ht x
  have hcz : c * z ≤ t * |z| :=
    (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right hc (abs_nonneg z))
  rw [huber_eq_psi ht x, huber_eq_env ht y]
  change c ^ 2 / 2 + c * s + c * (y - x) ≤ (y - z) ^ 2 / 2 + t * |z|
  rw [hx]
  nlinarith [sq_nonneg (y - z - c)]

/-- **`1`-smoothness**: `ρ_t(y) ≤ ρ_t(x) + ψ_t(x) (y - x) + (y - x)²/2`. -/
theorem smooth_upper {t : ℝ} (ht : 0 ≤ t) (x y : ℝ) :
    huber t y ≤ huber t x + psi t x * (y - x) + (y - x) ^ 2 / 2 := by
  have h := huber_le_env ht y (soft t x)
  rw [huber_eq_env ht x]
  have : psi t x = x - soft t x := rfl
  rw [this]
  nlinarith [h]

/-- **The Huber loss is convex.** -/
theorem convexOn {t : ℝ} (ht : 0 ≤ t) : ConvexOn ℝ Set.univ (huber t) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  have h1 := subgrad ht (a • x + b • y) x
  have h2 := subgrad ht (a • x + b • y) y
  simp only [smul_eq_mul] at *
  have hb' : b = 1 - a := by linarith
  subst hb'
  nlinarith [mul_le_mul_of_nonneg_left h1 ha, mul_le_mul_of_nonneg_left h2 hb]

/-- **The Huber loss is differentiable with derivative the influence function.** -/
theorem hasDerivAt {t : ℝ} (ht : 0 ≤ t) (x : ℝ) : HasDerivAt (huber t) (psi t x) x := by
  rw [hasDerivAt_iff_isLittleO]
  refine IsBigO.trans_isLittleO (g := fun y => ‖y - x‖ ^ 2) ?_ (isLittleO_pow_sub_sub x one_lt_two)
  refine IsBigO.of_bound 1 (Eventually.of_forall fun y => ?_)
  have h1 := subgrad ht x y
  have h2 := smooth_upper ht x y
  rw [Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul, one_mul, abs_le]
  rw [Real.norm_eq_abs, sq_abs, abs_of_nonneg (sq_nonneg _)]
  constructor <;> nlinarith [sq_nonneg (y - x)]

end Huber
