/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Learning.EstimationBounds
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# The Cramér–Rao bound (finite sample spaces)

A statistical model is a family `t ↦ p_t` of distributions on a finite set `Ω` with
`p_θ > 0`, differentiable at `θ` with derivative `p'`. Its **Fisher information** is
`I(θ) = ∑_ω p'(ω)² / p_θ(ω) = 𝔼[(∂ log p)²]`.

* `CramerRao.sum_deriv_eq_zero`: the score has mean zero, `∑ p' = 0`.
* `CramerRao.hasDerivAt_E`: `t ↦ 𝔼_t T` has derivative `∑ T p'`.
* `CramerRao.cramer_rao` (**Cramér–Rao**): `(d/dθ 𝔼_θ T)² ≤ Var_θ(T) · I(θ)`; for an
  estimator unbiased for `g(t)`, `Var_θ(T) ≥ g'(θ)² / I(θ)` (`CramerRao.cramer_rao_unbiased`).
* `CramerRao.bernoulli_fisher`, `CramerRao.bernoulli_efficient`: for a Bernoulli`(θ)`
  observation `I(θ) = 1/(θ(1-θ))`, and the observation itself is an *efficient* unbiased
  estimator: its variance `θ(1-θ)` attains the bound.

## References

* H. Cramér, *Mathematical Methods of Statistics*, Princeton (1946), §32.3.
* C. R. Rao, *Information and the accuracy attainable in the estimation of statistical
  parameters*, Bull. Calcutta Math. Soc. 37 (1945), 81–91.
-/

open Finset EstimationBounds

namespace CramerRao

variable {Ω : Type*} [Fintype Ω]

/-- The Fisher information `∑ p'² / p`. -/
noncomputable def fisher (p p' : Ω → ℝ) : ℝ := ∑ ω, p' ω ^ 2 / p ω

/-- **The score has mean zero.** -/
theorem sum_deriv_eq_zero {P : ℝ → Ω → ℝ} {p' : Ω → ℝ} {θ : ℝ}
    (hd : ∀ ω, HasDerivAt (fun t => P t ω) (p' ω) θ) (h1 : ∀ t, ∑ ω, P t ω = 1) :
    ∑ ω, p' ω = 0 := by
  have h : HasDerivAt (fun t => ∑ ω, P t ω) (∑ ω, p' ω) θ :=
    HasDerivAt.fun_sum (u := univ) fun ω _ => hd ω
  have hc : (fun t => ∑ ω, P t ω) = fun _ => (1 : ℝ) := funext h1
  rw [hc] at h
  exact h.unique (hasDerivAt_const θ 1)

/-- The derivative of an expectation. -/
theorem hasDerivAt_E {P : ℝ → Ω → ℝ} {p' : Ω → ℝ} {θ : ℝ}
    (hd : ∀ ω, HasDerivAt (fun t => P t ω) (p' ω) θ) (T : Ω → ℝ) :
    HasDerivAt (fun t => E (P t) T) (∑ ω, p' ω * T ω) θ :=
  HasDerivAt.fun_sum (u := univ) fun ω _ => (hd ω).mul_const (T ω)

/-- **The Cramér–Rao inequality** in terms of the score: if `∑ p' = 0` then
`(∑ T p')² ≤ Var_p T · I`. -/
theorem cramer_rao_core {p p' : Ω → ℝ} (hp : ∀ ω, 0 < p ω) (hs : ∑ ω, p' ω = 0)
    (T : Ω → ℝ) : (∑ ω, p' ω * T ω) ^ 2 ≤ Var p T * fisher p p' := by
  set m := E p T
  have key : ∑ ω, p' ω * T ω = ∑ ω, p' ω * (T ω - m) := by
    have : ∑ ω, p' ω * (T ω - m) = ∑ ω, p' ω * T ω - (∑ ω, p' ω) * m := by
      rw [sum_mul, ← sum_sub_distrib]; exact sum_congr rfl fun ω _ => by ring
    rw [this, hs, zero_mul, sub_zero]
  rw [key, Var, fisher]
  refine sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun ω _ => mul_nonneg (hp ω).le (sq_nonneg _))
    (fun ω _ => div_nonneg (sq_nonneg _) (hp ω).le) fun ω _ => le_of_eq ?_
  have := (hp ω).ne'
  field_simp
  rfl

/-- **Cramér–Rao.** -/
theorem cramer_rao {P : ℝ → Ω → ℝ} {p' : Ω → ℝ} {θ : ℝ} (hp : ∀ ω, 0 < P θ ω)
    (hd : ∀ ω, HasDerivAt (fun t => P t ω) (p' ω) θ) (h1 : ∀ t, ∑ ω, P t ω = 1) (T : Ω → ℝ)
    {d : ℝ} (hT : HasDerivAt (fun t => E (P t) T) d θ) :
    d ^ 2 ≤ Var (P θ) T * fisher (P θ) p' := by
  rw [hT.unique (hasDerivAt_E hd T)]
  exact cramer_rao_core hp (sum_deriv_eq_zero hd h1) T

/-- **Cramér–Rao for unbiased estimators**: if `𝔼_t T = g(t)` near `θ`, then
`Var_θ(T) ≥ g'(θ)² / I(θ)`. -/
theorem cramer_rao_unbiased {P : ℝ → Ω → ℝ} {p' : Ω → ℝ} {θ : ℝ} (hp : ∀ ω, 0 < P θ ω)
    (hd : ∀ ω, HasDerivAt (fun t => P t ω) (p' ω) θ) (h1 : ∀ t, ∑ ω, P t ω = 1) {T : Ω → ℝ}
    {g : ℝ → ℝ} {g' : ℝ} (hunb : ∀ t, E (P t) T = g t) (hg : HasDerivAt g g' θ)
    (hI : 0 < fisher (P θ) p') : g' ^ 2 / fisher (P θ) p' ≤ Var (P θ) T := by
  rw [div_le_iff₀ hI]
  have hc : (fun t => E (P t) T) = g := funext hunb
  exact cramer_rao hp hd h1 T (hc ▸ hg)

/-! ### The Bernoulli model -/

/-- The Bernoulli family. -/
def bern (t : ℝ) : Bool → ℝ := fun b => if b then t else 1 - t

/-- Its derivative. -/
def bern' : Bool → ℝ := fun b => if b then 1 else -1

/-- The observation itself, as a statistic. -/
def obs : Bool → ℝ := fun b => if b then 1 else 0

theorem hasDerivAt_bern (θ : ℝ) (b : Bool) : HasDerivAt (fun t => bern t b) (bern' b) θ := by
  cases b
  · simpa [bern, bern'] using (hasDerivAt_id θ).const_sub 1
  · simpa [bern, bern'] using hasDerivAt_id' θ

theorem sum_bern (t : ℝ) : ∑ b, bern t b = 1 := by simp [bern]

/-- **The Fisher information of a Bernoulli observation.** -/
theorem bernoulli_fisher {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) :
    fisher (bern θ) bern' = 1 / (θ * (1 - θ)) := by
  have : 1 - θ ≠ 0 := by linarith
  simp only [fisher, Fintype.univ_bool, bern, bern']
  rw [sum_pair (by decide)]
  simp only [Bool.false_eq_true, ↓reduceIte]
  field_simp
  ring

theorem E_obs (t : ℝ) : E (bern t) obs = t := by simp [E, bern, obs]

theorem var_obs (θ : ℝ) : Var (bern θ) obs = θ * (1 - θ) := by
  simp only [Var, E_obs, Fintype.univ_bool, bern, obs]
  rw [sum_pair (by decide)]
  simp only [Bool.false_eq_true, ↓reduceIte]
  ring

/-- **The Bernoulli observation is efficient**: it attains the Cramér–Rao bound. -/
theorem bernoulli_efficient {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) :
    Var (bern θ) obs = 1 ^ 2 / fisher (bern θ) bern' := by
  rw [var_obs, bernoulli_fisher h0 h1]
  field_simp

end CramerRao
