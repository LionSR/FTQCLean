/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Variance reduction for Monte Carlo: importance sampling and control variates

On a finite sample space `Ω` with target distribution `p`, we estimate `𝔼_p f`.

**Importance sampling.** Sampling from a proposal `q > 0` and returning `w = f p / q`:

* `VarRed.is_mean`: `𝔼_q w = 𝔼_p f` (unbiasedness).
* `VarRed.is_second_ge`: `𝔼_q w² ≥ (𝔼_p |f|)²` for every proposal.
* `VarRed.is_second_opt` (**optimal proposal**): `q* ∝ |f| p` attains the bound; if `f ≥ 0`
  the estimator then has zero variance (`VarRed.is_var_opt`).

**Control variates.** For a control `g` with known mean, the estimator `f - c (g - 𝔼 g)`:

* `VarRed.cv_var`: `Var(f - c (g - 𝔼 g)) = Var f - 2 c Cov(f, g) + c² Var g`.
* `VarRed.cv_opt`: at `c* = Cov(f, g) / Var g` the variance is
  `Var f - Cov(f, g)² / Var g`, the minimum over all `c` (`VarRed.cv_le`).

## References

* A. B. Owen, *Monte Carlo theory, methods and examples* (2013), Ch. 8–9.
* H. Kahn, A. W. Marshall, *Methods of reducing sample size in Monte Carlo computations*,
  J. Oper. Res. Soc. Am. 1 (1953), 263–278.
-/

open Finset

namespace VarRed

variable {Ω : Type*} [Fintype Ω]

/-- Expectation under `p`. -/
def E (p f : Ω → ℝ) : ℝ := ∑ ω, p ω * f ω

/-- The importance weight estimator. -/
noncomputable def w (p q f : Ω → ℝ) (ω : Ω) : ℝ := f ω * p ω / q ω

/-- **Unbiasedness of importance sampling.** -/
theorem is_mean {p q : Ω → ℝ} (hq : ∀ ω, 0 < q ω) (f : Ω → ℝ) : E q (w p q f) = E p f := by
  refine sum_congr rfl fun ω _ => ?_
  have := (hq ω).ne'
  simp only [w]
  field_simp

/-- The second moment of the importance weight. -/
theorem is_second {p q : Ω → ℝ} (hq : ∀ ω, 0 < q ω) (f : Ω → ℝ) :
    E q (fun ω => w p q f ω ^ 2) = ∑ ω, (|f ω| * p ω) ^ 2 / q ω := by
  refine sum_congr rfl fun ω _ => ?_
  have := (hq ω).ne'
  simp only [w, mul_pow, sq_abs]
  field_simp

/-- **No proposal beats `(𝔼_p |f|)²`.** -/
theorem is_second_ge {p q : Ω → ℝ} (hq : ∀ ω, 0 < q ω)
    (hq1 : ∑ ω, q ω = 1) (f : Ω → ℝ) :
    E p (fun ω => |f ω|) ^ 2 ≤ E q (fun ω => w p q f ω ^ 2) := by
  rw [is_second hq]
  have := sq_sum_div_le_sum_sq_div univ (fun ω => |f ω| * p ω) (fun ω _ => hq ω)
  rw [hq1, div_one] at this
  convert this using 2
  exact sum_congr rfl fun ω _ => mul_comm _ _

/-- The optimal proposal `q* ∝ |f| p`. -/
noncomputable def qopt (p f : Ω → ℝ) (ω : Ω) : ℝ := |f ω| * p ω / E p (fun ω => |f ω|)

theorem sum_qopt {p f : Ω → ℝ} (hZ : 0 < E p (fun ω => |f ω|)) : ∑ ω, qopt p f ω = 1 := by
  simp only [qopt, ← sum_div]
  rw [div_eq_one_iff_eq hZ.ne']
  exact sum_congr rfl fun ω _ => mul_comm _ _

/-- **The optimal proposal attains the bound.** -/
theorem is_second_opt {p f : Ω → ℝ} (hpos : ∀ ω, 0 < qopt p f ω)
    (hZ : 0 < E p (fun ω => |f ω|)) :
    E (qopt p f) (fun ω => w p (qopt p f) f ω ^ 2) = E p (fun ω => |f ω|) ^ 2 := by
  rw [is_second hpos]
  have e : ∀ ω, (|f ω| * p ω) ^ 2 / qopt p f ω = |f ω| * p ω * E p (fun ω => |f ω|) := by
    intro ω
    have h1 := (hpos ω).ne'
    simp only [qopt] at h1 ⊢
    have h2 : |f ω| * p ω ≠ 0 := by
      intro h; apply h1; rw [h, zero_div]
    field_simp
  rw [sum_congr rfl fun ω _ => e ω, ← sum_mul, sq]
  congr 1
  exact sum_congr rfl fun ω _ => mul_comm _ _

/-- The variance of the importance sampling estimator. -/
def Var (q g : Ω → ℝ) : ℝ := ∑ ω, q ω * (g ω - E q g) ^ 2

theorem var_eq {q : Ω → ℝ} (hq1 : ∑ ω, q ω = 1) (g : Ω → ℝ) :
    Var q g = E q (fun ω => g ω ^ 2) - E q g ^ 2 := by
  have e : ∀ ω, q ω * (g ω - E q g) ^ 2 =
      q ω * g ω ^ 2 - 2 * E q g * (q ω * g ω) + E q g ^ 2 * q ω := fun ω => by ring
  simp only [Var, e, sum_add_distrib, sum_sub_distrib, ← mul_sum, hq1]
  unfold E
  ring

/-- **Zero variance** for nonnegative integrands under the optimal proposal. -/
theorem is_var_opt {p f : Ω → ℝ} (hf : ∀ ω, 0 ≤ f ω) (hpos : ∀ ω, 0 < qopt p f ω)
    (hZ : 0 < E p (fun ω => |f ω|)) :
    Var (qopt p f) (w p (qopt p f) f) = 0 := by
  rw [var_eq (sum_qopt hZ), is_second_opt hpos hZ, is_mean hpos]
  have : (fun ω => |f ω|) = f := funext fun ω => abs_of_nonneg (hf ω)
  rw [this, sub_self]

/-- The covariance. -/
def Cov (p f g : Ω → ℝ) : ℝ := ∑ ω, p ω * (f ω - E p f) * (g ω - E p g)

theorem E_cv {p : Ω → ℝ} (hp1 : ∑ ω, p ω = 1) (f g : Ω → ℝ) (c : ℝ) :
    E p (fun ω => f ω - c * (g ω - E p g)) = E p f := by
  have e : ∀ ω, p ω * (f ω - c * (g ω - E p g)) = p ω * f ω - c * (p ω * g ω) +
      c * E p g * p ω := fun ω => by ring
  change ∑ ω, p ω * (f ω - c * (g ω - E p g)) = E p f
  rw [sum_congr rfl fun ω _ => e ω]
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, hp1]
  unfold E
  ring

/-- **Variance of a control-variate estimator.** -/
theorem cv_var {p : Ω → ℝ} (hp1 : ∑ ω, p ω = 1) (f g : Ω → ℝ) (c : ℝ) :
    Var p (fun ω => f ω - c * (g ω - E p g)) = Var p f - 2 * c * Cov p f g + c ^ 2 * Var p g := by
  simp only [Var, E_cv hp1, Cov, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun ω _ => by ring

/-- **The optimal control coefficient.** -/
theorem cv_opt {p : Ω → ℝ} (hp1 : ∑ ω, p ω = 1) (f g : Ω → ℝ) (hg : 0 < Var p g) :
    Var p (fun ω => f ω - Cov p f g / Var p g * (g ω - E p g)) =
      Var p f - Cov p f g ^ 2 / Var p g := by
  rw [cv_var hp1]
  field_simp
  ring

theorem cv_le {p : Ω → ℝ} (hp1 : ∑ ω, p ω = 1) (f g : Ω → ℝ) (hg : 0 < Var p g) (c : ℝ) :
    Var p (fun ω => f ω - Cov p f g / Var p g * (g ω - E p g)) ≤
      Var p (fun ω => f ω - c * (g ω - E p g)) := by
  rw [cv_opt hp1 f g hg, cv_var hp1]
  have : 0 ≤ (c * Var p g - Cov p f g) ^ 2 / Var p g := by positivity
  have e : (c * Var p g - Cov p f g) ^ 2 / Var p g =
      c ^ 2 * Var p g - 2 * c * Cov p f g + Cov p f g ^ 2 / Var p g := by
    field_simp; ring
  linarith

end VarRed
