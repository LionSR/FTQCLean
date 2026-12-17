/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp

/-!
# The Kaplan–Meier and Nelson–Aalen estimators

Survival data in discrete time: at step `s` there are `nₛ` subjects at risk, of which `dₛ`
die and `cₛ` are censored, so `nₛ₊₁ = nₛ - dₛ - cₛ`. The **Kaplan–Meier** (product-limit)
estimate of the survival function is `Ŝ(t) = ∏_{s<t} (1 - dₛ/nₛ)` and the **Nelson–Aalen**
estimate of the cumulative hazard is `Ĥ(t) = ∑_{s<t} dₛ/nₛ`.

* `KaplanMeier.km_no_censoring`: without censoring the product telescopes and Kaplan–Meier
  is the empirical survival function, `Ŝ(t) = n_t / n_0`.
* `KaplanMeier.km_le_exp_na`: `Ŝ(t) ≤ exp(-Ĥ(t))`, since `1 - x ≤ e^{-x}`.
* `KaplanMeier.km_anti`, `KaplanMeier.km_nonneg`, `KaplanMeier.km_le_one`: `Ŝ` is a
  nonincreasing function with values in `[0, 1]`.

## References

* E. L. Kaplan, P. Meier, *Nonparametric estimation from incomplete observations*,
  J. Amer. Statist. Assoc. 53 (1958), 457–481.
* W. Nelson, *Theory and applications of hazard plotting for censored failure data*,
  Technometrics 14 (1972), 945–966.
-/

open Finset Real

namespace KaplanMeier

/-- The Kaplan–Meier estimate. -/
noncomputable def km (n d : ℕ → ℝ) (t : ℕ) : ℝ := ∏ s ∈ range t, (1 - d s / n s)

/-- The Nelson–Aalen estimate. -/
noncomputable def na (n d : ℕ → ℝ) (t : ℕ) : ℝ := ∑ s ∈ range t, d s / n s

/-- A consistent table of survival data. -/
structure Valid (n d c : ℕ → ℝ) : Prop where
  pos : ∀ s, 0 < n s
  d_nonneg : ∀ s, 0 ≤ d s
  c_nonneg : ∀ s, 0 ≤ c s
  d_le : ∀ s, d s ≤ n s
  step : ∀ s, n (s + 1) = n s - d s - c s

theorem factor_mem {n d c : ℕ → ℝ} (h : Valid n d c) (s : ℕ) :
    0 ≤ 1 - d s / n s ∧ 1 - d s / n s ≤ 1 := by
  have hp := h.pos s
  constructor
  · rw [sub_nonneg, div_le_one hp]; exact h.d_le s
  · have := div_nonneg (h.d_nonneg s) hp.le; linarith

theorem km_nonneg {n d c : ℕ → ℝ} (h : Valid n d c) (t : ℕ) : 0 ≤ km n d t :=
  prod_nonneg fun s _ => (factor_mem h s).1

theorem km_le_one {n d c : ℕ → ℝ} (h : Valid n d c) (t : ℕ) : km n d t ≤ 1 :=
  prod_le_one₀ (fun s _ => (factor_mem h s).1) fun s _ => (factor_mem h s).2

theorem km_succ (n d : ℕ → ℝ) (t : ℕ) : km n d (t + 1) = km n d t * (1 - d t / n t) := by
  rw [km, km, prod_range_succ]

/-- **The Kaplan–Meier curve is nonincreasing.** -/
theorem km_anti {n d c : ℕ → ℝ} (h : Valid n d c) : Antitone (km n d) :=
  antitone_nat_of_succ_le fun t => by
    rw [km_succ]
    exact mul_le_of_le_one_right (km_nonneg h t) (factor_mem h t).2

/-- **Without censoring, Kaplan–Meier is the empirical survival function.** -/
theorem km_no_censoring {n d c : ℕ → ℝ} (h : Valid n d c) (hc : ∀ s, c s = 0) (t : ℕ) :
    km n d t = n t / n 0 := by
  induction t with
  | zero => simp [km, div_self (h.pos 0).ne']
  | succ t ih =>
    rw [km_succ, ih, h.step, hc, sub_zero]
    have := (h.pos t).ne'
    have := (h.pos 0).ne'
    field_simp

/-- **Kaplan–Meier is bounded by the Nelson–Aalen survival estimate.** -/
theorem km_le_exp_na {n d c : ℕ → ℝ} (h : Valid n d c) (t : ℕ) :
    km n d t ≤ exp (-na n d t) := by
  rw [na, ← sum_neg_distrib, exp_sum, km]
  refine prod_le_prod₀ (fun s _ => (factor_mem h s).1) fun s _ => ?_
  have := add_one_le_exp (-(d s / n s))
  linarith

end KaplanMeier
