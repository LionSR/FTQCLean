/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# The prophet inequality

Independent random variables `X₁, …, Xₙ` with finitely supported distributions
(`Prophet.Dist`) are revealed one at a time; a gambler must accept or reject each value
immediately. A **prophet** who sees everything in advance gets `E[max Xᵢ]`.

The expectations over the product distribution are computed by recursion on the list of
distributions (this is where independence enters):

* `Prophet.alg τ Ds`: expected reward of the **single-threshold rule** "accept the first value
  `≥ τ`";
* `Prophet.emax Ds c = E[max(c, X₁, …, Xₙ)]`.

With `q = Pr[X ≥ τ]`, `e = E[(X - τ)⁺]`, `P = ∏ (1 - qᵢ)` (probability that nothing is
accepted) and `E = ∑ eᵢ`:

* `Prophet.alg_ge`: `alg ≥ τ (1 - P) + P · E`;
* `Prophet.emax_le`: `E[max(c, X₁, …)] ≤ max(c, τ) + E`.

**Theorem** (`Prophet.prophet_inequality`; Krengel–Sucheston 1977, Samuel-Cahn 1984; this
threshold is due to Kleinberg–Weinberg 2012). For the threshold `τ = E[max Xᵢ] / 2`, the
gambler earns at least half of what the prophet earns.

## References

* U. Krengel, L. Sucheston, *Semiamarts and finite values*, Bull. AMS 83 (1977).
* E. Samuel-Cahn, *Comparison of threshold stop rules and maximum for independent nonnegative
  random variables*, Ann. Probab. 12 (1984).
* R. Kleinberg, S. M. Weinberg, *Matroid prophet inequalities*, STOC 2012.
-/

open Finset

namespace Prophet

/-- A finitely supported probability distribution on `ℝ`. -/
structure Dist where
  /-- Size of the support. -/
  k : ℕ
  /-- Probabilities. -/
  w : Fin k → ℝ
  /-- Values. -/
  x : Fin k → ℝ
  w_nonneg : ∀ i, 0 ≤ w i
  w_sum : ∑ i, w i = 1

/-- `Pr[X ≥ τ]`. -/
noncomputable def q (τ : ℝ) (D : Dist) : ℝ := ∑ i, D.w i * if τ ≤ D.x i then 1 else 0

/-- `E[(X - τ)⁺]`. -/
noncomputable def e (τ : ℝ) (D : Dist) : ℝ := ∑ i, D.w i * max (D.x i - τ) 0

/-- Expected reward of the threshold rule "accept the first value `≥ τ`". -/
noncomputable def alg (τ : ℝ) : List Dist → ℝ
  | [] => 0
  | D :: Ds => ∑ i, D.w i * if τ ≤ D.x i then D.x i else alg τ Ds

/-- `E[max(c, X₁, …, Xₙ)]` for independent `Xᵢ ∼ Dᵢ`. -/
noncomputable def emax : List Dist → ℝ → ℝ
  | [], c => c
  | D :: Ds, c => ∑ i, D.w i * emax Ds (max c (D.x i))

/-- Probability that the threshold rule accepts nothing. -/
noncomputable def P (τ : ℝ) : List Dist → ℝ
  | [] => 1
  | D :: Ds => (1 - q τ D) * P τ Ds

/-- `∑ᵢ E[(Xᵢ - τ)⁺]`. -/
noncomputable def E (τ : ℝ) : List Dist → ℝ
  | [] => 0
  | D :: Ds => e τ D + E τ Ds

theorem q_nonneg (τ : ℝ) (D : Dist) : 0 ≤ q τ D :=
  sum_nonneg fun i _ => mul_nonneg (D.w_nonneg i) (by split_ifs <;> norm_num)

theorem q_le_one (τ : ℝ) (D : Dist) : q τ D ≤ 1 := by
  calc q τ D ≤ ∑ i, D.w i * 1 :=
        sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (by split_ifs <;> norm_num) (D.w_nonneg i)
    _ = 1 := by simp only [mul_one, D.w_sum]

theorem e_nonneg (τ : ℝ) (D : Dist) : 0 ≤ e τ D :=
  sum_nonneg fun i _ => mul_nonneg (D.w_nonneg i) (le_max_right _ _)

theorem P_mem (τ : ℝ) : ∀ Ds : List Dist, 0 ≤ P τ Ds ∧ P τ Ds ≤ 1
  | [] => by simp [P]
  | D :: Ds => by
    obtain ⟨h0, h1⟩ := P_mem τ Ds
    have := q_nonneg τ D
    have := q_le_one τ D
    simp only [P]
    constructor <;> nlinarith

theorem E_nonneg (τ : ℝ) : ∀ Ds : List Dist, 0 ≤ E τ Ds
  | [] => le_refl _
  | D :: Ds => add_nonneg (e_nonneg τ D) (E_nonneg τ Ds)

/-- First-step decomposition of the threshold rule. -/
theorem alg_cons (τ : ℝ) (D : Dist) (Ds : List Dist) :
    alg τ (D :: Ds) = τ * q τ D + e τ D + (1 - q τ D) * alg τ Ds := by
  have h : ∀ i, D.w i * (if τ ≤ D.x i then D.x i else alg τ Ds) =
      τ * (D.w i * if τ ≤ D.x i then 1 else 0) + D.w i * max (D.x i - τ) 0 +
        (alg τ Ds * D.w i - alg τ Ds * (D.w i * if τ ≤ D.x i then 1 else 0)) := by
    intro i
    by_cases hi : τ ≤ D.x i
    · simp only [hi, ↓reduceIte, max_eq_left (sub_nonneg.mpr hi)]; ring
    · push Not at hi
      simp only [show ¬ τ ≤ D.x i from not_le.mpr hi, ↓reduceIte,
        max_eq_right (sub_nonpos.mpr hi.le)]
      ring
  simp only [alg, h, sum_add_distrib, sum_sub_distrib, ← mul_sum, D.w_sum]
  unfold q e
  ring

/-- **Threshold rule lower bound**: `alg ≥ τ (1 - P) + P · E`. -/
theorem alg_ge (τ : ℝ) : ∀ Ds : List Dist, τ * (1 - P τ Ds) + P τ Ds * E τ Ds ≤ alg τ Ds
  | [] => by simp [alg, P, E]
  | D :: Ds => by
    rw [alg_cons]
    have ih := alg_ge τ Ds
    have hq0 := q_nonneg τ D
    have hq1 := q_le_one τ D
    obtain ⟨hP0, hP1⟩ := P_mem τ Ds
    have he := e_nonneg τ D
    have h1 := mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hq1)
    have h2 : 0 ≤ e τ D * (1 - (1 - q τ D) * P τ Ds) := by
      refine mul_nonneg he (sub_nonneg.mpr ?_)
      calc (1 - q τ D) * P τ Ds ≤ 1 * 1 :=
            mul_le_mul (by linarith) hP1 hP0 zero_le_one
        _ = 1 := one_mul 1
    simp only [P, E]
    linarith

theorem max_max_le (c x τ : ℝ) : max (max c x) τ ≤ max c τ + max (x - τ) 0 := by
  have h1 := le_max_left c τ
  have h2 := le_max_right c τ
  have h3 := le_max_left (x - τ) 0
  have h4 := le_max_right (x - τ) 0
  refine max_le (max_le ?_ ?_) ?_ <;> linarith

/-- **Prophet upper bound**: `E[max(c, X₁, …)] ≤ max(c, τ) + ∑ E[(Xᵢ - τ)⁺]`. -/
theorem emax_le (τ : ℝ) : ∀ (Ds : List Dist) (c : ℝ), emax Ds c ≤ max c τ + E τ Ds
  | [], c => by simp only [emax, E, add_zero]; exact le_max_left c τ
  | D :: Ds, c => by
    simp only [emax, E]
    calc ∑ i, D.w i * emax Ds (max c (D.x i))
        ≤ ∑ i, D.w i * (max c τ + max (D.x i - τ) 0 + E τ Ds) := by
          refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (D.w_nonneg i)
          have := emax_le τ Ds (max c (D.x i))
          have := max_max_le c (D.x i) τ
          linarith
      _ = max c τ + (e τ D + E τ Ds) := by
          simp only [mul_add, sum_add_distrib, ← sum_mul, D.w_sum, one_mul]
          unfold e; ring

theorem le_emax : ∀ (Ds : List Dist) (c : ℝ), c ≤ emax Ds c
  | [], c => le_refl c
  | D :: Ds, c => by
    simp only [emax]
    calc c = ∑ i, D.w i * c := by rw [← sum_mul, D.w_sum, one_mul]
      _ ≤ ∑ i, D.w i * emax Ds (max c (D.x i)) :=
          sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
            ((le_max_left _ _).trans (le_emax Ds _)) (D.w_nonneg i)

/-- **Prophet inequality**: with threshold `τ = E[max Xᵢ] / 2` (for nonnegative `Xᵢ`, the prophet
earns `emax Ds 0 = E[max Xᵢ]`), the threshold rule earns at least `E[max Xᵢ] / 2`. -/
theorem prophet_inequality (Ds : List Dist) :
    emax Ds 0 / 2 ≤ alg (emax Ds 0 / 2) Ds := by
  set M := emax Ds 0
  set τ := M / 2
  have hM : 0 ≤ M := le_emax Ds 0
  have hτ : 0 ≤ τ := by positivity
  have h1 := alg_ge τ Ds
  have h2 := emax_le τ Ds 0
  rw [max_eq_right hτ] at h2
  obtain ⟨hP0, -⟩ := P_mem τ Ds
  have h3 : P τ Ds * (M - τ) ≤ P τ Ds * E τ Ds :=
    mul_le_mul_of_nonneg_left (by linarith) hP0
  have h4 : τ * (1 - P τ Ds) + P τ Ds * (M - τ) = M / 2 := by
    simp only [τ]; ring
  have hτM : τ = M / 2 := rfl
  linarith

end Prophet
