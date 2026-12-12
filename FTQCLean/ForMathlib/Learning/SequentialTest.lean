/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Learning.VilleInequality

/-!
# Anytime-valid sequential tests

In the game-tree model of `FTQCLean.ForMathlib.Learning.EXP3`, a null hypothesis is a policy `P`
generating the next symbol from the history.

* An **e-variable** for round `h` is `E h : K → ℝ` with `E ≥ 0` and `∑ₐ P h a E h a ≤ 1`.
  `eproc_le`: the running product `𝓔` of e-variables is a nonnegative supermartingale, so
  `P(∃ k ≤ n, 𝓔_k ≥ 1/α) ≤ α` for every horizon `n` (**safe testing**: rejecting the first time
  `𝓔 ≥ 1/α` controls the type-I error at level `α` under optional stopping and continuation).
* `lr`: the **likelihood ratio** `∏ Q/P` of an alternative policy `Q` against `P`; each factor is
  an e-variable, so `wald_type_one`: `P(∃ k ≤ n, Λ_k ≥ 1/α) ≤ α`, and symmetrically
  `wald_type_two`: `Q(∃ k ≤ n, Λ_k ≤ β) ≤ β`. These are Wald's error bounds for the
  sequential probability ratio test with thresholds `β < 1 < 1/α`.

## References
* A. Wald, *Sequential tests of statistical hypotheses*, Ann. Math. Statist. 16 (1945).
* G. Shafer, *Testing by betting*, J. R. Stat. Soc. A 184 (2021).
-/

open Finset Real Bandit Ville

namespace SequentialTest

variable {K : Type*} [Fintype K] {P Q : List K → K → ℝ}

/-- The running product of per-round e-variables. -/
def eproc (E : List K → K → ℝ) : List K → ℝ
  | [] => 1
  | a :: h => eproc E h * E h a

omit [Fintype K] in
theorem eproc_nonneg {E : List K → K → ℝ} (hE0 : ∀ h a, 0 ≤ E h a) : ∀ h, 0 ≤ eproc E h
  | [] => zero_le_one
  | a :: h => mul_nonneg (eproc_nonneg hE0 h) (hE0 h a)

open Classical in
/-- **Safe testing with e-processes**: under the null, the running product of e-variables ever
reaches `1/α` with probability at most `α`. -/
theorem eproc_le (hπ0 : ∀ h a, 0 ≤ P h a) (hπ1 : ∀ h, ∑ a, P h a = 1)
    {E : List K → K → ℝ} (hE0 : ∀ h a, 0 ≤ E h a) (hE1 : ∀ h, ∑ a, P h a * E h a ≤ 1)
    {α : ℝ} (hα : 0 < α) (n : ℕ) :
    ev P n (fun x => if Ever (fun y => 1 / α ≤ eproc E y) x then 1 else 0) [] ≤ α := by
  have hZ : ∀ h, ∑ a, P h a * eproc E (a :: h) ≤ eproc E h := fun h => by
    simp only [eproc]
    calc ∑ a, P h a * (eproc E h * E h a) = eproc E h * ∑ a, P h a * E h a := by
          rw [mul_sum]; exact sum_congr rfl fun a _ => by ring
      _ ≤ eproc E h * 1 := mul_le_mul_of_nonneg_left (hE1 h) (eproc_nonneg hE0 h)
      _ = eproc E h := mul_one _
  have := ville hπ0 hπ1 (eproc_nonneg hE0) hZ (by positivity : 0 < 1 / α)
    (Q := fun y => 1 / α ≤ eproc E y) (fun _ hy => hy) n
  simpa [eproc] using this

/-- The likelihood ratio `Λ = ∏ Q/P` of `Q` against `P` along a history. -/
noncomputable def lr (P Q : List K → K → ℝ) : List K → ℝ := eproc fun h a => Q h a / P h a

omit [Fintype K] in
theorem lr_cons (h : List K) (a : K) : lr P Q (a :: h) = lr P Q h * (Q h a / P h a) := rfl

omit [Fintype K] in
theorem lr_swap (hP : ∀ h a, 0 < P h a) (hQ : ∀ h a, 0 < Q h a) :
    ∀ h, lr Q P h = (lr P Q h)⁻¹
  | [] => by simp [lr, eproc]
  | a :: h => by
    rw [lr_cons, lr_cons, lr_swap hP hQ h, mul_inv, inv_div]

open Classical in
/-- **Wald's type-I bound**: under the null `P`, the likelihood ratio ever reaches `1/α` with
probability at most `α`. -/
theorem wald_type_one (hP : ∀ h a, 0 < P h a) (hπ1 : ∀ h, ∑ a, P h a = 1)
    (hQ0 : ∀ h a, 0 ≤ Q h a) (hQ1 : ∀ h, ∑ a, Q h a = 1) {α : ℝ} (hα : 0 < α) (n : ℕ) :
    ev P n (fun x => if Ever (fun y => 1 / α ≤ lr P Q y) x then 1 else 0) [] ≤ α := by
  refine eproc_le (fun h a => (hP h a).le) hπ1 (fun h a => div_nonneg (hQ0 h a) (hP h a).le)
    (fun h => le_of_eq ?_) hα n
  rw [← hQ1 h]
  exact sum_congr rfl fun a _ => by field_simp [(hP h a).ne']

open Classical in
/-- **Wald's type-II bound**: under the alternative `Q`, the likelihood ratio ever drops to
`β > 0` with probability at most `β`. -/
theorem wald_type_two (hP : ∀ h a, 0 < P h a) (hP1 : ∀ h, ∑ a, P h a = 1)
    (hQ : ∀ h a, 0 < Q h a) (hQ1 : ∀ h, ∑ a, Q h a = 1) {β : ℝ} (hβ : 0 < β) (n : ℕ) :
    ev Q n (fun x => if Ever (fun y => lr P Q y ≤ β) x then 1 else 0) [] ≤ β := by
  have hpos : ∀ y, 0 < lr P Q y := by
    intro y
    induction y with
    | nil => simp [lr, eproc]
    | cons a y ih => rw [lr_cons]; exact mul_pos ih (div_pos (hQ y a) (hP y a))
  have hiff : ∀ y, lr P Q y ≤ β ↔ 1 / β ≤ lr Q P y := fun y => by
    rw [lr_swap hP hQ, one_div, inv_le_inv₀ hβ (hpos y)]
  have h := wald_type_one (P := Q) (Q := P) hQ hQ1 (fun h a => (hP h a).le) hP1 hβ n
  refine le_of_eq_of_le ?_ h
  refine ev_congr n [] fun x _ => ?_
  rw [ever_congr x.length x le_rfl fun y _ => hiff y]

end SequentialTest
