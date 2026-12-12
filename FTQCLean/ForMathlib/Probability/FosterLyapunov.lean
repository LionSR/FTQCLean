/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Foster–Lyapunov drift and expected hitting times

Let `P` be a stochastic matrix on a finite state space `S` and `F ⊆ S` a target set. The
**truncated expected hitting time** `hit n x = E_x[min(τ_F, n)]` satisfies
`hit 0 = 0`, `hit (n+1) x = 0` on `F` and `1 + ∑_y P x y · hit n y` off `F`.

* `hit_mono`, `hit_nonneg`: `hit n` increases in `n` and is nonnegative;
* `hit_le_of_drift` (**Foster's criterion, additive drift**): if `V ≥ 0` and
  `∑_y P x y V y ≤ V x - ε` for `x ∉ F`, then `hit n x ≤ V x / ε` for all `n`. Letting `n → ∞`,
  `E_x[τ_F] ≤ V(x)/ε`, so `F` is reached in finite expected time (positive recurrence);
* `hit_le_of_drift_one`: the special case `ε = 1`: a Lyapunov function with unit drift
  dominates the expected hitting time;
* `expect_le_of_drift`: the expected-value form, `E[V(X_{n+1})] ≤ E[V(X_n)] - ε` while the
  chain stays off `F`.

## References

* F. G. Foster, *On the stochastic matrices associated with certain queuing processes*,
  Ann. Math. Statist. 24 (1953).
* S. Meyn, R. Tweedie, *Markov Chains and Stochastic Stability*, Ch. 11.
* J. He, X. Yao, *Drift analysis and average time complexity of evolutionary algorithms*,
  Artif. Intell. 127 (2001).
-/

open Finset

namespace FosterLyapunov

variable {S : Type*} [Fintype S] (P : S → S → ℝ) (F : S → Prop) [DecidablePred F]

/-- Truncated expected hitting time `E_x[min(τ_F, n)]`. -/
noncomputable def hit : ℕ → S → ℝ
  | 0, _ => 0
  | n + 1, x => if F x then 0 else 1 + ∑ y, P x y * hit n y

variable {P}

theorem hit_nonneg (hP0 : ∀ x y, 0 ≤ P x y) (n : ℕ) (x : S) : 0 ≤ hit P F n x := by
  induction n generalizing x with
  | zero => simp [hit]
  | succ n ih =>
    simp only [hit]
    split_ifs
    · exact le_rfl
    · exact add_nonneg zero_le_one (sum_nonneg fun y _ => mul_nonneg (hP0 x y) (ih y))

theorem hit_mono (hP0 : ∀ x y, 0 ≤ P x y) (n : ℕ) (x : S) : hit P F n x ≤ hit P F (n + 1) x := by
  induction n generalizing x with
  | zero => simpa [hit] using hit_nonneg F hP0 1 x
  | succ n ih =>
    rw [hit, hit]
    split_ifs
    · exact le_rfl
    · exact add_le_add_right (sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (ih y) (hP0 x y)) _

/-- **Foster's criterion**: additive drift `ε` bounds the expected hitting time by `V / ε`. -/
theorem hit_le_of_drift (hP0 : ∀ x y, 0 ≤ P x y) {V : S → ℝ} (hV : ∀ x, 0 ≤ V x) {ε : ℝ}
    (hε : 0 < ε) (hdrift : ∀ x, ¬ F x → ∑ y, P x y * V y ≤ V x - ε) (n : ℕ) (x : S) :
    hit P F n x ≤ V x / ε := by
  induction n generalizing x with
  | zero => simp only [hit]; exact div_nonneg (hV x) hε.le
  | succ n ih =>
    simp only [hit]
    split_ifs with hx
    · exact div_nonneg (hV x) hε.le
    · have h1 : ∑ y, P x y * hit P F n y ≤ ∑ y, P x y * (V y / ε) :=
        sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (ih y) (hP0 x y)
      have h2 : ∑ y, P x y * (V y / ε) = (∑ y, P x y * V y) / ε := by
        rw [div_eq_mul_inv, sum_mul]; exact sum_congr rfl fun y _ => by ring
      have h3 : (∑ y, P x y * V y) / ε ≤ (V x - ε) / ε :=
        div_le_div_of_nonneg_right (hdrift x hx) hε.le
      have h4 : (V x - ε) / ε = V x / ε - 1 := by field_simp
      linarith

theorem hit_le_of_drift_one (hP0 : ∀ x y, 0 ≤ P x y) {V : S → ℝ} (hV : ∀ x, 0 ≤ V x)
    (hdrift : ∀ x, ¬ F x → ∑ y, P x y * V y ≤ V x - 1) (n : ℕ) (x : S) :
    hit P F n x ≤ V x := by
  simpa using hit_le_of_drift F hP0 hV one_pos hdrift n x

omit [DecidablePred F] in
/-- **Expected-value form of the drift**: starting from a distribution `μ` supported off `F`,
one step decreases `E[V]` by at least `ε`. -/
theorem expect_le_of_drift {V : S → ℝ} {ε : ℝ}
    (hdrift : ∀ x, ¬ F x → ∑ y, P x y * V y ≤ V x - ε) {μ : S → ℝ} (hμ0 : ∀ x, 0 ≤ μ x)
    (hμ1 : ∑ x, μ x = 1) (hμF : ∀ x, F x → μ x = 0) :
    ∑ y, (∑ x, μ x * P x y) * V y ≤ ∑ x, μ x * V x - ε := by
  have e : ∑ y, (∑ x, μ x * P x y) * V y = ∑ x, μ x * ∑ y, P x y * V y := by
    simp only [sum_mul, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
  have hε : ∑ x, μ x * ε = ε := by rw [← sum_mul, hμ1, one_mul]
  rw [e]
  calc ∑ x, μ x * ∑ y, P x y * V y ≤ ∑ x, μ x * (V x - ε) := by
        refine sum_le_sum fun x _ => ?_
        by_cases hx : F x
        · simp [hμF x hx]
        · exact mul_le_mul_of_nonneg_left (hdrift x hx) (hμ0 x)
    _ = _ := by simp only [mul_sub, sum_sub_distrib, hε]

end FosterLyapunov
