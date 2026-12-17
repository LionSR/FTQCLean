/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Learning.Azuma
import FTQCLean.ForMathlib.Probability.Bernstein

/-!
# Freedman's inequality

In the game-tree model of `FTQCLean.ForMathlib.Learning.EXP3` (a policy `P` draws the next symbol
given the history), let `g` be a round function with conditional mean zero, so that
`M = Bandit.pathSum g` is a martingale. Its **predictable quadratic variation** is
`V = ∑ₖ Var(gₖ | history)`, accumulated along the path by `pathVar`.

* `supermartingale`: if `|g| ≤ b` and `0 ≤ λ < 3/b`, then with `κ = λ²/(2(1 - λb/3))`,
  the process `exp(λ M - κ V)` is a supermartingale: `E exp(λ M_n - κ V_n) ≤ exp(λ M_0 - κ V_0)`;
* `freedman_mgf`: `P(M_n ≥ t ∧ V_n ≤ v) ≤ exp(-λ t + κ v)`;
* `freedman` (**Freedman's inequality**, 1975): for `t, v > 0`,
  `P(M_n ≥ t ∧ V_n ≤ v) ≤ exp(-t² / (2 (v + b t / 3)))`.

Unlike Azuma–Hoeffding, the bound depends on the *realised* conditional variance, which may be
much smaller than `n b²`; unlike Bernstein's inequality, the increments may be dependent and the
variance random.

## References
* D. A. Freedman, *On tail probabilities for martingales*, Ann. Probab. 3 (1975).
-/

open Finset Real Bandit

namespace Freedman

variable {K : Type*} [Fintype K] {P : List K → K → ℝ}

/-- The conditional variance of the next increment, given the history. -/
def condVar (P : List K → K → ℝ) (g : List K → K → ℝ) (h : List K) : ℝ := ∑ a, P h a * g h a ^ 2

/-- The predictable quadratic variation along a history. -/
def pathVar (P : List K → K → ℝ) (g : List K → K → ℝ) : List K → ℝ
  | [] => 0
  | _ :: h => pathVar P g h + condVar P g h

/-- `κ(λ) = λ²/(2(1 - λb/3))`, the Bernstein exponent. -/
noncomputable def κ (b l : ℝ) : ℝ := l ^ 2 / (2 * (1 - l * b / 3))

/-- **The Freedman supermartingale**: `E exp(λ M_n - κ V_n) ≤ exp(λ M_0 - κ V_0)`. -/
theorem supermartingale (hπ0 : ∀ h a, 0 ≤ P h a) (hπ1 : ∀ h, ∑ a, P h a = 1)
    {g : List K → K → ℝ} (hg0 : ∀ h, ∑ a, P h a * g h a = 0) {b : ℝ}
    (hb : ∀ h a, |g h a| ≤ b) {l : ℝ} (hl : 0 ≤ l) (hlb : l * b < 3) :
    ∀ n h, ev P n (fun x => exp (l * pathSum g x - κ b l * pathVar P g x)) h ≤
      exp (l * pathSum g h - κ b l * pathVar P g h)
  | 0, h => le_rfl
  | n + 1, h => by
    have hIH := supermartingale hπ0 hπ1 hg0 hb hl hlb n
    calc ev P (n + 1) (fun x => exp (l * pathSum g x - κ b l * pathVar P g x)) h
        = ∑ a, P h a * ev P n (fun x => exp (l * pathSum g x - κ b l * pathVar P g x))
            (a :: h) := rfl
      _ ≤ ∑ a, P h a * exp (l * pathSum g (a :: h) - κ b l * pathVar P g (a :: h)) :=
          sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hIH (a :: h)) (hπ0 h a)
      _ = exp (l * pathSum g h - κ b l * pathVar P g h) * exp (-(κ b l * condVar P g h)) *
            ∑ a, P h a * exp (l * g h a) := by
          rw [mul_sum]
          refine sum_congr rfl fun a _ => ?_
          simp only [pathSum, pathVar]
          have e : l * (pathSum g h + g h a) - κ b l * (pathVar P g h + condVar P g h) =
              (l * pathSum g h - κ b l * pathVar P g h) + (-(κ b l * condVar P g h)) +
                l * g h a := by ring
          rw [e, exp_add, exp_add]
          ring
      _ ≤ exp (l * pathSum g h - κ b l * pathVar P g h) * exp (-(κ b l * condVar P g h)) *
            exp (κ b l * condVar P g h) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have := Bernstein.mgf_le (hπ0 h) (hπ1 h) (hg0 h) (hb h) hl hlb
          refine this.trans (le_of_eq ?_)
          congr 1
          simp only [κ, condVar]
          ring
      _ = _ := by rw [mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one]

/-- **Freedman's bound for fixed `λ`**: `P(M_n ≥ t ∧ V_n ≤ v) ≤ exp(-λ t + κ v)`. -/
theorem freedman_mgf (hπ0 : ∀ h a, 0 ≤ P h a) (hπ1 : ∀ h, ∑ a, P h a = 1)
    {g : List K → K → ℝ} (hg0 : ∀ h, ∑ a, P h a * g h a = 0) {b : ℝ}
    (hb : ∀ h a, |g h a| ≤ b) {l : ℝ} (hl : 0 ≤ l) (hlb : l * b < 3) (n : ℕ) (t v : ℝ) :
    ev P n (fun x => if t ≤ pathSum g x ∧ pathVar P g x ≤ v then 1 else 0) [] ≤
      exp (-(l * t) + κ b l * v) := by
  have hκ : 0 ≤ κ b l := by
    simp only [κ]
    exact div_nonneg (sq_nonneg _) (by linarith)
  have hpt : ∀ x, (if t ≤ pathSum g x ∧ pathVar P g x ≤ v then (1 : ℝ) else 0) ≤
      exp (-(l * t) + κ b l * v) * exp (l * pathSum g x - κ b l * pathVar P g x) := fun x => by
    rw [← exp_add]
    split_ifs with hx
    · refine one_le_exp ?_
      nlinarith [mul_le_mul_of_nonneg_left hx.1 hl, mul_le_mul_of_nonneg_left hx.2 hκ]
    · exact (exp_pos _).le
  refine (ev_mono hπ0 hpt n []).trans ?_
  rw [ev_smul]
  have hm := supermartingale hπ0 hπ1 hg0 hb hl hlb n []
  simp only [pathSum, pathVar, mul_zero, sub_zero, exp_zero] at hm
  calc _ ≤ exp (-(l * t) + κ b l * v) * 1 := mul_le_mul_of_nonneg_left hm (exp_pos _).le
    _ = _ := mul_one _

/-- **Freedman's inequality**: a martingale with increments bounded by `b` reaches `t > 0`
while its predictable quadratic variation stays below `v > 0` with probability at most
`exp(-t² / (2 (v + b t / 3)))`. -/
theorem freedman (hπ0 : ∀ h a, 0 ≤ P h a) (hπ1 : ∀ h, ∑ a, P h a = 1)
    {g : List K → K → ℝ} (hg0 : ∀ h, ∑ a, P h a * g h a = 0) {b : ℝ} (hb0 : 0 ≤ b)
    (hb : ∀ h a, |g h a| ≤ b) (n : ℕ) {t v : ℝ} (ht : 0 < t) (hv : 0 < v) :
    ev P n (fun x => if t ≤ pathSum g x ∧ pathVar P g x ≤ v then 1 else 0) [] ≤
      exp (-t ^ 2 / (2 * (v + b * t / 3))) := by
  set D := v + b * t / 3
  have hD : 0 < D := by positivity
  set l := t / D
  have hl : 0 < l := div_pos ht hD
  have hlb : l * b < 3 := by
    simp only [l]
    rw [div_mul_eq_mul_div, div_lt_iff₀ hD]
    simp only [D]
    nlinarith
  refine (freedman_mgf hπ0 hπ1 hg0 hb hl.le hlb n t v).trans (le_of_eq ?_)
  congr 1
  have h1 : 1 - l * b / 3 = v / D := by
    simp only [l, D]; field_simp; ring
  simp only [κ]
  rw [h1]
  simp only [l]
  field_simp
  ring

end Freedman
