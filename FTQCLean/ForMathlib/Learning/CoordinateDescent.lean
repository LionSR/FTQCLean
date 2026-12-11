/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Basic.Real.Basic

/-!
# Randomized coordinate descent

Let `f : (Fin n → ℝ) → ℝ` have partial derivatives `g x i`, and be *coordinate-wise
`L`-smooth*: moving along coordinate `i` by `t` satisfies the descent lemma
`f(x + t eᵢ) ≤ f(x) + t gᵢ(x) + L t²/2`. Randomized coordinate descent picks a uniformly
random coordinate `i` and updates `xᵢ ← xᵢ - gᵢ(x)/L`. Each step costs one partial
derivative, against `n` for a full gradient step.

**Theorem** (`CoordinateDescent.expect_le`; Nesterov 2012, Richtárik–Takáč 2014). If `f ≥ m`
satisfies the Polyak–Łojasiewicz inequality `∑ᵢ gᵢ(x)² ≥ 2μ (f(x) - m)` (implied by
`μ`-strong convexity, and possible without convexity), then after `T` uniformly random
coordinate steps `𝔼 f(x_T) - m ≤ (1 - μ/(nL))^T (f(x₀) - m)`.

**Proof.** One coordinate step decreases `f` by at least `gᵢ(x)²/(2L)`; averaged over `i`
this is `‖g(x)‖²/(2nL) ≥ μ/(nL) · (f(x) - m)` (`CoordinateDescent.avg_le`). The expectation
over i.i.d. uniform coordinate sequences satisfies the first-step recursion
(`CoordinateDescent.expect_succ`), so induction on `T` finishes the proof.

## References

* Y. Nesterov, *Efficiency of coordinate descent methods on huge-scale optimization problems*,
  SIAM J. Optim. 22 (2012).
* P. Richtárik and M. Takáč, *Iteration complexity of randomized block-coordinate descent
  methods for minimizing a composite function*, Math. Program. 144 (2014).
* H. Karimi, J. Nutini and M. Schmidt, *Linear convergence of gradient and proximal-gradient
  methods under the Polyak–Łojasiewicz condition*, ECML PKDD 2016, Section 3.
-/

open Finset

namespace CoordinateDescent

variable {n : ℕ} (f : (Fin n → ℝ) → ℝ) (g : (Fin n → ℝ) → Fin n → ℝ) (L : ℝ)

/-- Coordinate-wise `L`-smoothness, in descent-lemma form. -/
def CoordSmooth : Prop :=
  ∀ x i (t : ℝ), f (Function.update x i (x i + t)) ≤ f x + t * g x i + L / 2 * t ^ 2

/-- The Polyak–Łojasiewicz inequality with constant `μ` and lower value `m`. -/
def PL (μ m : ℝ) : Prop := ∀ x, 2 * μ * (f x - m) ≤ ∑ i, g x i ^ 2

/-- The coordinate step along `i` with step size `1/L`. -/
noncomputable def step (i : Fin n) (x : Fin n → ℝ) : Fin n → ℝ :=
  Function.update x i (x i - g x i / L)

/-- Run coordinate steps along a list of coordinates, first coordinate first. -/
noncomputable def run : List (Fin n) → (Fin n → ℝ) → Fin n → ℝ
  | [], x => x
  | i :: l, x => run l (step g L i x)

/-- The expected value of `f` after `T` uniformly random coordinate steps from `x`. -/
noncomputable def expect (T : ℕ) (x : Fin n → ℝ) : ℝ :=
  ∑ s : Fin T → Fin n, (1 / n : ℝ) ^ T * f (run g L (List.ofFn s) x)

/-- **First-step recursion** for the expectation over uniform coordinate sequences. -/
theorem expect_succ (T : ℕ) (x : Fin n → ℝ) :
    expect f g L (T + 1) x = ∑ i, (1 / n : ℝ) * expect f g L T (step g L i x) := by
  simp only [expect]
  rw [← (Fin.consEquiv fun _ : Fin (T + 1) => Fin n).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun s _ => ?_
  simp only [Fin.consEquiv_apply, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, run]
  ring

theorem expect_zero (x : Fin n → ℝ) : expect f g L 0 x = f x := by
  simp [expect, run]

variable {f g L}

/-- **Sufficient decrease along one coordinate**: `f(step_i x) ≤ f(x) - gᵢ(x)²/(2L)`. -/
theorem step_le (hL : 0 < L) (hs : CoordSmooth f g L) (i : Fin n) (x : Fin n → ℝ) :
    f (step g L i x) ≤ f x - g x i ^ 2 / (2 * L) := by
  have h := hs x i (-(g x i / L))
  rw [← sub_eq_add_neg] at h
  have : -(g x i / L) * g x i + L / 2 * (-(g x i / L)) ^ 2 = -(g x i ^ 2 / (2 * L)) := by
    field_simp; ring
  simp only [step]
  linarith

/-- **One step in expectation**: `𝔼ᵢ f(step_i x) - m ≤ (1 - μ/(nL)) (f(x) - m)`. -/
theorem avg_le [NeZero n] (hL : 0 < L) (hs : CoordSmooth f g L) {μ m : ℝ} (hpl : PL f g μ m)
    (x : Fin n → ℝ) :
    ∑ i, (1 / n : ℝ) * f (step g L i x) - m ≤ (1 - μ / (n * L)) * (f x - m) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have h1 : ∑ i, (1 / n : ℝ) * f (step g L i x) ≤
      ∑ i, (1 / n : ℝ) * (f x - g x i ^ 2 / (2 * L)) :=
    sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (step_le hL hs i x) (by positivity)
  have h2 : ∑ i, (1 / n : ℝ) * (f x - g x i ^ 2 / (2 * L)) =
      f x - (∑ i, g x i ^ 2) / (2 * n * L) := by
    rw [← mul_sum, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← sum_div]
    field_simp
  have h3 := hpl x
  have h4 : μ / (n * L) * (f x - m) ≤ (∑ i, g x i ^ 2) / (2 * n * L) := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right h3 (by positivity : (0 : ℝ) ≤ n * L)]
  linarith

/-- **Linear convergence of randomized coordinate descent under PL**:
`𝔼 f(x_T) - m ≤ (1 - μ/(nL))^T (f(x₀) - m)`. -/
theorem expect_le [NeZero n] (hL : 0 < L) (hs : CoordSmooth f g L) {μ m : ℝ}
    (hpl : PL f g μ m) (hm : ∀ x, m ≤ f x) (T : ℕ) (x : Fin n → ℝ) :
    expect f g L T x - m ≤ (1 - μ / (n * L)) ^ T * (f x - m) := by
  set c := 1 - μ / (n * L)
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hsum1 : ∑ _i : Fin n, (1 / n : ℝ) = 1 := by
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp
  -- `c ≥ 0`, from the one-step bound and `f ≥ m`
  have hc : ∀ x, 0 ≤ c * (f x - m) := fun x => by
    have := avg_le hL hs hpl x
    have : m ≤ ∑ i, (1 / n : ℝ) * f (step g L i x) := by
      calc m = ∑ _i : Fin n, (1 / n : ℝ) * m := by rw [← sum_mul, hsum1, one_mul]
        _ ≤ _ := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hm _) (by positivity)
    linarith
  induction T generalizing x with
  | zero => simp [expect_zero]
  | succ T ih =>
    rw [expect_succ]
    have h1 : ∑ i, (1 / n : ℝ) * expect f g L T (step g L i x) - m ≤
        ∑ i, (1 / n : ℝ) * (m + c ^ T * (f (step g L i x) - m)) - m := by
      gcongr with i
      linarith [ih (step g L i x)]
    have h2 : ∑ i, (1 / n : ℝ) * (m + c ^ T * (f (step g L i x) - m)) - m =
        c ^ T * (∑ i, (1 / n : ℝ) * f (step g L i x) - m) := by
      simp only [mul_add, sum_add_distrib, ← sum_mul, hsum1, one_mul]
      rw [show ∑ i, (1 / n : ℝ) * (c ^ T * (f (step g L i x) - m)) =
          c ^ T * (∑ i, (1 / n : ℝ) * f (step g L i x) - ∑ _i : Fin n, (1 / n : ℝ) * m) by
        rw [← sum_sub_distrib, mul_sum]; exact sum_congr rfl fun i _ => by ring]
      rw [← sum_mul, hsum1, one_mul]; ring
    rw [h2] at h1
    refine h1.trans ?_
    have h3 := avg_le hL hs hpl x
    rcases le_or_gt 0 c with hc0 | hc0
    · calc c ^ T * (∑ i, (1 / n : ℝ) * f (step g L i x) - m) ≤ c ^ T * (c * (f x - m)) :=
            mul_le_mul_of_nonneg_left h3 (pow_nonneg hc0 T)
        _ = _ := by ring
    · -- `c < 0` forces `f x = m`, and then both sides vanish
      have hfx : f x - m = 0 := by
        have := hc x; have := hm x; nlinarith
      have hlow : m ≤ ∑ i, (1 / n : ℝ) * f (step g L i x) := by
        calc m = ∑ _i : Fin n, (1 / n : ℝ) * m := by rw [← sum_mul, hsum1, one_mul]
          _ ≤ _ := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hm _) (by positivity)
      have : ∑ i, (1 / n : ℝ) * f (step g L i x) - m = 0 := by
        rw [hfx, mul_zero] at h3; linarith
      rw [this, hfx]; simp

end CoordinateDescent
