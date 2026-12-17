/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# The log-barrier central path for linear programming

Consider the linear program `minimise c · x subject to A x ≤ b`, with `m` constraints and
`n` variables.  The barrier method follows the *central path*: for `t > 0`, `x*(t)` minimises
`t (c · x) - ∑ᵢ log(bᵢ - aᵢ · x)`.  Its first-order condition is
`t c + ∑ᵢ aᵢ / sᵢ = 0`, where `sᵢ = bᵢ - aᵢ · x > 0` are the slacks.

We take this stationarity condition as the hypothesis, so no calculus is needed.

## Main results

* `dual_feasible`: `λᵢ = 1 / (t sᵢ)` is dual feasible: `λ ≥ 0` and `Aᵀλ + c = 0`.
* `gap_eq`: the duality gap of the pair `(x, λ)` is exactly `c · x + b · λ = m / t`.
* `weak_duality`: every primal-feasible `y` and dual-feasible `μ` satisfy `c · y ≥ -(b · μ)`.
* `central_near_optimal`: a central point is `m/t`-optimal: `c · x ≤ c · y + m / t` for every
  feasible `y`.
-/

open Finset

namespace Barrier

variable {m n : ℕ} (A : Fin m → Fin n → ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ)

/-- `aᵢ · x`. -/
def row (x : Fin n → ℝ) (i : Fin m) : ℝ := ∑ j, A i j * x j

/-- The slack `bᵢ - aᵢ · x`. -/
def slack (x : Fin n → ℝ) (i : Fin m) : ℝ := b i - row A x i

/-- Primal feasibility `A x ≤ b`. -/
def Feasible (x : Fin n → ℝ) : Prop := ∀ i, row A x i ≤ b i

/-- Dual feasibility for `max -b·μ s.t. Aᵀμ + c = 0, μ ≥ 0`. -/
def DualFeasible (μ : Fin m → ℝ) : Prop := (∀ i, 0 ≤ μ i) ∧ ∀ j, ∑ i, A i j * μ i + c j = 0

/-- `x` lies on the central path at parameter `t`: strictly feasible and stationary for the
barrier objective. -/
structure Central (t : ℝ) (x : Fin n → ℝ) : Prop where
  pos : ∀ i, 0 < slack A b x i
  stat : ∀ j, t * c j + ∑ i, A i j / slack A b x i = 0

variable {A b c}

/-- **Weak duality.** -/
theorem weak_duality {y : Fin n → ℝ} {μ : Fin m → ℝ} (hy : Feasible A b y)
    (hμ : DualFeasible A c μ) : -(∑ i, b i * μ i) ≤ ∑ j, c j * y j := by
  have h1 : ∑ j, c j * y j = -∑ i, μ i * row A y i := by
    simp only [row, mul_sum]
    rw [sum_comm, ← sum_neg_distrib]
    refine sum_congr rfl fun j _ => ?_
    have := hμ.2 j
    have hc : c j = -∑ i, A i j * μ i := by linarith
    rw [hc, neg_mul, sum_mul]
    congr 1
    exact sum_congr rfl fun i _ => by ring
  rw [h1, neg_le_neg_iff]
  exact sum_le_sum fun i _ => by
    rw [mul_comm (b i)]; exact mul_le_mul_of_nonneg_left (hy i) (hμ.1 i)

/-- The dual certificate of a central point. -/
noncomputable def dualOf (t : ℝ) (x : Fin n → ℝ) (i : Fin m) : ℝ := 1 / (t * slack A b x i)

/-- **The central dual point is feasible.** -/
theorem dual_feasible {t : ℝ} (ht : 0 < t) {x : Fin n → ℝ} (hx : Central A b c t x) :
    DualFeasible A c (dualOf (A := A) (b := b) t x) := by
  refine ⟨fun i => by unfold dualOf; have := hx.pos i; positivity, fun j => ?_⟩
  have h := hx.stat j
  have : ∑ i, A i j * dualOf (A := A) (b := b) t x i = (∑ i, A i j / slack A b x i) / t := by
    rw [sum_div]
    refine sum_congr rfl fun i _ => ?_
    have := hx.pos i
    unfold dualOf
    field_simp
  rw [this]
  field_simp
  linarith

/-- **The duality gap on the central path is `m / t`.** -/
theorem gap_eq {t : ℝ} (ht : 0 < t) {x : Fin n → ℝ} (hx : Central A b c t x) :
    ∑ j, c j * x j + ∑ i, b i * dualOf (A := A) (b := b) t x i = m / t := by
  set μ := dualOf (A := A) (b := b) t x
  have hd := dual_feasible ht hx
  -- `c · x = -∑ μᵢ (aᵢ · x)`
  have h1 : ∑ j, c j * x j = -∑ i, μ i * row A x i := by
    simp only [row, mul_sum]
    rw [sum_comm, ← sum_neg_distrib]
    refine sum_congr rfl fun j _ => ?_
    have hc : c j = -∑ i, A i j * μ i := by linarith [hd.2 j]
    rw [hc, neg_mul, sum_mul]
    congr 1
    exact sum_congr rfl fun i _ => by ring
  have h2 : ∀ i, b i * μ i - μ i * row A x i = 1 / t := by
    intro i
    have hs := hx.pos i
    have : b i - row A x i = slack A b x i := rfl
    simp only [μ, dualOf]
    rw [mul_comm (b i), ← mul_sub, this]
    field_simp
  rw [h1, neg_add_eq_sub, ← sum_sub_distrib, sum_congr rfl fun i _ => h2 i, sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- **Central points are `m/t`-optimal.** -/
theorem central_near_optimal {t : ℝ} (ht : 0 < t) {x : Fin n → ℝ} (hx : Central A b c t x)
    {y : Fin n → ℝ} (hy : Feasible A b y) :
    ∑ j, c j * x j ≤ ∑ j, c j * y j + m / t := by
  have := weak_duality hy (dual_feasible ht hx)
  have := gap_eq ht hx
  linarith

/-- Central points are strictly feasible. -/
theorem Central.feasible {t : ℝ} {x : Fin n → ℝ} (hx : Central A b c t x) : Feasible A b x :=
  fun i => by have := hx.pos i; unfold slack at this; linarith

end Barrier
