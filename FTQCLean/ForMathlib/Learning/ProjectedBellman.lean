/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The projected Bellman equation (TD(0) with linear function approximation)

A Markov chain with transition matrix `P` and stationary distribution `μ > 0` defines the
weighted inner product `⟨x, y⟩_μ = ∑ μ(s) x(s) y(s)`. For a reward `r` and discount `0 ≤ γ < 1`
the Bellman operator is `T v = r + γ P v`, and the value function `V` is its fixed point.

TD(0) with linear features converges to the solution `u` of the **projected Bellman equation**
`u = Pr T u`, where `Pr` is the `μ`-orthogonal projection onto the feature span.

* `sq_mulVec_le`, `nsq_mulVec_le`: **`P` is a non-expansion in `‖·‖_μ`**, by Jensen and the
  stationarity of `μ` (the key observation of Tsitsiklis and Van Roy);
* `nsq_T_sub_le`: `T` is a `γ`-contraction in `‖·‖_μ`;
* `nsq_proj_le`, `pythagoras`: an orthogonal projection is a non-expansion;
* `td_fixed_point_error`: **`(1 - γ²) ‖u - V‖²_μ ≤ ‖Pr V - V‖²_μ`**: the TD fixed point is within
  a factor `1 / √(1 - γ²)` of the best approximation of `V` in the feature span.

## References

* J. N. Tsitsiklis and B. Van Roy, *An analysis of temporal-difference learning with function
  approximation*, IEEE Trans. Autom. Control 42 (1997).
* R. S. Sutton and A. G. Barto, *Reinforcement Learning: An Introduction*, §9.4 (2nd ed.).
-/

open Finset

namespace ProjectedBellman

variable {S : Type*} [Fintype S] (μ : S → ℝ)

/-- The `μ`-weighted inner product. -/
def ip (x y : S → ℝ) : ℝ := ∑ s, μ s * x s * y s

/-- The squared `μ`-norm. -/
def nsq (x : S → ℝ) : ℝ := ip μ x x

/-- `(P v)(s) = ∑ P(s, s') v(s')`. -/
def mulVec (P : S → S → ℝ) (v : S → ℝ) : S → ℝ := fun s => ∑ s', P s s' * v s'

variable {μ}

theorem nsq_nonneg (hμ : ∀ s, 0 ≤ μ s) (x : S → ℝ) : 0 ≤ nsq μ x :=
  sum_nonneg fun s _ => by rw [mul_assoc]; exact mul_nonneg (hμ s) (mul_self_nonneg _)

/-- Jensen for a stochastic row: `(∑ P v)² ≤ ∑ P v²`. -/
theorem sq_mulVec_le {P : S → S → ℝ} (hP : ∀ s s', 0 ≤ P s s') (hP1 : ∀ s, ∑ s', P s s' = 1)
    (v : S → ℝ) (s : S) : mulVec P v s ^ 2 ≤ ∑ s', P s s' * v s' ^ 2 := by
  have hcs := sum_mul_sq_le_sq_mul_sq univ (fun s' => Real.sqrt (P s s'))
    (fun s' => Real.sqrt (P s s') * v s')
  have h1 : ∀ s', Real.sqrt (P s s') * (Real.sqrt (P s s') * v s') = P s s' * v s' := by
    intro s'; rw [← mul_assoc, Real.mul_self_sqrt (hP s s')]
  have h2 : ∀ s', Real.sqrt (P s s') ^ 2 = P s s' := fun s' => Real.sq_sqrt (hP s s')
  have h3 : ∀ s', (Real.sqrt (P s s') * v s') ^ 2 = P s s' * v s' ^ 2 := by
    intro s'; rw [mul_pow, h2]
  simp only [h1, h2, h3, hP1, one_mul] at hcs
  exact hcs

/-- **A stochastic matrix is a non-expansion in the stationary norm**. -/
theorem nsq_mulVec_le {P : S → S → ℝ} (hμ : ∀ s, 0 ≤ μ s) (hP : ∀ s s', 0 ≤ P s s')
    (hP1 : ∀ s, ∑ s', P s s' = 1) (hstat : ∀ s', ∑ s, μ s * P s s' = μ s') (v : S → ℝ) :
    nsq μ (mulVec P v) ≤ nsq μ v := by
  calc nsq μ (mulVec P v) = ∑ s, μ s * mulVec P v s ^ 2 := by
        simp only [nsq, ip, sq, mul_assoc]
    _ ≤ ∑ s, μ s * ∑ s', P s s' * v s' ^ 2 :=
        sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (sq_mulVec_le hP hP1 v s) (hμ s)
    _ = ∑ s', (∑ s, μ s * P s s') * v s' ^ 2 := by
        simp only [mul_sum, sum_mul]
        rw [sum_comm]
        refine sum_congr rfl fun s' _ => sum_congr rfl fun s _ => by ring
    _ = nsq μ v := by
        simp only [hstat, nsq, ip, sq, mul_assoc]

theorem mulVec_sub (P : S → S → ℝ) (v w : S → ℝ) :
    mulVec P v - mulVec P w = mulVec P (v - w) := by
  funext s
  simp only [mulVec, Pi.sub_apply, ← sum_sub_distrib, mul_sub]

/-- The Bellman operator. -/
def T (P : S → S → ℝ) (r : S → ℝ) (γ : ℝ) (v : S → ℝ) : S → ℝ := r + γ • mulVec P v

theorem nsq_smul (c : ℝ) (x : S → ℝ) : nsq μ (c • x) = c ^ 2 * nsq μ x := by
  simp only [nsq, ip, Pi.smul_apply, smul_eq_mul, mul_sum]
  exact sum_congr rfl fun s _ => by ring

/-- **The Bellman operator is a `γ`-contraction in the stationary norm**. -/
theorem nsq_T_sub_le {P : S → S → ℝ} (hμ : ∀ s, 0 ≤ μ s) (hP : ∀ s s', 0 ≤ P s s')
    (hP1 : ∀ s, ∑ s', P s s' = 1) (hstat : ∀ s', ∑ s, μ s * P s s' = μ s') (r : S → ℝ)
    (γ : ℝ) (v w : S → ℝ) :
    nsq μ (T P r γ v - T P r γ w) ≤ γ ^ 2 * nsq μ (v - w) := by
  have : T P r γ v - T P r γ w = γ • mulVec P (v - w) := by
    simp only [T, add_sub_add_left_eq_sub, ← smul_sub, mulVec_sub]
  rw [this, nsq_smul]
  exact mul_le_mul_of_nonneg_left (nsq_mulVec_le hμ hP hP1 hstat _) (sq_nonneg γ)

theorem ip_add_left (x y z : S → ℝ) : ip μ (x + y) z = ip μ x z + ip μ y z := by
  simp only [ip, Pi.add_apply, ← sum_add_distrib]
  exact sum_congr rfl fun s _ => by ring

theorem ip_comm (x y : S → ℝ) : ip μ x y = ip μ y x :=
  sum_congr rfl fun s _ => by ring

theorem nsq_add (x y : S → ℝ) : nsq μ (x + y) = nsq μ x + 2 * ip μ x y + nsq μ y := by
  simp only [nsq, ip, Pi.add_apply, ← sum_add_distrib, mul_sum]
  exact sum_congr rfl fun s _ => by ring

variable (Pr : (S → ℝ) →ₗ[ℝ] (S → ℝ))

/-- **Pythagoras** for a `μ`-orthogonal projection: `‖Pr x + (y - Pr y)‖² = ‖Pr x‖² + ‖y - Pr y‖²`.
-/
theorem pythagoras (horth : ∀ x y, ip μ (Pr x) (y - Pr y) = 0) (x y : S → ℝ) :
    nsq μ (Pr x + (y - Pr y)) = nsq μ (Pr x) + nsq μ (y - Pr y) := by
  rw [nsq_add, horth, mul_zero, add_zero]

/-- **An orthogonal projection is a non-expansion**. -/
theorem nsq_proj_le (hμ : ∀ s, 0 ≤ μ s) (horth : ∀ x y, ip μ (Pr x) (y - Pr y) = 0)
    (x : S → ℝ) : nsq μ (Pr x) ≤ nsq μ x := by
  have h := pythagoras Pr horth x x
  rw [add_sub_cancel] at h
  rw [h]
  linarith [nsq_nonneg hμ (x - Pr x)]

/-- **The Tsitsiklis–Van Roy bound for the TD fixed point**. -/
theorem td_fixed_point_error {P : S → S → ℝ} (hμ : ∀ s, 0 ≤ μ s) (hP : ∀ s s', 0 ≤ P s s')
    (hP1 : ∀ s, ∑ s', P s s' = 1) (hstat : ∀ s', ∑ s, μ s * P s s' = μ s') (r : S → ℝ)
    (γ : ℝ) (horth : ∀ x y, ip μ (Pr x) (y - Pr y) = 0) {V u : S → ℝ}
    (hV : T P r γ V = V) (hu : Pr (T P r γ u) = u) :
    (1 - γ ^ 2) * nsq μ (u - V) ≤ nsq μ (Pr V - V) := by
  have hdecomp : u - V = Pr (T P r γ u - T P r γ V) + (-V - Pr (-V)) := by
    rw [map_sub, hu, hV, map_neg]; abel
  have h1 := pythagoras Pr horth (T P r γ u - T P r γ V) (-V)
  rw [← hdecomp] at h1
  have h2 := nsq_proj_le Pr hμ horth (T P r γ u - T P r γ V)
  have h3 := nsq_T_sub_le hμ hP hP1 hstat r γ u V
  have h4 : -V - Pr (-V) = Pr V - V := by rw [map_neg]; abel
  rw [h4] at h1
  nlinarith

end ProjectedBellman
