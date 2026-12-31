/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Counting paths at the first time of minimum weight

In a finite state space give each state a natural number as its weight.
For two kernels in duality under a measure N, we express a sum over paths
as the product of two independent sums given the time and state at which
the weight first attains its minimum. The path before the minimum uses
the dual kernel and a strict barrier. In the application to random
Clifford encoders the two kernels coincide and N counts Pauli labels.
-/

open Finset

namespace Reliability.WeightVisits

variable {ι R : Type*} [Fintype ι] [CommRing R]
variable (w : ι → ℕ) (P Q : ι → ι → R) (N : ι → R)

/-- Apply a transition, retaining only arrivals of weight at least j. -/
def step (j : ℕ) (g : ι → R) (x : ι) : R :=
  ∑ y, if j ≤ w y then P x y * g y else 0

/-- Test the endpoint of a walk subject to the barrier at every
positive time, including the final time. -/
def walk (j : ℕ) : ℕ → (ι → R) → ι → R
  | 0, g => g
  | t + 1, g => step w P j (walk j t g)

/-- Test both endpoints with the barrier now imposed also at time zero. -/
def score (j t : ℕ) (a b : ι → R) : R :=
  ∑ x, if j ≤ w x then N x * a x * walk w P j t b x else 0

theorem walk_step (j t : ℕ) (g : ι → R) :
    walk w P j t (step w P j g) = walk w P j (t + 1) g := by
  induction t with
  | zero => rfl
  | succ t ih => rw [walk, ih, ← walk]

/-- Move a transition from the right endpoint to the left. The two
endpoints may have different barriers. -/
theorem duality (h : ∀ x y, N x * P x y = N y * Q y x)
    (j k : ℕ) (a b : ι → R) :
    (∑ x, if j ≤ w x then N x * a x * step w P k b x else 0) =
      ∑ y, if k ≤ w y then N y * step w Q j a y * b y else 0 := by
  have he (x : ι) :
      (if j ≤ w x then N x * a x * step w P k b x else 0) =
        ∑ y, if k ≤ w y then
          N y * (if j ≤ w x then Q y x * a x else 0) * b y else 0 := by
    by_cases hj : j ≤ w x
    · simp only [step, hj, ite_true, mul_sum]
      apply sum_congr rfl
      intro y _
      by_cases hk : k ≤ w y
      · simp only [hk, ite_true]
        calc
          _ = N x * P x y * (a x * b y) := by ring
          _ = _ := by rw [h]; ring
      · simp [hk]
    · simp [hj]
  simp_rw [he]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  by_cases hk : k ≤ w y <;> simp [hk, step, mul_sum, sum_mul]

/-- Contribution of one time and level of the first minimum. -/
def visit (j i r : ℕ) (a b : ι → R) : R :=
  ∑ x, if w x = j then
    N x * walk w Q (j + 1) i a x * walk w P j r b x else 0

theorem remove_step (h : ∀ x y, N x * P x y = N y * Q y x)
    (j t : ℕ) (a b : ι → R) :
    score w P N j (t + 1) a b - score w P N (j + 1) (t + 1) a b =
      visit w P Q N j 0 (t + 1) a b +
        (score w P N j t (step w Q (j + 1) a) b -
        score w P N (j + 1) t (step w Q (j + 1) a) b) := by
  unfold score visit
  rw [← duality w P Q N h, ← duality w P Q N h]
  rw [← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  rcases Nat.lt_trichotomy (w x) j with hlt | heq | hgt
  · simp [Nat.not_le.mpr hlt, Nat.ne_of_lt hlt, Nat.not_le.mpr (Nat.lt_succ_of_lt hlt)]
  · simp [heq, walk]
  · simp [Nat.le_of_lt hgt, Nat.ne_of_gt hgt, Nat.succ_le_of_lt hgt, walk]

/-- Difference of the two tail sums for the minimum along a walk. -/
theorem fixed_minimum (h : ∀ x y, N x * P x y = N y * Q y x)
    (j t : ℕ) (a b : ι → R) :
    score w P N j t a b - score w P N (j + 1) t a b =
      ∑ i ∈ range (t + 1), visit w P Q N j i (t - i) a b := by
  induction t generalizing a with
  | zero =>
    simp only [score, visit, walk, Nat.zero_sub, zero_add, sum_range_one, ← sum_sub_distrib]
    apply sum_congr rfl
    intro x _
    rcases Nat.lt_trichotomy (w x) j with hlt | heq | hgt
    · simp [Nat.not_le.mpr hlt, Nat.ne_of_lt hlt, Nat.not_le.mpr (Nat.lt_succ_of_lt hlt)]
    · simp [heq]
    · simp [Nat.le_of_lt hgt, Nat.ne_of_gt hgt, Nat.succ_le_of_lt hgt]
  | succ t ih =>
    rw [remove_step w P Q N h, ih, sum_range_succ' (n := t + 1), add_comm]
    simp only [visit, walk_step, Nat.succ_sub_succ_eq_sub, Nat.sub_zero]

/-- Exact first-minimum decomposition, with any upper bound d on the
weights (exclusive). There is no assumption on transition probabilities. -/
theorem first_minimum (h : ∀ x y, N x * P x y = N y * Q y x)
    {d : ℕ} (hw : ∀ x, w x < d) (t : ℕ) (a b : ι → R) :
    (∑ x, N x * a x * walk w P 0 t b x) =
      ∑ j ∈ range d, ∑ i ∈ range (t + 1), visit w P Q N j i (t - i) a b := by
  simp_rw [← fixed_minimum w P Q N h]
  rw [sum_range_sub' (fun j ↦ score w P N j t a b)]
  simp [score, fun x ↦ Nat.not_le.mpr (hw x)]

end Reliability.WeightVisits
