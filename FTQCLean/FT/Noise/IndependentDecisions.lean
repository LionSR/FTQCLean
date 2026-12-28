/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Max

/-!
# Optimal decisions for a pair of independent experiments

Success bounds multiply for a simultaneous decision with product payoff,
even when both actions may use both records. Payoffs include the mass
of their outcomes. This finite proof also works with zero-mass records.
-/

open Finset

namespace IndependentDecisions

variable {X Y A X' Y' A' : Type*} [Fintype X] [Finite Y] [Finite A] [Nonempty A]

/-- A rule maximizing success within each observation fiber is optimal
for all nonnegative reweightings of the records at once. -/
theorem exists_optimal (obs : X → Y) (pay : X → A → ℝ) :
    ∃ d : Y → A, ∀ (f : Y → A) (g : Y → ℝ), (∀ y, 0 ≤ g y) →
      ∑ x, pay x (f (obs x)) * g (obs x) ≤ ∑ x, pay x (d (obs x)) * g (obs x) := by
  classical
  let := Fintype.ofFinite Y
  let := Fintype.ofFinite A
  choose d _ hd using fun y => exists_max_image univ
    (fun a : A => ∑ x with obs x = y, pay x a) univ_nonempty
  refine ⟨d,fun f g hg => ?_⟩
  rw [← sum_fiberwise _ obs, ← sum_fiberwise _ obs (fun x => pay x (d (obs x)) * g (obs x))]
  refine sum_le_sum fun y _ => ?_
  have eq (a : Y → A) :
      ∑ x with obs x = y, pay x (a (obs x)) * g (obs x) =
        (∑ x with obs x = y, pay x (a y)) * g y := by
    rw [sum_mul]
    exact sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2]
  rw [eq,eq]
  exact mul_le_mul_of_nonneg_right (hd y _ (mem_univ _)) (hg y)

variable [Fintype X']

/-- **Product rule for simultaneous success.** The records are
independent but the two decisions need not be made separately. -/
theorem joint_le (obs : X → Y) (obs' : X' → Y') (pay : X → A → ℝ) (pay' : X' → A' → ℝ)
    (hp : ∀ x a, 0 ≤ pay x a) (hp' : ∀ x a, 0 ≤ pay' x a)
    {b b' : ℝ} (hb' : 0 ≤ b')
    (h : ∀ d : Y → A, ∑ x, pay x (d (obs x)) ≤ b)
    (h' : ∀ d : Y' → A', ∑ x, pay' x (d (obs' x)) ≤ b')
    (dz : Y → Y' → A) (dx : Y → Y' → A') :
    ∑ x, ∑ y, pay x (dz (obs x) (obs' y)) * pay' y (dx (obs x) (obs' y)) ≤ b * b' := by
  obtain ⟨d,hd⟩ := exists_optimal obs pay
  calc
    _ ≤ ∑ x, ∑ y, pay x (d (obs x)) * pay' y (dx (obs x) (obs' y)) := by
      rw [sum_comm, sum_comm (f := fun x y => pay x (d (obs x)) * pay' y (dx (obs x) (obs' y)))]
      exact sum_le_sum fun y _ => hd (fun r => dz r (obs' y))
        (fun r => pay' y (dx r (obs' y))) (fun _ => hp' _ _)
    _ ≤ ∑ x, pay x (d (obs x)) * b' := by
      refine sum_le_sum fun x _ => ?_
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (h' (dx (obs x))) (hp _ _)
    _ ≤ _ := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (h d) hb'

end IndependentDecisions
