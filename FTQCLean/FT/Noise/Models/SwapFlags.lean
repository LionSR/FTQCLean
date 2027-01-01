/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Noise.Models.FaultWeightMarginal
import Mathlib.Data.Fintype.BigOperators

/-!
# Resampling a region of independent fault flags

Interchange the flags in a region between two independent samples.
This preserves the product of their weights, without any positivity
assumption on the rates.
-/

open Finset

variable {β : Type*} [DecidableEq β]

/-- Replace the flags inside S by those of a second sample. -/
def refreshFlags (S X Y : Finset β) : Finset β := X \ S ∪ Y ∩ S

theorem mem_refreshFlags (S X Y : Finset β) (i : β) :
    i ∈ refreshFlags S X Y ↔ if i ∈ S then i ∈ Y else i ∈ X := by
  by_cases hi : i ∈ S <;> simp [refreshFlags, hi]

private theorem swap_twice (S X Y : Finset β) :
    refreshFlags S (refreshFlags S X Y) (refreshFlags S Y X) = X := by
  ext i
  by_cases hi : i ∈ S <;> simp [mem_refreshFlags, hi]

variable [Fintype β]

theorem faultWeight_swap (p : β → ℝ) (S X Y : Finset β) :
    faultWeight p (refreshFlags S X Y) * faultWeight p (refreshFlags S Y X) =
      faultWeight p X * faultWeight p Y := by
  simp only [faultWeight_eq_prod, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  by_cases hi : i ∈ S <;> simp [mem_refreshFlags, hi, mul_comm]

/-- A block of independent flags can be resampled without changing
any expectation, even for observables involving all the flags. -/
theorem sum_faultWeight_refresh (p : β → ℝ) (S : Finset β) (f : Finset β → ℝ) :
    ∑ x, faultWeight p x * (∑ a, faultWeight p a * f (refreshFlags S x a)) =
      ∑ x, faultWeight p x * f x := by
  let e (z : Finset β × Finset β) := (refreshFlags S z.1 z.2, refreshFlags S z.2 z.1)
  have he : Function.Involutive e := fun ⟨x, y⟩ => Prod.ext (swap_twice S x y) (swap_twice S y x)
  have h := Equiv.sum_comp (he.toPerm e)
    (fun z => faultWeight p z.1 * faultWeight p z.2 * f z.1)
  simp only [Fintype.sum_prod_type, Function.Involutive.coe_toPerm, e, faultWeight_swap] at h
  simp only [mul_sum, ← mul_assoc]
  rw [h]
  simp only [← sum_mul, ← mul_sum, sum_faultWeight, mul_one]
