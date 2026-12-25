/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.AddChar

/-!
# Additive characters of finite sums
-/

open Finset

/-- An additive character turns a finite sum into the product of its values. -/
theorem AddChar.map_sum_eq_prod {A M κ : Type*} [AddCommMonoid A] [CommMonoid M]
    (ψ : AddChar A M) (s : Finset κ) (g : κ → A) : ψ (∑ k ∈ s, g k) = ∏ k ∈ s, ψ (g k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [sum_insert ha, prod_insert ha, AddChar.map_add_eq_mul, ih]
