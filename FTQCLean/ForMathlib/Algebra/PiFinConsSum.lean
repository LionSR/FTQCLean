/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.BigOperators.Fin

/-!
# Sums over the functions on `Fin (n + 1)`

A function `x : Fin (n + 1) → α` is its value `x 0` and its tail. A sum or a product over all
such functions is therefore a sum over the first value of a sum over the tails
(`Fin.prod_univ_fun_cons`, `Fin.sum_univ_fun_cons`). This is the step of an induction on the
number of coordinates, for instance on the number of steps of a path.
-/

open Finset

/-- A product over the functions `Fin (n + 1) → α`: the first value and the tail. -/
@[to_additive /-- A sum over the functions `Fin (n + 1) → α`: the first value and the tail. -/]
theorem Fin.prod_univ_fun_cons {α M : Type*} [Fintype α] [CommMonoid M] {n : ℕ}
    (f : (Fin (n + 1) → α) → M) : ∏ x, f x = ∏ a, ∏ y : Fin n → α, f (Fin.cons a y) := by
  rw [← Fintype.prod_prod_type']
  exact (Fintype.prod_equiv (Fin.consEquiv fun _ => α) _ _ fun _ => rfl).symm
