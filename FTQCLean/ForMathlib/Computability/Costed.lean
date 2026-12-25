/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Values with an operation count

`Costed α` is a value of `α` together with the number of elementary operations spent computing
it. Its monad structure adds the counts along a computation, so a function written in `Costed`
carries its own running time under the cost model fixed by its docstring.

## Main definitions

* `Costed α`, `Costed.tick`: a value with an operation count, and a charge of `k` operations.
* `Costed.pi`: computations indexed by `Fin n`, one after the other.
-/

universe u

/-- A value together with the number of elementary operations spent computing it. Composition
adds the counts. -/
structure Costed (α : Type u) where
  /-- The value computed. -/
  val : α
  /-- The number of elementary operations performed. -/
  cost : ℕ

namespace Costed

instance : Monad Costed where
  pure a := ⟨a, 0⟩
  bind m f := ⟨(f m.val).val, m.cost + (f m.val).cost⟩

variable {α β : Type u}

@[simp] theorem pure_val (a : α) : (pure a : Costed α).val = a := rfl

@[simp] theorem pure_cost (a : α) : (pure a : Costed α).cost = 0 := rfl

@[simp] theorem bind_val (m : Costed α) (f : α → Costed β) : (m >>= f).val = (f m.val).val :=
  rfl

@[simp] theorem bind_cost (m : Costed α) (f : α → Costed β) :
    (m >>= f).cost = m.cost + (f m.val).cost := rfl

/-- A family of computations indexed by `Fin n`, performed one after the other: the values are
collected and the costs add. -/
def pi {n : ℕ} (f : Fin n → Costed α) : Costed (Fin n → α) :=
  ⟨fun i => (f i).val, ∑ i, (f i).cost⟩

@[simp] theorem pi_val {n : ℕ} (f : Fin n → Costed α) (i : Fin n) : (pi f).val i = (f i).val :=
  rfl

@[simp] theorem pi_cost {n : ℕ} (f : Fin n → Costed α) : (pi f).cost = ∑ i, (f i).cost := rfl

theorem pi_cost_le {n : ℕ} (f : Fin n → Costed α) {k : ℕ} (h : ∀ i, (f i).cost ≤ k) :
    (pi f).cost ≤ n * k := by
  rw [pi_cost]
  calc ∑ i, (f i).cost ≤ ∑ _i : Fin n, k := Finset.sum_le_sum fun i _ => h i
    _ = n * k := by simp

/-- Charge `k` elementary operations. -/
def tick (k : ℕ) : Costed PUnit := ⟨PUnit.unit, k⟩

@[simp] theorem tick_cost (k : ℕ) : (tick k).cost = k := rfl

@[simp] theorem map_val (f : α → β) (m : Costed α) : (f <$> m).val = f m.val := rfl

@[simp] theorem map_cost (f : α → β) (m : Costed α) : (f <$> m).cost = m.cost := by
  change m.cost + 0 = m.cost
  rfl

end Costed
