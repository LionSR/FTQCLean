/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/

import Mathlib.Data.ENat.Lattice

/-!
# Lower bounds on the least weight outside a set

The distance of a code is the least weight of an element of one set that is not in another, with
the value `⊤` when there is no such element. Such an infimum is at least `d` exactly when every
element of weight less than `d` of the first set lies in the second.
-/

/-- The least value of `f` on the elements with `p` and without `q` is at least `d` exactly when
every element with `p` and value less than `d` has `q`. -/
theorem ENat.natCast_le_iInf_and_not_iff {α : Type*} {p q : α → Prop} {f : α → ℕ} {d : ℕ} :
    (d : ℕ∞) ≤ ⨅ a : {a : α // p a ∧ ¬ q a}, (f a.val : ℕ∞) ↔ ∀ a, p a → f a < d → q a := by
  simp only [le_iInf_iff, Subtype.forall, Nat.cast_le, and_imp]
  exact forall₂_congr fun _ _ => by rw [← not_lt, not_imp_not]
