/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Data.Fintype.BigOperators

/-!
# Sums over functions on a sum type

A function on `α ⊕ β` is a pair of functions on `α` and on `β`
(`Equiv.sumArrowEquivProdArrow`), so a sum over the functions on `α ⊕ β` is a double sum.

## Main statements

* `Fintype.sum_sumArrow`: a sum over the functions on `α ⊕ β` is a double sum over their two
  parts.
-/

namespace Fintype

/-- A sum over the functions on `α ⊕ β` is a double sum over their two parts. -/
theorem sum_sumArrow {α β γ M : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    [Fintype γ] [AddCommMonoid M] (f : (α ⊕ β → γ) → M) :
    ∑ s, f s = ∑ u : α → γ, ∑ v : β → γ, f (Sum.elim u v) := by
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow α β γ) _ _ fun s => by
    simp [Equiv.sumArrowEquivProdArrow]

end Fintype
