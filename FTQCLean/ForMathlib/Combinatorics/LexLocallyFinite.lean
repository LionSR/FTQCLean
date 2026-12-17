/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Order.Interval.Finset.Nat

/-!
# Locally finite lexicographic products

`Mathlib.Order.Interval.Finset.Defs` lists as TODO the `LocallyFiniteOrder` instance for
`α ×ₗ β` when `α` is locally finite and `β` is finite. Since `x ≤ z ≤ y` in the lexicographic
order forces `x.1 ≤ z.1 ≤ y.1`, the interval `[x, y]` is contained in `[x.1, y.1] × β`.

## Main results

* `LexLocallyFinite.instDecidableLE`: decidability of the lexicographic order on preorders.
* `LexLocallyFinite.instLocallyFiniteOrder`: the instance.
* `LexLocallyFinite.Icc_eq`: the closed interval as a filtered product.
* `LexLocallyFinite.card_Icc_le`: `#[x, y] ≤ #[x.1, y.1] · |β|`.
-/

open Finset

namespace LexLocallyFinite

variable {α β : Type*} [Preorder α] [Preorder β]

/-- The lexicographic order is decidable when `=` and `<` on `α` and `≤` on `β` are. This is the
same instance as the one coming from `Prod.Lex.linearOrder` in the linear case. -/
instance instDecidableLE [DecidableEq α] [DecidableLT α] [DecidableLE β] :
    DecidableLE (α ×ₗ β) :=
  Prod.Lex.decidable _ _

variable [LocallyFiniteOrder α] [Fintype β] [DecidableLE (α ×ₗ β)]

/-- The candidate closed interval in a lexicographic product. -/
def finsetIcc (x y : α ×ₗ β) : Finset (α ×ₗ β) :=
  ({p ∈ Icc (ofLex x).1 (ofLex y).1 ×ˢ (univ : Finset β) | x ≤ toLex p ∧ toLex p ≤ y}).map
    toLex.toEmbedding

theorem mem_finsetIcc (x y z : α ×ₗ β) : z ∈ finsetIcc x y ↔ x ≤ z ∧ z ≤ y := by
  simp only [finsetIcc, mem_map, mem_filter, mem_product, mem_Icc, mem_univ, and_true,
    Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨p, ⟨-, h⟩, rfl⟩
    exact h
  · intro h
    exact ⟨ofLex z, ⟨⟨Prod.Lex.monotone_fst _ _ h.1, Prod.Lex.monotone_fst _ _ h.2⟩, h⟩, rfl⟩

/-- **The lexicographic product of a locally finite order with a finite order is locally
finite.** -/
instance instLocallyFiniteOrder : LocallyFiniteOrder (α ×ₗ β) :=
  LocallyFiniteOrder.ofIcc' _ finsetIcc mem_finsetIcc

theorem Icc_eq (x y : α ×ₗ β) : Icc x y = finsetIcc x y := rfl

theorem card_Icc_le (x y : α ×ₗ β) :
    #(Icc x y) ≤ #(Icc (ofLex x).1 (ofLex y).1) * Fintype.card β := by
  rw [Icc_eq, finsetIcc, card_map, ← card_univ, ← card_product]
  exact card_filter_le _ _

end LexLocallyFinite

section Example

/-- For instance, `ℕ ×ₗ Fin n` is locally finite. -/
example (n : ℕ) : LocallyFiniteOrder (ℕ ×ₗ Fin n) := inferInstance

end Example
