/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Order.UpperLower.Closure
import Mathlib.Order.WellFounded
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Upper sets and antichains

`Mathlib.Order.UpperLower.Basic` lists as TODO the correspondence between upper (lower) sets and
antichains. In a partial order where every element dominates a minimal element of each set
containing it (for instance a well-founded order), an upper set is the upper closure of its
minimal elements, and an antichain is the set of minimal elements of its upper closure. This
gives an equivalence `UpperSet α ≃ {s : Set α // IsAntichain (· ≤ ·) s}`, and dually for lower
sets via maximal elements.

## Main results

* `UpperAntichain.upperClosure_minimals`: `upperClosure (minimals u) = u`.
* `UpperAntichain.upperSetEquiv`: upper sets ≃ antichains.
* `UpperAntichain.le_iff_minimals`: the order on upper sets in terms of antichains.
* `UpperAntichain.lowerSetEquiv`: lower sets ≃ antichains (for `WellFoundedGT`).
* `UpperAntichain.natCard_upperSet_eq`: in a finite poset there are as many upper sets as
  antichains.
-/

namespace UpperAntichain

variable {α : Type*} [PartialOrder α]

/-- The minimal elements of an upper set. -/
def minimals (u : UpperSet α) : Set α := {x | Minimal (· ∈ u) x}

/-- The maximal elements of a lower set. -/
def maximals (l : LowerSet α) : Set α := {x | Maximal (· ∈ l) x}

theorem isAntichain_minimals (u : UpperSet α) : IsAntichain (· ≤ ·) (minimals u) :=
  setOfPred_minimal_antichain _

theorem isAntichain_maximals (l : LowerSet α) : IsAntichain (· ≤ ·) (maximals l) :=
  setOfPred_maximal_antichain _

theorem minimals_upperClosure {s : Set α} (hs : IsAntichain (· ≤ ·) s) :
    minimals (upperClosure s) = s :=
  Set.ext fun _ => hs.minimal_mem_upperClosure_iff_mem

theorem maximals_lowerClosure {s : Set α} (hs : IsAntichain (· ≤ ·) s) :
    maximals (lowerClosure s) = s :=
  Set.ext fun _ => hs.maximal_mem_lowerClosure_iff_mem

section WellFoundedLT

variable [WellFoundedLT α]

/-- In a well-founded order, an upper set is the upper closure of its minimal elements. -/
theorem upperClosure_minimals (u : UpperSet α) : upperClosure (minimals u) = u := by
  ext x
  rw [SetLike.mem_coe, mem_upperClosure]
  constructor
  · rintro ⟨a, ha, hax⟩
    exact u.upper hax ha.prop
  · intro hx
    obtain ⟨b, hbx, hb⟩ := exists_minimal_le_of_wellFoundedLT (· ∈ u) x hx
    exact ⟨b, hb, hbx⟩

/-- **Upper sets correspond to antichains** in a well-founded partial order. -/
def upperSetEquiv : UpperSet α ≃ {s : Set α // IsAntichain (· ≤ ·) s} where
  toFun u := ⟨minimals u, isAntichain_minimals u⟩
  invFun s := upperClosure s.val
  left_inv := upperClosure_minimals
  right_inv s := Subtype.ext (minimals_upperClosure s.property)

@[simp]
theorem upperSetEquiv_apply (u : UpperSet α) : (upperSetEquiv u : Set α) = minimals u := rfl

@[simp]
theorem upperSetEquiv_symm_apply (s : {s : Set α // IsAntichain (· ≤ ·) s}) :
    upperSetEquiv.symm s = upperClosure s.val := rfl

/-- The order on upper sets (reverse inclusion) in terms of their minimal elements: `u ≤ v` iff
every minimal element of `v` lies above a minimal element of `u`. -/
theorem le_iff_minimals {u v : UpperSet α} :
    u ≤ v ↔ ∀ y ∈ minimals v, ∃ x ∈ minimals u, x ≤ y := by
  constructor
  · intro huv y hy
    have : y ∈ u := huv hy.prop
    obtain ⟨b, hby, hb⟩ := exists_minimal_le_of_wellFoundedLT (· ∈ u) y this
    exact ⟨b, hb, hby⟩
  · intro h y hy
    obtain ⟨b, hby, hb⟩ := exists_minimal_le_of_wellFoundedLT (· ∈ v) y hy
    obtain ⟨x, hx, hxb⟩ := h b hb
    exact u.upper (hxb.trans hby) hx.prop

end WellFoundedLT

section WellFoundedGT

variable [WellFoundedGT α]

/-- In a conversely well-founded order, a lower set is the lower closure of its maximal
elements. -/
theorem lowerClosure_maximals (l : LowerSet α) : lowerClosure (maximals l) = l := by
  ext x
  rw [SetLike.mem_coe, mem_lowerClosure]
  constructor
  · rintro ⟨a, ha, hxa⟩
    exact l.lower hxa ha.prop
  · intro hx
    obtain ⟨b, hxb, hb⟩ := exists_maximal_ge_of_wellFoundedGT (· ∈ l) x hx
    exact ⟨b, hb, hxb⟩

/-- **Lower sets correspond to antichains** in a conversely well-founded partial order. -/
def lowerSetEquiv : LowerSet α ≃ {s : Set α // IsAntichain (· ≤ ·) s} where
  toFun l := ⟨maximals l, isAntichain_maximals l⟩
  invFun s := lowerClosure s.val
  left_inv := lowerClosure_maximals
  right_inv s := Subtype.ext (maximals_lowerClosure s.property)

end WellFoundedGT

/-- In a finite poset there are as many upper sets as antichains. -/
theorem natCard_upperSet_eq [Finite α] :
    Nat.card (UpperSet α) = Nat.card {s : Set α // IsAntichain (· ≤ ·) s} :=
  Nat.card_congr upperSetEquiv

/-- In a finite poset there are as many lower sets as antichains. -/
theorem natCard_lowerSet_eq [Finite α] :
    Nat.card (LowerSet α) = Nat.card {s : Set α // IsAntichain (· ≤ ·) s} :=
  Nat.card_congr lowerSetEquiv

/-- In a finite poset there are as many upper sets as lower sets. -/
theorem natCard_upperSet_eq_lowerSet [Finite α] :
    Nat.card (UpperSet α) = Nat.card (LowerSet α) := by
  rw [natCard_upperSet_eq, natCard_lowerSet_eq]

end UpperAntichain
