/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Data.Fintype.EquivFin

/-!
# Lists, indices and filters of a finite type

## Main definitions

* `Fintype.trueSet`: the positions at which a Boolean word is `true`.
* `Fintype.fiber`, `Fintype.preimage`: the elements that a map sends to a point or into a set.
* `Fintype.univList`: all elements of a finite type, as a list.
* `Fintype.index`: the number of an element in the enumeration `Fintype.equivFin`.
* `Fin.succIf`: `t.succ` or `t.castSucc`, as a Boolean says.
-/

open Finset

namespace Fintype

variable {α β : Type*} [Fintype α]

/-- The positions at which the Boolean word `x` is `true`. -/
def trueSet (x : α → Bool) : Finset α := univ.filter fun i => x i = true

@[simp] theorem mem_trueSet {x : α → Bool} {i : α} : i ∈ trueSet x ↔ x i = true := by
  simp [trueSet]

/-- The fiber of `f` over `b`. -/
def fiber [DecidableEq β] (f : α → β) (b : β) : Finset α := univ.filter fun a => f a = b

@[simp] theorem mem_fiber [DecidableEq β] {f : α → β} {b : β} {a : α} :
    a ∈ fiber f b ↔ f a = b := by
  simp [fiber]

/-- The elements that `f` sends into `S`. -/
def preimage [DecidableEq β] (f : α → β) (S : Finset β) : Finset α := univ.filter fun a => f a ∈ S

@[simp] theorem mem_preimage [DecidableEq β] {f : α → β} {S : Finset β} {a : α} :
    a ∈ preimage f S ↔ f a ∈ S := by
  simp [preimage]

variable (α) in
/-- All elements of `α`, as a list. -/
noncomputable def univList : List α := (univ : Finset α).toList

@[simp] theorem mem_univList (a : α) : a ∈ univList α := mem_toList.2 (mem_univ a)

theorem nodup_univList : (univList α).Nodup := nodup_toList _

/-- The number of `a` in the enumeration `Fintype.equivFin α`. -/
noncomputable def index (a : α) : ℕ := (equivFin α a).val

theorem index_lt_card (a : α) : index a < card α := (equivFin α a).isLt

theorem index_injective : Function.Injective (index : α → ℕ) := fun _ _ h =>
  (equivFin α).injective (Fin.ext h)

end Fintype

/-- `t.succ` if `b`, and `t.castSucc` otherwise. -/
def Fin.succIf {n : ℕ} (t : Fin n) (b : Bool) : Fin (n + 1) := if b then t.succ else t.castSucc

theorem Fin.succIf_left_injective {n : ℕ} (b : Bool) :
    Function.Injective fun t : Fin n => Fin.succIf t b := by
  cases b
  · exact Fin.castSucc_injective n
  · exact Fin.succ_injective n
