/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Find

/-!
# Teaching dimension

A *teaching set* for a hypothesis `h` in a finite class `H` of functions `X → Y` is a set
`T ⊆ X` of examples on which `h` is the only member of `H` consistent with `h`'s labels.
A teacher who shows `T` together with the labels of `h` lets any consistent learner identify
`h` exactly.  The *teaching dimension* of `H` is the worst-case size of a smallest teaching
set (Goldman–Kearns).

## Main results

* `Teaches.superset`, `Teaches.anti`: monotonicity in the set and in the class.
* `exists_teaches_card_le`: every `h` has a teaching set of size `≤ |H| - 1`
  (one distinguishing example per competitor).
* `td`, `TD`, `TD_le`: the teaching dimension satisfies `TD H ≤ |H| - 1`.
* `card_le_of_td_le`: if every `h ∈ H` is taught by `≤ t` examples then
  `|H| ≤ |Y| ^ t · #{T ⊆ X : |T| ≤ t}`, since `h ↦ (T_h, h|_{T_h})` is injective.
-/

open Finset

namespace Teaching

variable {X Y : Type*}

/-- `T` teaches `h` within `H`: every `g ∈ H` agreeing with `h` on `T` equals `h`. -/
def Teaches (H : Finset (X → Y)) (h : X → Y) (T : Finset X) : Prop :=
  ∀ g ∈ H, (∀ x ∈ T, g x = h x) → g = h

/-- Adding examples keeps a teaching set a teaching set. -/
theorem Teaches.superset {H : Finset (X → Y)} {h : X → Y} {T T' : Finset X} (hT : T ⊆ T')
    (ht : Teaches H h T) : Teaches H h T' :=
  fun g hg he => ht g hg fun x hx => he x (hT hx)

/-- A teaching set in a class is a teaching set in every subclass. -/
theorem Teaches.anti {H H' : Finset (X → Y)} (hH : H' ⊆ H) {h : X → Y} {T : Finset X}
    (ht : Teaches H h T) : Teaches H' h T :=
  fun g hg he => ht g (hH hg) he

/-- On a finite domain the whole domain teaches every hypothesis. -/
theorem teaches_univ [Fintype X] (H : Finset (X → Y)) (h : X → Y) : Teaches H h univ :=
  fun _ _ he => funext fun x => he x (mem_univ x)

/-- **One example per competitor.**  Every hypothesis has a teaching set with at most
`|H \ {h}|` examples. -/
theorem exists_teaches_card_le (H : Finset (X → Y)) {h : X → Y} (hh : h ∈ H) :
    ∃ T : Finset X, Teaches H h T ∧ T.card ≤ H.card - 1 := by
  classical
  rw [← card_erase_of_mem hh]
  have hd : ∀ g ∈ H.erase h, ∃ x, g x ≠ h x := fun g hg =>
    Function.ne_iff.1 (ne_of_mem_erase hg)
  choose d hd using hd
  refine ⟨(H.erase h).attach.image fun g => d g.val g.property, fun g hg he => ?_, ?_⟩
  · by_contra hne
    have hge : g ∈ H.erase h := mem_erase.2 ⟨hne, hg⟩
    exact hd g hge (he _ (mem_image.2 ⟨⟨g, hge⟩, mem_attach _ _, rfl⟩))
  · exact card_image_le.trans (card_attach).le

section Dim

variable [Fintype X]

open Classical in
/-- The teaching dimension of `h` in `H`: the size of a smallest teaching set. -/
noncomputable def td (H : Finset (X → Y)) (h : X → Y) : ℕ :=
  Nat.find (⟨_, univ, rfl, teaches_univ H h⟩ :
    ∃ k, ∃ T : Finset X, T.card = k ∧ Teaches H h T)

theorem exists_teaches_td (H : Finset (X → Y)) (h : X → Y) :
    ∃ T : Finset X, T.card = td H h ∧ Teaches H h T := by
  classical
  unfold td
  convert Nat.find_spec (⟨_, univ, rfl, teaches_univ H h⟩ :
    ∃ k, ∃ T : Finset X, T.card = k ∧ Teaches H h T)

theorem td_le_card {H : Finset (X → Y)} {h : X → Y} {T : Finset X} (ht : Teaches H h T) :
    td H h ≤ T.card := by
  classical
  unfold td
  convert Nat.find_min' (⟨_, univ, rfl, teaches_univ H h⟩ :
    ∃ k, ∃ T : Finset X, T.card = k ∧ Teaches H h T) ⟨T, rfl, ht⟩

theorem td_le_card_sub_one {H : Finset (X → Y)} {h : X → Y} (hh : h ∈ H) :
    td H h ≤ H.card - 1 := by
  obtain ⟨T, ht, hc⟩ := exists_teaches_card_le H hh
  exact (td_le_card ht).trans hc

/-- Teaching is easier in a smaller class. -/
theorem td_anti {H H' : Finset (X → Y)} (hH : H' ⊆ H) (h : X → Y) : td H' h ≤ td H h := by
  obtain ⟨T, hc, ht⟩ := exists_teaches_td H h
  exact (td_le_card (ht.anti hH)).trans hc.le

/-- The teaching dimension of the class: the worst case over its members. -/
noncomputable def TD (H : Finset (X → Y)) : ℕ := H.sup (td H)

theorem td_le_TD {H : Finset (X → Y)} {h : X → Y} (hh : h ∈ H) : td H h ≤ TD H :=
  le_sup (f := td H) hh

/-- **`TD H ≤ |H| - 1`.** -/
theorem TD_le (H : Finset (X → Y)) : TD H ≤ H.card - 1 :=
  Finset.sup_le fun _ hh => td_le_card_sub_one hh

/-- **Counting bound.**  If every member of `H` is taught by at most `t` examples, then
`|H| ≤ |Y| ^ t · #{T ⊆ X : |T| ≤ t}`: a teaching set together with the labels on it
determines the hypothesis. -/
theorem card_le_of_td_le [Fintype Y] [Nonempty Y] {H : Finset (X → Y)} {t : ℕ}
    (ht : ∀ h ∈ H, td H h ≤ t) :
    H.card ≤ Fintype.card Y ^ t * ((univ : Finset (Finset X)).filter (·.card ≤ t)).card := by
  classical
  choose tset htc hts using exists_teaches_td H
  refine (card_le_mul_card_image (f := tset) H _ fun T hTi => ?_).trans
    (Nat.mul_le_mul_left _ (card_le_card fun T hT => ?_))
  · -- a fiber injects into the labellings of `T`
    calc (H.filter fun g => tset g = T).card
        ≤ (univ : Finset (T → Y)).card := by
          refine card_le_card_of_injOn (fun g (x : T) => g x) (fun _ _ => mem_univ _) ?_
          intro g hg g' hg' he
          have hg := mem_filter.1 hg
          have hg' := mem_filter.1 hg'
          refine (hts g g' hg'.1 fun x hx => ?_).symm
          rw [hg.2] at hx
          exact (congrFun he ⟨x, hx⟩).symm
      _ = Fintype.card Y ^ T.card := by rw [card_univ, Fintype.card_fun, Fintype.card_coe]
      _ ≤ Fintype.card Y ^ t := by
          obtain ⟨g, hg, rfl⟩ := mem_image.1 hTi
          exact Nat.pow_le_pow_right Fintype.card_pos ((htc g).le.trans (ht g hg))
  · obtain ⟨g, hg, rfl⟩ := mem_image.1 hT
    exact mem_filter.2 ⟨mem_univ _, (htc g).le.trans (ht g hg)⟩

end Dim

end Teaching
