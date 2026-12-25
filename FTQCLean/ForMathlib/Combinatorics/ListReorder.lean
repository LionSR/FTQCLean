/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.Algebra.Group.Commute.Defs

/-!
# Lists in different orders

* `List.prod_map_eq_of_perm_of_commute`: the product of a list does not change if factors that
  commute are exchanged.
* `List.pair_sublist_or`, `List.Nodup.not_pair_sublist_swap`: two elements of a list occur in
  exactly one order.
-/

namespace List

/-- **The product of a list does not change if factors that commute are exchanged.** Let `l₂` have
the elements of `l₁` in another order. If `f a` and `f b` do not commute and `a` comes before `b` in
`l₁`, let `a` come before `b` in `l₂`. Then the products are equal. -/
theorem prod_map_eq_of_perm_of_commute {α M : Type*} [Monoid M] (f : α → M) :
    ∀ {l₁ l₂ : List α}, l₁.Nodup → l₁.Perm l₂ →
      l₁.Pairwise (fun a b => Commute (f a) (f b) ∨ [a, b].Sublist l₂) →
        (l₁.map f).prod = (l₂.map f).prod := by
  classical
  intro l₁
  induction l₁ with
  | nil => intro l₂ _ h _; rw [h.symm.eq_nil]
  | cons a t ih =>
    intro l₂ hn hp hs
    obtain ⟨hat, hn⟩ := nodup_cons.1 hn
    obtain ⟨h1, h2⟩ := pairwise_cons.1 hs
    obtain ⟨u, v, rfl⟩ := append_of_mem (hp.mem_iff.1 mem_cons_self)
    have hp' : t.Perm (u ++ v) := (perm_cons a).1 (hp.trans perm_middle)
    have hau : a ∉ u := fun h => hat (hp'.mem_iff.2 (mem_append_left _ h))
    have hav : a ∉ v := fun h => hat (hp'.mem_iff.2 (mem_append_right _ h))
    have he : (u ++ a :: v).erase a = u ++ v := by
      rw [erase_append_right _ hau, erase_cons_head]
    have hc : ∀ b ∈ u, Commute (f a) (f b) := fun b hb =>
      (h1 b (hp'.mem_iff.2 (mem_append_left _ hb))).resolve_right fun h => by
        have h3 : a ∉ u ++ v := fun h => hat (hp'.mem_iff.2 h)
        have h4 : [a, b].Sublist (a :: v) := by
          obtain ⟨r, s, hrs, hr, hs⟩ := sublist_append_iff.1 h
          rcases r with - | ⟨c, r⟩
          · rw [nil_append] at hrs; exact hrs ▸ hs
          · rw [cons_append, cons.injEq] at hrs
            exact absurd (hr.subset (hrs.1 ▸ mem_cons_self)) hau
        have h5 : b ∈ v := (cons_sublist_cons.1 h4).subset mem_cons_self
        exact (nodup_append.1 (hp'.nodup_iff.1 hn)).2.2 b hb b h5 rfl
    have hu : Commute (f a) (u.map f).prod := by
      refine Commute.list_prod_right _ _ fun x hx => ?_
      obtain ⟨b, hb, rfl⟩ := mem_map.1 hx
      exact hc b hb
    rw [map_cons, prod_cons, ih hn hp' (pairwise_iff_forall_sublist.2 fun {b c} hbc => ?_),
      map_append, map_append, prod_append, prod_append, map_cons, prod_cons, ← mul_assoc, hu.eq,
      mul_assoc]
    refine (pairwise_iff_forall_sublist.1 h2 hbc).imp_right fun h => ?_
    have h3 := h.erase a
    rwa [he, erase_of_not_mem] at h3
    have h4 := hbc.subset
    simp only [mem_cons, not_mem_nil, or_false, not_or]
    exact ⟨fun h => hat (h ▸ h4 mem_cons_self), fun h => hat (h ▸ h4 (by simp))⟩

/-- Two different elements of a list occur in one of the two orders. -/
theorem pair_sublist_or {α : Type*} {w : List α} {a b : α} (ha : a ∈ w) (hb : b ∈ w)
    (hab : a ≠ b) : [a, b].Sublist w ∨ [b, a].Sublist w := by
  obtain ⟨u, v, rfl⟩ := append_of_mem ha
  rcases mem_append.1 hb with h | h
  · exact Or.inr ((singleton_sublist.2 h).append (singleton_sublist.2 mem_cons_self))
  · refine Or.inl ((Sublist.cons_cons a (singleton_sublist.2 ?_)).trans
      (sublist_append_right _ _))
    exact (mem_cons.1 h).resolve_left hab.symm

/-- In a list without repetition two elements do not occur in both orders. -/
theorem Nodup.not_pair_sublist_swap {α : Type*} {w : List α} (hw : w.Nodup) {a b : α}
    (h : [a, b].Sublist w) : ¬ [b, a].Sublist w := by
  intro h'
  have h1 := hw.sublist h
  induction w with
  | nil => cases h
  | cons c w ih =>
    obtain ⟨hc, hw⟩ := nodup_cons.1 hw
    rcases sublist_cons_iff.1 h with h3 | ⟨r, hr, h3⟩ <;>
      rcases sublist_cons_iff.1 h' with h4 | ⟨r', hr', h4⟩
    · exact ih hw h3 h4
    · cases hr'; exact hc (h3.subset (mem_cons_of_mem _ mem_cons_self))
    · cases hr; exact hc (h4.subset (mem_cons_of_mem _ mem_cons_self))
    · cases hr; cases hr'; simp at h1

end List
