/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.TripartiteLatin.Panels.Concentrated

/-!
# Keeping any number of groups of four triangles

A shift pairs an index in each of the three parts. There are
four triangles with these indices, one per combination of two
copy bits. Their twelve edges can be returned to the two lists
in a balanced way, independently for each pair of indices.
-/

open Finset Function

set_option synthInstance.maxSize 512

namespace Symp.Checks.TripartiteLatin

open PairedLatin

namespace Shifts

open Split

abbrev Kept (q : ℕ) := Fin q × Bool × Bool
abbrev Returned (d : ℕ) := Fin d × Fin 3 × Bool

variable {q d l z : ℕ} (p : Fin q ⊕ Fin d ≃ Fin l × Fin z)

/-- The two copy bits are those of the first and third parts.
The second part uses their exclusive or. For each edge type
the side bit is the copy bit of the missing part. -/
def bits (i : Fin 3) (s b : Bool) : Bool × Bool :=
  ![(b, s ^^ b), (s, b), (b, s)] i

private theorem bits_inj : ∀ (i : Fin 3) (s b u v : Bool),
    bits i s b = bits i u v → s = u ∧ b = v := by decide

private def item (x : Fin q ⊕ Fin d) (v : Bool × Bool) : Tri l z :=
  ((v.1, (p x).1), (v.2, (p x).2))

private theorem item_eq {x y : Fin q ⊕ Fin d} {u v : Bool × Bool} :
    item p x u = item p y v ↔ x = y ∧ u = v := by
  constructor
  · intro h
    simp only [item, Prod.mk.injEq] at h
    exact ⟨p.injective (Prod.ext h.1.2 h.2.2), Prod.ext h.1.1 h.2.1⟩
  rintro ⟨rfl, rfl⟩
  rfl

def keep (r : Kept q) := item p (.inl r.1) r.2

def restore (s : Bool) (w : Returned d) : Tri l z × Fin 3 :=
  (item p (.inr w.1) (bits w.2.1 s w.2.2), w.2.1)

def distribute : (Bool × Returned d) ⊕ (Kept q × Fin 3) → Tri l z × Fin 3 :=
  Sum.elim (fun w => restore p w.1 w.2) (fun t => (keep p t.1, t.2))

theorem distribute_inj : Injective (distribute p) := by
  rintro (⟨s, i, a, b⟩ | ⟨⟨i, u⟩, a⟩) (⟨t, j, c, f⟩ | ⟨⟨j, v⟩, c⟩) h
  all_goals simp only [distribute, Sum.elim_inl, Sum.elim_inr, restore, keep, Prod.mk.injEq,
    item_eq, Sum.inl.injEq, Sum.inr.injEq, Sum.inl_ne_inr, Sum.inr_ne_inl,
    false_and] at h ⊢
  · obtain ⟨⟨rfl, he⟩, rfl⟩ := h
    obtain ⟨rfl, rfl⟩ := bits_inj _ _ _ _ _ he
    exact ⟨rfl, rfl, rfl, rfl⟩
  exact h

theorem distribute_bij : Bijective (distribute p) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨distribute_inj p, ?_⟩
  have hp := Fintype.card_congr p
  simp only [Returned, Kept, Tri, Split.Even, Fintype.card_prod, Fintype.card_sum,
    Fintype.card_fin, Fintype.card_bool] at hp ⊢
  nlinarith only [hp]

variable {a m c : ℕ} (e : Fin z ⊕ Fin m ≃ Fin l) (k : Fin z ⊕ Fin c ≃ Fin a)

def back (s : Bool) (w : Returned d) :=
  sides (triangle e k (restore p s w).1) (restore p s w).2

private def onEdge (v : V l a) (s : Bool) (w : Returned d) : ℕ :=
  if v ∈ ends (back p e k s w) then 1 else 0

private theorem per_pair (v : V l a) (j : Fin d) (i : Fin 3) :
    ∑ b, onEdge p e k v false (j, i, b) = ∑ b, onEdge p e k v true (j, i, b) := by
  rw [Fintype.sum_bool, Fintype.sum_bool]
  rcases v with h | ⟨_ | _, x⟩ <;> fin_cases i <;>
    simp [onEdge, ends, back, restore, item, bits, sides, triangle, right,
      add_comm]

theorem balanced (v : V l a) :
    (∑ w, if v ∈ ends (back p e k false w) then 1 else 0) =
      ∑ w, if v ∈ ends (back p e k true w) then 1 else 0 := by
  change ∑ w, onEdge p e k v false w = ∑ w, onEdge p e k v true w
  simp only [Returned, Fintype.sum_prod_type, per_pair]

end Shifts

end Symp.Checks.TripartiteLatin
