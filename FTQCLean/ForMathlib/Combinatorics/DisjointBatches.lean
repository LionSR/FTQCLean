/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Combinatorics.DisjointSwap
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

/-!
# Packing sets into disjoint rows

There are `q` slots per row and a set already present on each
row. When sets have size at most `m` and each element occurs
at most `c` times in each collection, more than `4mc` rows
suffice to make each row disjoint by permuting the slots.
This bound is independent of `q`.
-/

open Finset

namespace DisjointBatches

variable {I V : Type*} [DecidableEq V] {q m c : ℕ}
  (X : I → Finset V) (E : Fin q × I → Finset V)

variable [Fintype I]

private theorem conflicts {U : Type*} [Fintype U] (s : Finset V) (Z : U → Finset V)
    (h : ∀ v, #(univ.filter fun i => v ∈ Z i) ≤ c) :
    #(univ.filter fun i => ¬ Disjoint s (Z i)) ≤ #s * c := by
  classical
  have hs : (univ.filter fun i => ¬ Disjoint s (Z i)) ⊆
      s.biUnion (fun v => univ.filter fun i => v ∈ Z i) := by
    intro i hi
    obtain ⟨v, hv, he⟩ := not_disjoint_iff.mp (mem_filter.mp hi).2
    exact mem_biUnion.mpr ⟨v, hv, mem_filter.mpr ⟨mem_univ _, he⟩⟩
  exact (card_le_card hs).trans (card_biUnion_le.trans
    ((sum_le_sum fun v _ => h v).trans_eq (by simp)))

variable (hx : ∀ i, #(X i) ≤ m) (he : ∀ j, #(E j) = m)
  (hc : ∀ v, #(univ.filter fun i => v ∈ X i) ≤ c)
  (hb : ∀ v, #(univ.filter fun j => v ∈ E j) ≤ c)

private theorem perm_count (f : Equiv.Perm (Fin q × I)) (v : V) :
    #(univ.filter fun j => v ∈ E (f j)) = #(univ.filter fun j => v ∈ E j) := by
  rw [card_filter, card_filter]
  exact Fintype.sum_equiv f _ _ fun _ => rfl

include hc hb in
private theorem frequency (f : Equiv.Perm (Fin q × I)) (v : V) :
    #(univ.filter fun i => v ∈ row X E f i) ≤ 2 * c := by
  classical
  have hs : (univ.filter fun i => v ∈ row X E f i) ⊆
      (univ.filter fun i => v ∈ X i) ∪ (univ.filter fun j => v ∈ E (f j)).image Prod.snd := by
    intro i hi
    rcases mem_union.mp (mem_filter.mp hi).2 with h | h
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, h⟩)
    obtain ⟨r, _, hr⟩ := mem_biUnion.mp h
    exact mem_union_right _ (mem_image.mpr ⟨(r, i), mem_filter.mpr ⟨mem_univ _, hr⟩, rfl⟩)
  exact (card_le_card hs).trans ((card_union_le _ _).trans
    ((Nat.add_le_add (hc v) (card_image_le.trans ((perm_count E f v).le.trans (hb v)))).trans_eq
      (two_mul c).symm))

include hx he hc hb in
private theorem full (hn : q = 0 ∨ 4 * m * c < Fintype.card I) :
    ∃ f, Valid X E univ f := by
  classical
  apply of_exchange
  intro f a
  have hq := a.1.isLt
  have hn := hn.resolve_left (by omega)
  have hr : #(row X E f a.2) ≤ 2 * q * m := by
    refine (card_union_le _ _).trans ((Nat.add_le_add (hx _)
      (card_biUnion_le.trans (sum_le_sum fun r _ => (he (f (r, a.2))).le))).trans ?_)
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id]
    nlinarith only [Nat.mul_le_mul_right m (show 1 ≤ q by omega)]
  let A := univ.filter fun j => ¬ Disjoint (row X E f a.2) (E (f j))
  let B := univ.filter fun i => ¬ Disjoint (E (f a)) (row X E f i)
  have ha : #A ≤ 2 * q * m * c := (conflicts (row X E f a.2) (fun j => E (f j))
    (fun v => (perm_count E f v).le.trans (hb v))).trans (Nat.mul_le_mul_right _ hr)
  have hb' : #B ≤ m * (2 * c) := (conflicts (E (f a)) _ (frequency X E hc hb f)).trans_eq
    (by rw [he])
  have hu : #(A ∪ univ ×ˢ B) < #(univ : Finset (Fin q × I)) := by
    apply lt_of_le_of_lt (card_union_le _ _)
    rw [card_product, card_univ, card_univ, Fintype.card_prod, Fintype.card_fin]
    nlinarith only [ha, Nat.mul_le_mul_left q hb',
      Nat.mul_lt_mul_of_pos_left hn (show 0 < q by omega)]
  obtain ⟨b, _, h⟩ := exists_mem_notMem_of_card_lt_card hu
  simp only [mem_union, A, B, mem_product, mem_filter, mem_univ, true_and, not_or, not_not] at h
  exact ⟨b, h.1, h.2.symm⟩

include hx he hc hb in
/-- Place all sets. Each row gains precisely `qm` elements and
the total multiplicity of each element is preserved. -/
theorem pack (hn : q = 0 ∨ 4 * m * c < Fintype.card I) :
    ∃ (f : Equiv.Perm (Fin q × I)) (Y : I → Finset V),
      (∀ i, #(Y i) = #(X i) + m * q) ∧
      (∀ v, #(univ.filter fun i => v ∈ Y i) = #(univ.filter fun i => v ∈ X i) +
        #(univ.filter fun j => v ∈ E j)) ∧
      ∀ i v, v ∈ Y i ↔ v ∈ X i ∨ ∃ r, v ∈ E (f (r, i)) := by
  obtain ⟨f, hf⟩ := full X E hx he hc hb hn
  have hd (i) : Disjoint (X i) (univ.biUnion fun r => E (f (r, i))) :=
    (disjoint_biUnion_right _ _ _).mpr fun r _ => (hf (r, i) (mem_univ _)).1
  have hp (i) : (↑(univ : Finset (Fin q)) : Set (Fin q)).PairwiseDisjoint
      (fun r => E (f (r, i))) := by
    intro r _ s _ h
    exact (hf (r, i) (mem_univ _)).2 (s, i) (mem_univ _) rfl (by simpa using h)
  refine ⟨f, row X E f, ?_, ?_, fun i v => by simp [row]⟩
  · intro i
    rw [row, card_union_of_disjoint (hd i), card_biUnion (hp i)]
    simp [he, mul_comm]
  intro v
  have hs (i) : (if v ∈ row X E f i then 1 else 0) = (if v ∈ X i then 1 else 0) +
      ∑ r, if v ∈ E (f (r, i)) then 1 else 0 := by
    have ht := sum_union (f := fun x => if v = x then 1 else 0) (hd i)
    rw [sum_biUnion (hp i)] at ht
    simpa [row] using ht
  rw [← perm_count E f, card_filter, card_filter, card_filter, Fintype.sum_prod_type_right]
  simp only [hs, sum_add_distrib]

end DisjointBatches
