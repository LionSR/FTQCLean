/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Combinatorics.Enumerative.Bell
import Mathlib.Order.Partition.Finpartition
import Mathlib.Data.Nat.Choose.Sum

/-!
# Bell numbers count set partitions

`Mathlib.Combinatorics.Enumerative.Bell` defines `Nat.bell` by the recurrence
`B (n+1) = ∑ᵢ C(n, i) B (n - i)`, and leaves as a TODO the proof that it counts partitions. We
prove that `Nat.bell #s` is the number of `Finpartition`s of a finset `s`.

For `a ∉ s`, a partition of `insert a s` is determined by the block `insert a T` containing `a`
(with `T ⊆ s`) together with a partition of `s \ T`. The maps `glue` (add the block via
`Finpartition.extend`) and `cut` (remove it via `Finpartition.avoid`) are mutually inverse on the
fibre over `T`.

* `BellPartitions.card_insert` : `#Part(insert a s) = ∑_{T ⊆ s} #Part(s \ T)`.
* `BellPartitions.card_finpartition` : `#Part(s) = B_{#s}`.
* `BellPartitions.card_finpartition_fin` : `Fin n` has `Bₙ` partitions.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Vol. 1, 2nd ed., CUP (2012), §1.9.
-/

open Finset

namespace BellPartitions

variable {α : Type*} [DecidableEq α]

section Fiber

variable {a : α} {s T : Finset α}

theorem disjoint_insert (ha : a ∉ s) : Disjoint (s \ T) (insert a T) := by
  rw [Finset.disjoint_left]
  intro x hx hx'
  rw [mem_sdiff] at hx
  rcases mem_insert.mp hx' with rfl | h
  · exact ha hx.1
  · exact hx.2 h

theorem sup_insert_eq (hT : T ⊆ s) : s \ T ⊔ insert a T = insert a s := by
  ext x
  simp only [sup_eq_union, mem_union, mem_sdiff, mem_insert]
  constructor
  · rintro (⟨h, -⟩ | rfl | h)
    · exact Or.inr h
    · exact Or.inl rfl
    · exact Or.inr (hT h)
  · rintro (rfl | h)
    · exact Or.inr (Or.inl rfl)
    · by_cases hx : x ∈ T
      · exact Or.inr (Or.inr hx)
      · exact Or.inl ⟨h, hx⟩

theorem sdiff_insert_eq (ha : a ∉ s) : insert a s \ insert a T = s \ T := by
  ext x
  simp only [mem_sdiff, mem_insert, not_or]
  constructor
  · rintro ⟨rfl | h, h1, h2⟩
    · exact absurd rfl h1
    · exact ⟨h, h2⟩
  · rintro ⟨h, h2⟩
    exact ⟨Or.inr h, fun h' => ha (h' ▸ h), h2⟩

/-- Adjoin the block `insert a T` to a partition of `s \ T`. -/
def glue (ha : a ∉ s) (hT : T ⊆ s) (Q : Finpartition (s \ T)) : Finpartition (insert a s) :=
  Q.extend (b := insert a T) (insert_nonempty a T).ne_empty (disjoint_insert ha)
    (sup_insert_eq hT)

/-- Remove the block `insert a T`. -/
def cut (T : Finset α) (ha : a ∉ s) (P : Finpartition (insert a s)) : Finpartition (s \ T) :=
  (P.avoid (insert a T)).copy (sdiff_insert_eq ha)

theorem part_glue (ha : a ∉ s) (hT : T ⊆ s) (Q : Finpartition (s \ T)) :
    (glue ha hT Q).part a = insert a T :=
  Finpartition.part_eq_of_mem _ (by simp [glue]) (mem_insert_self a T)

theorem cut_glue (ha : a ∉ s) (hT : T ⊆ s) (Q : Finpartition (s \ T)) :
    cut T ha (glue ha hT Q) = Q := by
  ext c
  simp only [cut, glue, Finpartition.copy_parts, Finpartition.mem_avoid,
    Finpartition.extend_parts, mem_insert]
  constructor
  · rintro ⟨d, rfl | hd, hle, rfl⟩
    · exact absurd le_rfl hle
    · have hdis : Disjoint d (insert a T) :=
        (disjoint_insert ha).mono_left (Q.le hd)
      rw [hdis.sdiff_eq_left]
      exact hd
  · intro hc
    have hdis : Disjoint c (insert a T) := (disjoint_insert ha).mono_left (Q.le hc)
    refine ⟨c, Or.inr hc, fun hle => Q.ne_bot hc ?_, hdis.sdiff_eq_left⟩
    exact hdis.eq_bot_of_le hle

theorem glue_cut (ha : a ∉ s) (hT : T ⊆ s) {P : Finpartition (insert a s)}
    (hP : P.part a = insert a T) :
    glue ha hT (cut T ha P) = P := by
  have hB : insert a T ∈ P.parts := hP ▸ P.part_mem.mpr (mem_insert_self a s)
  ext c
  simp only [cut, glue, Finpartition.copy_parts, Finpartition.mem_avoid,
    Finpartition.extend_parts, mem_insert]
  constructor
  · rintro (rfl | ⟨d, hd, hle, rfl⟩)
    · exact hB
    · have hne : d ≠ insert a T := fun h => hle (h ▸ le_rfl)
      have hdis : Disjoint d (insert a T) := P.disjoint hd hB hne
      rw [hdis.sdiff_eq_left]
      exact hd
  · intro hc
    by_cases hcB : c = insert a T
    · exact Or.inl hcB
    · have hdis : Disjoint c (insert a T) := P.disjoint hc hB hcB
      refine Or.inr ⟨c, hc, fun hle => P.ne_bot hc (hdis.eq_bot_of_le hle), hdis.sdiff_eq_left⟩

end Fiber

theorem card_fiber {a : α} {s T : Finset α} (ha : a ∉ s) (hT : T ⊆ s) :
    #(univ.filter fun P : Finpartition (insert a s) => P.part a = insert a T) =
      Fintype.card (Finpartition (s \ T)) := by
  rw [← card_univ]
  refine card_nbij' (cut T ha) (glue ha hT) (fun P _ => mem_coe.mpr (mem_univ _))
    (fun Q _ => ?_) (fun P hP => ?_) (fun Q _ => cut_glue ha hT Q)
  · simp only [mem_coe, mem_filter, mem_univ, true_and]
    exact part_glue ha hT Q
  · simp only [mem_coe, mem_filter, mem_univ, true_and] at hP
    exact glue_cut ha hT hP

theorem card_insert {a : α} {s : Finset α} (ha : a ∉ s) :
    Fintype.card (Finpartition (insert a s)) =
      ∑ T ∈ s.powerset, Fintype.card (Finpartition (s \ T)) := by
  rw [← card_univ, card_eq_sum_card_fiberwise (f := fun P => (P.part a).erase a)
    (t := s.powerset) (fun P _ => ?_)]
  · refine sum_congr rfl fun T hT => ?_
    rw [← card_fiber ha (mem_powerset.mp hT)]
    congr 1
    refine filter_congr fun P _ => ?_
    have hmem : a ∈ P.part a := P.mem_part (mem_insert_self a s)
    constructor
    · intro h; rw [← h, insert_erase hmem]
    · intro h; rw [h, erase_insert (fun h' => ha (mem_powerset.mp hT h'))]
  · rw [coe_powerset, Set.mem_preimage, Set.mem_powerset_iff, coe_subset]
    intro x hx
    have hx' := P.part_subset a (mem_of_mem_erase hx)
    rcases mem_insert.mp hx' with rfl | h
    · exact absurd rfl (ne_of_mem_erase hx)
    · exact h

/-- **The Bell number `Bₙ` counts the partitions of an `n`-element set.** -/
theorem card_finpartition (s : Finset α) : Fintype.card (Finpartition s) = Nat.bell #s := by
  induction h : #s using Nat.strong_induction_on generalizing s with
  | _ n ih =>
    rcases s.eq_empty_or_nonempty with rfl | ⟨a, has⟩
    · subst h
      rw [card_empty, Nat.bell_zero]
      exact Fintype.card_unique (α := Finpartition (⊥ : Finset α))
    · set s' := s.erase a
      have ha : a ∉ s' := notMem_erase a s
      have hs : s = insert a s' := (insert_erase has).symm
      have hcard : #s' + 1 = n := by rw [← h, hs, Finset.card_insert_of_notMem ha]
      rw [hs, card_insert ha, ← hcard, Nat.bell_succ]
      have : ∀ T ∈ s'.powerset, Fintype.card (Finpartition (s' \ T)) = Nat.bell (#s' - #T) :=
        fun T hT => by
          rw [ih _ (by rw [card_sdiff_of_subset (mem_powerset.mp hT)]; omega) _ rfl,
            card_sdiff_of_subset (mem_powerset.mp hT)]
      rw [sum_congr rfl this, sum_powerset_apply_card (f := fun k => Nat.bell (#s' - k)),
        Nat.range_succ_eq_Iic]
      simp only [smul_eq_mul]

/-- `Bₙ` partitions of `Fin n`. -/
theorem card_finpartition_fin (n : ℕ) :
    Fintype.card (Finpartition (univ : Finset (Fin n))) = Nat.bell n := by
  rw [card_finpartition, card_univ, Fintype.card_fin]

end BellPartitions
