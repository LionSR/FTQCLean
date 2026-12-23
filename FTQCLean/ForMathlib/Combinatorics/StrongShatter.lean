/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Combinatorics.SetFamily.Shatter

/-!
# Strong shattering

`Mathlib.Combinatorics.SetFamily.Shatter` lists strong shattering as TODO. A family `𝒜` *strongly
shatters* (strongly traces) a set `s` if there is `t` disjoint from `s` such that the whole cube
`{t ∪ u | u ⊆ s}` lies in `𝒜`. Strongly shattered sets are shattered, and we prove the reverse
Pajor inequality of Bollobás–Radcliffe and Füredi–Quinn,

  `#(strongly shattered sets) ≤ #𝒜 ≤ #(shattered sets)`.

## Main results

* `StrongShatter.StronglyShatters.shatters`: strong shattering implies shattering.
* `StrongShatter.card_strongShatterer_le`: `#𝒜.strongShatterer ≤ #𝒜`.
* `StrongShatter.card_strongShatterer_le_card_shatterer`: the sandwich.

## References

* B. Bollobás, A. J. Radcliffe, *Defect Sauer results*, J. Combin. Theory Ser. A 72 (1995).
-/

open Finset

namespace StrongShatter

variable {α : Type*} [DecidableEq α] {𝒜 : Finset (Finset α)} {s t : Finset α} {a : α}

/-- `𝒜` strongly shatters `s` if some cube `{t ∪ u | u ⊆ s}` with `t` disjoint from `s` lies in
`𝒜`. -/
def StronglyShatters (𝒜 : Finset (Finset α)) (s : Finset α) : Prop :=
  ∃ t, Disjoint s t ∧ ∀ u ⊆ s, t ∪ u ∈ 𝒜

/-- Strong shattering implies shattering. -/
theorem StronglyShatters.shatters (h : StronglyShatters 𝒜 s) : 𝒜.Shatters s := by
  obtain ⟨t, hst, ht⟩ := h
  intro u hu
  refine ⟨t ∪ u, ht u hu, ?_⟩
  rw [inter_union_distrib_left, disjoint_iff_inter_eq_empty.1 hst, empty_union,
    inter_eq_right.2 hu]

theorem StronglyShatters.mono_right (h : StronglyShatters 𝒜 s) (hts : t ⊆ s) :
    StronglyShatters 𝒜 t := by
  obtain ⟨r, hsr, hr⟩ := h
  exact ⟨r, hsr.mono_left hts, fun u hu => hr u (hu.trans hts)⟩

theorem StronglyShatters.subset_sup (h : StronglyShatters 𝒜 s) : s ⊆ 𝒜.sup id := by
  obtain ⟨t, -, ht⟩ := h
  exact subset_union_right.trans (le_sup (f := id) (ht s Subset.rfl))

/-- The family of sets strongly shattered by `𝒜`. -/
noncomputable def strongShatterer (𝒜 : Finset (Finset α)) : Finset (Finset α) := by
  classical exact {s ∈ (𝒜.sup id).powerset | StronglyShatters 𝒜 s}

@[simp]
theorem mem_strongShatterer : s ∈ strongShatterer 𝒜 ↔ StronglyShatters 𝒜 s := by
  classical
  simp only [strongShatterer, mem_filter, mem_powerset]
  exact ⟨And.right, fun h => ⟨h.subset_sup, h⟩⟩

theorem strongShatterer_subset_shatterer : strongShatterer 𝒜 ⊆ 𝒜.shatterer := fun _ hs =>
  mem_shatterer.2 (mem_strongShatterer.1 hs).shatters

theorem isLowerSet_strongShatterer : IsLowerSet (strongShatterer 𝒜 : Set (Finset α)) :=
  fun _ _ hts hs => mem_strongShatterer.2 ((mem_strongShatterer.1 hs).mono_right hts)

theorem stronglyShatters_of_nonMember (h : StronglyShatters 𝒜 s) (ha : a ∈ s) :
    StronglyShatters (𝒜.nonMemberSubfamily a) (s.erase a) := by
  obtain ⟨t, hst, ht⟩ := h
  have hat : a ∉ t := disjoint_left.1 hst ha
  refine ⟨t, hst.mono_left (erase_subset _ _), fun u hu => ?_⟩
  rw [mem_nonMemberSubfamily]
  refine ⟨ht u (hu.trans (erase_subset _ _)), ?_⟩
  rw [mem_union, not_or]
  exact ⟨hat, fun h => (mem_erase.1 (hu h)).1 rfl⟩

theorem stronglyShatters_of_member (h : StronglyShatters 𝒜 s) (ha : a ∈ s) :
    StronglyShatters (𝒜.memberSubfamily a) (s.erase a) := by
  obtain ⟨t, hst, ht⟩ := h
  have hat : a ∉ t := disjoint_left.1 hst ha
  refine ⟨t, hst.mono_left (erase_subset _ _), fun u hu => ?_⟩
  have hau : a ∉ u := fun h => (mem_erase.1 (hu h)).1 rfl
  rw [mem_memberSubfamily, ← union_insert, mem_union, not_or]
  exact ⟨ht _ (insert_subset ha (hu.trans (erase_subset _ _))), hat, hau⟩

theorem stronglyShatters_of_notMem (h : StronglyShatters 𝒜 s) (ha : a ∉ s) :
    StronglyShatters (𝒜.memberSubfamily a) s ∨ StronglyShatters (𝒜.nonMemberSubfamily a) s := by
  obtain ⟨t, hst, ht⟩ := h
  by_cases hat : a ∈ t
  · left
    refine ⟨t.erase a, hst.mono_right (erase_subset _ _), fun u hu => ?_⟩
    have hau : a ∉ u := fun h => ha (hu h)
    rw [mem_memberSubfamily, ← insert_union, insert_erase hat, mem_union, not_or]
    exact ⟨ht u hu, notMem_erase _ _, hau⟩
  · right
    refine ⟨t, hst, fun u hu => ?_⟩
    rw [mem_nonMemberSubfamily, mem_union, not_or]
    exact ⟨ht u hu, hat, fun h => ha (hu h)⟩

theorem strongShatterer_empty : strongShatterer (∅ : Finset (Finset α)) = ∅ := by
  ext s
  simp only [mem_strongShatterer, notMem_empty, iff_false]
  rintro ⟨t, -, ht⟩
  exact notMem_empty _ (ht ∅ (empty_subset _))

theorem strongShatterer_singleton_empty :
    strongShatterer ({∅} : Finset (Finset α)) ⊆ {∅} := by
  intro s hs
  obtain ⟨t, -, ht⟩ := mem_strongShatterer.1 hs
  have := ht s Subset.rfl
  rw [mem_singleton, union_eq_empty] at this
  rw [mem_singleton]
  exact this.2

/-- The **reverse Pajor inequality** (Bollobás–Radcliffe): a family strongly shatters at most as
many sets as it has members. -/
theorem card_strongShatterer_le (𝒜 : Finset (Finset α)) : #(strongShatterer 𝒜) ≤ #𝒜 := by
  refine memberFamily_induction_on 𝒜 ?_ ?_ ?_
  · simp [strongShatterer_empty]
  · exact (card_le_card strongShatterer_singleton_empty).trans (by simp)
  intro a 𝒜 ih₀ ih₁
  set ℳ := strongShatterer (𝒜.memberSubfamily a)
  set 𝒩 := strongShatterer (𝒜.nonMemberSubfamily a)
  set X := {s ∈ strongShatterer 𝒜 | a ∉ s}
  set Y := {s ∈ strongShatterer 𝒜 | a ∈ s}
  have hX : X ⊆ ℳ ∪ 𝒩 := by
    intro s hs
    rw [mem_filter, mem_strongShatterer] at hs
    rw [mem_union, mem_strongShatterer, mem_strongShatterer]
    exact stronglyShatters_of_notMem hs.1 hs.2
  have hY : Y.image (·.erase a) ⊆ ℳ ∩ 𝒩 := by
    intro s hs
    obtain ⟨r, hr, rfl⟩ := mem_image.1 hs
    rw [mem_filter, mem_strongShatterer] at hr
    rw [mem_inter, mem_strongShatterer, mem_strongShatterer]
    exact ⟨stronglyShatters_of_member hr.1 hr.2, stronglyShatters_of_nonMember hr.1 hr.2⟩
  have hYcard : #(Y.image (·.erase a)) = #Y := by
    apply card_image_of_injOn
    intro r hr r' hr' h
    have h1 := (mem_filter.1 hr).2
    have h2 := (mem_filter.1 hr').2
    simp only at h
    rw [← insert_erase h1, ← insert_erase h2, h]
  calc #(strongShatterer 𝒜) = #X + #Y := (card_filter_add_card_filter_not _).symm.trans
        (add_comm _ _)
    _ ≤ #(ℳ ∪ 𝒩) + #(ℳ ∩ 𝒩) := Nat.add_le_add (card_le_card hX) (hYcard ▸ card_le_card hY)
    _ = #ℳ + #𝒩 := card_union_add_card_inter _ _
    _ ≤ #(𝒜.memberSubfamily a) + #(𝒜.nonMemberSubfamily a) := Nat.add_le_add ih₁ ih₀
    _ = #𝒜 := card_memberSubfamily_add_card_nonMemberSubfamily a 𝒜

/-- **Sandwich theorem**: `#(strongly shattered sets) ≤ #𝒜 ≤ #(shattered sets)`. -/
theorem card_strongShatterer_le_card_shatterer (𝒜 : Finset (Finset α)) :
    #(strongShatterer 𝒜) ≤ #𝒜 ∧ #𝒜 ≤ #𝒜.shatterer :=
  ⟨card_strongShatterer_le 𝒜, card_le_card_shatterer 𝒜⟩

end StrongShatter
