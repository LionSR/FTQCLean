/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.LocalCorners

/-!
# Each triangle corner must occur at another data site

A repeated pair is unavailable to a triangle if it is itself a
two-bit syndrome on another clean site. This exclusion improves
the supply at a site of load four from five to four. It is needed
to price the cube construction sharply.
-/

open Finset

namespace Symp.Checks.Corners

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

/-- Pairs across two local Pauli classes, excluding those already
used as two-bit labels on this clean site. -/
def sources (U : Finset ι) (i : ι) (A B : Finset κ) : Finset (Finset κ) :=
  if i ∈ U ∧ #A + #B ≤ 2 then ∅ else (A ×ˢ B).image fun p => {p.1, p.2}

theorem sources_card (U : Finset ι) (i : ι) (A B : Finset κ) :
    #(sources U i A B) ≤ if i ∈ U ∧ #A + #B ≤ 2 then 0 else #A * #B := by
  unfold sources
  split
  · simp
  exact card_image_le.trans_eq (card_product _ _)

theorem mem_sources {U : Finset ι} {i : ι} {A B : Finset κ} {j k : κ}
    (hj : j ∈ A) (hk : k ∈ B) (he : i ∈ U → {j, k} ≠ A ∪ B) : {j, k} ∈ sources U i A B := by
  unfold sources
  split
  · rename_i h
    obtain ⟨hi, hs⟩ := h
    have ha := card_pos.mpr (show A.Nonempty from ⟨j, hj⟩)
    have hb := card_pos.mpr (show B.Nonempty from ⟨k, hk⟩)
    have he₁ := eq_of_subset_of_card_le (singleton_subset_iff.mpr hj)
      (show #A ≤ #({j} : Finset κ) by rw [card_singleton]; omega)
    have he₂ := eq_of_subset_of_card_le (singleton_subset_iff.mpr hk)
      (show #B ≤ #({k} : Finset κ) by rw [card_singleton]; omega)
    exact (he hi (by rw [← he₁, ← he₂, singleton_union])).elim
  exact mem_image.mpr ⟨(j, k), mem_product.mpr ⟨hj, hk⟩, rfl⟩

theorem pair_flip {j k : κ} : ({j, k} : Finset κ) = {k, j} := by
  ext
  simp only [mem_insert, mem_singleton, or_comm]

variable [Fintype κ] {g : κ → Symp ι F2} {U : Finset ι} {i : ι}

def supply (g : κ → Symp ι F2) (U : Finset ι) (i : ι) :=
  sources U i (xr g i) (yr g i) ∪ sources U i (zr g i) (yr g i) ∪
    sources U i (xr g i) (zr g i)

omit [DecidableEq ι] [DecidableEq κ] in
private theorem kinds {j k : κ} (hc : cross g i j k ≠ 0) :
    j ∈ xr g i ∧ k ∈ yr g i ∨ k ∈ xr g i ∧ j ∈ yr g i ∨
    j ∈ zr g i ∧ k ∈ yr g i ∨ k ∈ zr g i ∧ j ∈ yr g i ∨
    j ∈ xr g i ∧ k ∈ zr g i ∨ k ∈ xr g i ∧ j ∈ zr g i := by
  rcases F2.eq_zero_or_eq_one (g j (.inl i)) with hx | hx <;>
    rcases F2.eq_zero_or_eq_one (g j (.inr i)) with hz | hz <;>
    rcases F2.eq_zero_or_eq_one (g k (.inl i)) with hu | hu <;>
    rcases F2.eq_zero_or_eq_one (g k (.inr i)) with hv | hv <;>
    simp [cross, xr, yr, zr, hx, hz, hu, hv, F2.add_self] at hc ⊢

theorem supplied {j k : κ} (hc : cross g i j k ≠ 0)
    (he : i ∈ U → ∀ t, {j, k} ≠ labels g (i, t)) : {j, k} ∈ supply g U i := by
  have ha (hi : i ∈ U) (t) : {k, j} ≠ labels g (i, t) := by rw [pair_flip]; exact he hi t
  simp only [supply, mem_union]
  rcases kinds hc with h | h | h | h | h | h
  · exact Or.inl (Or.inl (mem_sources h.1 h.2 (fun hi => by rw [← x_label]; exact he hi 0)))
  · rw [pair_flip]
    exact Or.inl (Or.inl (mem_sources h.1 h.2 (fun hi => by rw [← x_label]; exact ha hi 0)))
  · exact Or.inl (Or.inr (mem_sources h.1 h.2 (fun hi => by rw [← z_label]; exact he hi 1)))
  · rw [pair_flip]
    exact Or.inl (Or.inr (mem_sources h.1 h.2 (fun hi => by rw [← z_label]; exact ha hi 1)))
  · exact Or.inr (mem_sources h.1 h.2 (fun hi => by rw [← y_label]; exact he hi 2))
  rw [pair_flip]
  exact Or.inr (mem_sources h.1 h.2 (fun hi => by rw [← y_label]; exact ha hi 2))

variable [Fintype ι]

/-- Clean sites with exactly three incident rows. -/
def triangles (g : κ → Symp ι F2) (U : Finset ι) : Finset ι :=
  U.filter fun i => siteLoad g i = 3

/-- **Charging triangle labels.** Commutation supplies a witness
away from each triangle. Distinctness prevents double charging.
An exceptional site is allowed to supply all its corners. -/
theorem charge_union (hu : Clean g U) (ho : ∀ j k, form (g j) (g k) = 0) :
    3 * #(triangles g U) ≤ #(univ.biUnion (supply g U)) := by
  let T := triangles g U ×ˢ (univ : Finset (Fin 3))
  have ht : #(T.image (labels g)) = 3 * #(triangles g U) := by
    rw [card_image_of_injOn]
    · simp [T, mul_comm]
    exact fun p hp q hq he => hu.unique p q (mem_filter.mp (mem_product.mp hp).1).1
      (mem_filter.mp (mem_product.mp hq).1).1 he
  have hh : T.image (labels g) ⊆ univ.biUnion (supply g U) := by
    intro x hx
    obtain ⟨⟨i, t⟩, h, rfl⟩ := mem_image.mp hx
    obtain ⟨hi, hl⟩ := mem_filter.mp (mem_product.mp h).1
    obtain ⟨j, k, he, hc⟩ := triangle_pair hu hi hl t
    obtain ⟨a, ha, ha'⟩ := another g ho hc
    rw [he]
    refine mem_biUnion.mpr ⟨a, mem_univ _, supplied ha' fun haU u h' => ?_⟩
    exact ha (Prod.mk.inj (hu.unique _ _ hi haU (he.trans h'))).1.symm
  rw [← ht]
  exact card_le_card hh

/-- Charging each supplying site separately. -/
theorem charge (hu : Clean g U) (ho : ∀ j k, form (g j) (g k) = 0) :
    3 * #(triangles g U) ≤ ∑ i, #(supply g U i) :=
  (charge_union hu ho).trans card_biUnion_le

end Symp.Checks.Corners
