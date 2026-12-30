/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CleanSites

/-!
# The three Pauli types on a data site

A corner consists of two locally anticommuting rows. With only
three incidences and no singleton columns, all three pairs are
corners and each corner occurs as a two-bit syndrome label.
-/

open Finset

namespace Symp.Checks.Corners

variable {ι κ : Type*} (g : κ → Symp ι F2)

/-- Contribution of a single site to the commutator. -/
def cross (i : ι) (j k : κ) : F2 :=
  g j (.inl i) * g k (.inr i) + g k (.inl i) * g j (.inr i)

theorem another [Fintype ι] (ho : ∀ j k, form (g j) (g k) = 0)
    {i : ι} {j k : κ} (hc : cross g i j k ≠ 0) :
    ∃ a, a ≠ i ∧ cross g a j k ≠ 0 := by
  classical
  by_contra! hh
  have h : ∑ a, cross g a j k = 0 := by
    simpa only [cross, form_eq_add, dotProduct, ← sum_add_distrib, x_apply, z_apply] using ho j k
  rw [sum_eq_single_of_mem i (mem_univ _) (fun a _ ha => hh a ha)] at h
  exact hc h

variable [Fintype κ]

def xr (i : ι) := univ.filter fun j => g j (.inl i) = 1 ∧ g j (.inr i) = 0

def zr (i : ι) := univ.filter fun j => g j (.inl i) = 0 ∧ g j (.inr i) = 1

def yr (i : ι) := univ.filter fun j => g j (.inl i) = 1 ∧ g j (.inr i) = 1

theorem x_label [DecidableEq κ] (i : ι) : labels g (i, 0) = xr g i ∪ yr g i := by
  ext j
  rcases F2.eq_zero_or_eq_one (g j (.inl i)) with hx | hx <;>
    rcases F2.eq_zero_or_eq_one (g j (.inr i)) with hz | hz <;>
    simp [labels, columns, triple, xr, yr, hx, hz]

theorem z_label [DecidableEq κ] (i : ι) : labels g (i, 1) = zr g i ∪ yr g i := by
  ext j
  rcases F2.eq_zero_or_eq_one (g j (.inl i)) with hx | hx <;>
    rcases F2.eq_zero_or_eq_one (g j (.inr i)) with hz | hz <;>
    simp [labels, columns, triple, zr, yr, hx, hz]

theorem y_label [DecidableEq κ] (i : ι) : labels g (i, 2) = xr g i ∪ zr g i := by
  ext j
  rcases F2.eq_zero_or_eq_one (g j (.inl i)) with hx | hx <;>
    rcases F2.eq_zero_or_eq_one (g j (.inr i)) with hz | hz <;>
    simp [labels, columns, triple, xr, zr, hx, hz, F2.add_self]

theorem xz (i : ι) : Disjoint (xr g i) (zr g i) :=
  disjoint_left.mpr fun _ h h' => one_ne_zero
    ((mem_filter.mp h).2.1.symm.trans (mem_filter.mp h').2.1)

theorem xy (i : ι) : Disjoint (xr g i) (yr g i) :=
  disjoint_left.mpr fun _ h h' => zero_ne_one
    ((mem_filter.mp h).2.2.symm.trans (mem_filter.mp h').2.2)

theorem zy (i : ι) : Disjoint (zr g i) (yr g i) :=
  disjoint_left.mpr fun _ h h' => zero_ne_one
    ((mem_filter.mp h).2.1.symm.trans (mem_filter.mp h').2.1)

variable [Fintype ι] [DecidableEq ι]

theorem count (i : ι) : siteLoad g i = #(xr g i) + #(zr g i) + #(yr g i) := by
  classical
  have hh : (∑ t, #(labels g (i, t))) = 2 * siteLoad g i := local_weight g i
  rw [Fin.sum_univ_three, x_label, z_label, y_label, card_union_of_disjoint (xy g i),
    card_union_of_disjoint (zy g i), card_union_of_disjoint (xz g i)] at hh
  omega

variable {g} {U : Finset ι} {i : ι}

omit [Fintype ι] [DecidableEq ι] in
theorem clean_sizes (hu : Clean g U) (hi : i ∈ U) :
    2 ≤ #(xr g i) + #(yr g i) ∧ 2 ≤ #(zr g i) + #(yr g i) ∧
    2 ≤ #(xr g i) + #(zr g i) := by
  classical
  rw [← card_union_of_disjoint (xy g i), ← card_union_of_disjoint (zy g i),
    ← card_union_of_disjoint (xz g i), ← x_label, ← z_label, ← y_label]
  exact ⟨hu.size _ hi _, hu.size _ hi _, hu.size _ hi _⟩

theorem clean_load (hu : Clean g U) (hi : i ∈ U) : 3 ≤ siteLoad g i := by
  rw [count]
  have := clean_sizes hu hi
  omega

theorem triangle (hu : Clean g U) (hi : i ∈ U) (hl : siteLoad g i = 3) :
    #(xr g i) = 1 ∧ #(zr g i) = 1 ∧ #(yr g i) = 1 := by
  rw [count] at hl
  have := clean_sizes hu hi
  omega

/-- The three label pairs have the same three vertices. -/
theorem triangle_vertices [DecidableEq κ] (hu : Clean g U) (hi : i ∈ U)
    (hl : siteLoad g i = 3) :
    ∃ a b c, labels g (i, 0) = {a, c} ∧ labels g (i, 1) = {b, c} ∧
      labels g (i, 2) = {a, b} ∧ cross g i a c ≠ 0 ∧ cross g i b c ≠ 0 ∧ cross g i a b ≠ 0 := by
  obtain ⟨hx, hz, hy⟩ := triangle hu hi hl
  obtain ⟨a, ha⟩ := card_eq_one.mp hx
  obtain ⟨b, hb⟩ := card_eq_one.mp hz
  obtain ⟨c, hc⟩ := card_eq_one.mp hy
  obtain ⟨ha₁, ha₂⟩ := (mem_filter.mp (show a ∈ xr g i by rw [ha]; simp)).2
  obtain ⟨hb₁, hb₂⟩ := (mem_filter.mp (show b ∈ zr g i by rw [hb]; simp)).2
  obtain ⟨hc₁, hc₂⟩ := (mem_filter.mp (show c ∈ yr g i by rw [hc]; simp)).2
  refine ⟨a, b, c, (x_label g i).trans (by rw [ha, hc, singleton_union]),
    (z_label g i).trans (by rw [hb, hc, singleton_union]),
    (y_label g i).trans (by rw [ha, hb, singleton_union]), ?_⟩
  simp [cross, ha₁, ha₂, hb₁, hb₂, hc₁, hc₂]

/-- Each label at such a site identifies a pair of locally
anticommuting rows. -/
theorem triangle_pair [DecidableEq κ] (hu : Clean g U) (hi : i ∈ U) (hl : siteLoad g i = 3)
    (t : Fin 3) :
    ∃ j k, labels g (i, t) = {j, k} ∧ cross g i j k ≠ 0 := by
  obtain ⟨a, b, c, hx, hz, hy, ha, hb, hc⟩ := triangle_vertices hu hi hl
  fin_cases t
  · exact ⟨a, c, hx, ha⟩
  · exact ⟨b, c, hz, hb⟩
  exact ⟨a, b, hy, hc⟩

end Symp.Checks.Corners
