/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.LDPC.Palette

/-!
# Incidence cost of a Pauli plane

A full qubit needs five incidences when one also counts a basis of short
syndrome directions. The cost rises to six at every site using only two
Pauli labels. Directions with unit syndrome are counted separately.
-/

open Finset

namespace CheckWeight

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
  {g : κ → Symp ι F2} {i : ι}

/-- Number of independent directions among the short syndrome columns. -/
def width (g : κ → Symp ι F2) (i : ι) : ℕ := min 2 (sparseAxes g i).card

private theorem one_le_width {a : Letter} (ha : a ≠ 0)
    (h : hammingNorm (column g i a) ≤ 2) : 1 ≤ width g i :=
  le_min (by decide) (card_pos.2 ⟨a, (mem_sparseAxes g).2 ⟨ha, h⟩⟩)

private theorem two_le_width {a b : Letter} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b)
    (h : hammingNorm (column g i a) ≤ 2)
    (h' : hammingNorm (column g i b) ≤ 2) : 2 ≤ width g i :=
  le_min le_rfl (Finset.Nontrivial.two_le_card
    ⟨a, (mem_sparseAxes g).2 ⟨ha, h⟩, b, (mem_sparseAxes g).2 ⟨hb, h'⟩, hab⟩)

theorem Full.five (h : Full g i) :
    5 ≤ degree g i + width g i + if degree g i = 2 then 1 else 0 := by
  have h₂ := h.two_le
  by_cases h₃ : degree g i ≤ 3
  · obtain ⟨a, b, ha, hb, hab, hfa, hfb⟩ := h.two_letters
    have := column_weight_add_frequency g ha i
    have := column_weight_add_frequency g hb i
    have := two_le_width ha hb hab (g := g) (i := i) (by omega) (by omega)
    split <;> omega
  by_cases h₄ : degree g i = 4
  · obtain ⟨a, ha, hf⟩ := exists_repeated h₄.ge
    have := column_weight_add_frequency g ha i
    have := one_le_width ha (g := g) (i := i) (by omega)
    omega
  omega

theorem Full.six (h : Full g i) (ht : i ∉ tricolored g) :
    6 ≤ degree g i + width g i + if (units g i).Nonempty then 2 else 0 := by
  have h₂ := h.two_le
  split
  · have := h.five
    split at this <;> omega
  rename_i hu
  obtain ⟨a, b, ha, hb, hab, hfa, hfb⟩ := h.two_letters
  have he : palette g i = {a, b} := by
    rw [mem_tricolored] at ht
    symm
    apply Finset.eq_of_subset_of_card_le
    · exact insert_subset (mem_filter.2 ⟨mem_axes.2 ha, hfa⟩)
        (singleton_subset_iff.2 (mem_filter.2 ⟨mem_axes.2 hb, hfb⟩))
    simp [hab]
    omega
  have hs := sum_palette g i
  rw [he, sum_insert (by simp [hab]), sum_singleton] at hs
  have hmin (c : Letter) (hc : c ≠ 0) : 2 ≤ hammingNorm (column g i c) := by
    have := hammingNorm_pos_iff.2 ((full_iff g i).1 h c hc)
    by_contra! h'
    exact hu ⟨c, (mem_units g).2 ⟨hc, by omega⟩⟩
  have ha' := hmin a ha
  have hb' := hmin b hb
  have := column_weight_add_frequency g ha i
  have := column_weight_add_frequency g hb i
  by_cases h₁ : hammingNorm (column g i a) ≤ 2
  · by_cases h₀ : hammingNorm (column g i b) ≤ 2
    · have := two_le_width ha hb hab h₁ h₀
      omega
    have := one_le_width ha h₁
    omega
  by_cases h₀ : hammingNorm (column g i b) ≤ 2
  · have := one_le_width hb h₀
    omega
  omega

/-- Set b to zero for an unrestricted count or to one for a sharper count
with a separate penalty for sites using all three Pauli labels. -/
theorem Full.incidence {b : ℕ} (h : Full g i) (hb : b ≤ 1) :
    5 + b ≤ degree g i + width g i +
      (1 + b) * (if (units g i).Nonempty then 1 else 0) +
      b * (if i ∈ tricolored g then 1 else 0) := by
  by_cases ht : i ∈ tricolored g
  · have := h.five
    rw [ite_eq_left ht]
    by_cases h₂ : degree g i = 2
    · rw [ite_eq_left (h.unit_nonempty h₂)]
      simp [h₂] at *
      omega
    rw [ite_eq_right h₂] at this
    split <;> simp <;> omega
  have := h.six ht
  rw [ite_eq_right ht]
  by_cases hu : (units g i).Nonempty <;> simp [hu] at * <;> omega

end CheckWeight
