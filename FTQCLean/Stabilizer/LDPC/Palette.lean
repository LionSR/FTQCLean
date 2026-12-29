/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.LDPC.LocalSyndrome

/-!
# Two local check statistics

A direction that flips one check permits shortening. A site that uses all
three Pauli labels is the only place where the two-label count can fail.
The latter statistic can be applied to generators of mixed Pauli type.
-/

open Finset

namespace CheckWeight

variable {ι κ : Type*} [Fintype κ] (g : κ → Symp ι F2)

/-- The nonidentity Pauli labels occurring in the checks at one site. -/
def palette (i : ι) : Finset Letter := axes.filter fun a => 0 < frequency g i a

@[simp] theorem mem_palette {a : Letter} {i : ι} :
    a ∈ palette g i ↔ a ≠ 0 ∧ ∃ j, letter i (g j) = a := by
  simp [palette, frequency_pos]

theorem palette_subset (i : ι) : palette g i ⊆ axes := filter_subset _ _

theorem sum_palette (i : ι) : ∑ a ∈ palette g i, frequency g i a = degree g i := by
  rw [palette, sum_filter, ← sum_frequency]
  exact sum_congr rfl fun a _ => by split <;> omega

variable [Fintype ι] [DecidableEq ι]

/-- Sites using all three nonidentity labels. -/
def tricolored : Finset ι := univ.filter fun i => 3 ≤ (palette g i).card

omit [DecidableEq ι] in
@[simp] theorem mem_tricolored {i : ι} : i ∈ tricolored g ↔ 3 ≤ (palette g i).card := by
  simp [tricolored]

omit [DecidableEq ι] in
theorem tricolored_mono {μ : Type*} [Fintype μ] {h : μ → Symp ι F2}
    (he : ∀ i j, letter i (h j) ≠ 0 → ∃ k, letter i (g k) = letter i (h j)) :
    tricolored h ⊆ tricolored g := by
  intro i hi
  rw [mem_tricolored] at hi ⊢
  refine hi.trans (card_le_card ?_)
  intro a ha
  obtain ⟨hne, j, rfl⟩ := (mem_palette h).1 ha
  exact (mem_palette g).2 ⟨hne, he i j hne⟩

/-- Directions whose local syndrome is a unit vector. -/
def units (i : ι) : Finset Letter := axes.filter fun a => hammingNorm (column g i a) = 1

@[simp] theorem mem_units {a : Letter} {i : ι} :
    a ∈ units g i ↔ a ≠ 0 ∧ hammingNorm (column g i a) = 1 := by
  simp [units]

/-- Directions whose local syndrome is supported on at most two rows. -/
def sparseAxes (i : ι) : Finset Letter := axes.filter fun a => hammingNorm (column g i a) ≤ 2

@[simp] theorem mem_sparseAxes {a : Letter} {i : ι} :
    a ∈ sparseAxes g i ↔ a ≠ 0 ∧ hammingNorm (column g i a) ≤ 2 := by
  simp [sparseAxes]

variable {g} {i : ι}

theorem Full.unit_nonempty (h : Full g i) (hd : degree g i = 2) : (units g i).Nonempty := by
  obtain ⟨a, _, ha, _, _, hf, _⟩ := h.two_letters
  have he := column_weight_add_frequency g ha i
  have hp := hammingNorm_pos_iff.2 ((full_iff g i).1 h a ha)
  exact ⟨a, (mem_units g).2 ⟨ha, by omega⟩⟩

theorem unit_row {a : Letter} (ha : a ∈ units g i) :
    ∃ j, column g i a j = 1 ∧ ∀ k, k ≠ j → column g i a k = 0 := by
  classical
  have hw := ((mem_units g).1 ha).2
  have hne := hammingNorm_pos_iff.1 (show 0 < hammingNorm (column g i a) by omega)
  obtain ⟨j, c, hc⟩ :=
    (eq_zero_or_exists_eq_single_of_hammingNorm_le_one hw.le).resolve_left hne
  have h₁ : c = 1 := F2.eq_one_of_ne_zero fun hz => hne (by simp [hc, hz])
  exact ⟨j, by simp [hc, h₁], fun k hk => by simp [hc, Pi.single_eq_of_ne hk]⟩

end CheckWeight
