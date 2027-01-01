/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Erasure.Hazard.GuardedLoss
import FTQCLean.FT.Erasure.Line.Windows

/-!
# A strict sparse-check gap at the sliding-window threshold

At an interior site i, use the length-w windows immediately to its
left and right as guards. For w ≥ 2 they block every window hitting i.
Any other interior site is either lost to a guard or still exposed to
all w of its incident triggers. The ends enter the rank bound through
a single exceptional set, even for codes of unbounded qubit degree.
-/

open Finset PatternLoss

namespace HazardLoss.Line

variable {n w : ℕ}

/-- Sites with room for a whole window to either side. -/
def interior (n w : ℕ) : Finset (Fin n) :=
  univ.filter fun i => w ≤ i.val ∧ i.val + w < n

@[simp] theorem mem_interior {i : Fin n} :
    i ∈ interior n w ↔ w ≤ i.val ∧ i.val + w < n := by simp [interior]

theorem card_ends_le (n w : ℕ) : ((interior n w)ᶜ).card ≤ 2 * w := by
  let L := univ.filter fun i : Fin n => i.val < w
  let R := univ.filter fun i : Fin n => n ≤ i.val + w
  have h : (interior n w)ᶜ ⊆ L ∪ R := by
    intro i hi
    simp only [mem_compl, mem_interior] at hi
    simp only [L, R, mem_union, mem_filter, mem_univ, true_and]
    omega
  have hl : L.card ≤ (range w).card :=
    card_le_card_of_injOn Fin.val
      (fun _ hi => mem_range.2 (mem_filter.1 hi).2) Fin.val_injective.injOn
  have hr : R.card ≤ (Ico (n - w) n).card := by
    refine card_le_card_of_injOn Fin.val (fun i hi => ?_) Fin.val_injective.injOn
    have := (mem_filter.1 hi).2
    exact mem_Ico.2 ⟨by omega, i.isLt⟩
  rw [card_range] at hl
  rw [Nat.card_Ico] at hr
  exact (card_le_card h).trans ((card_union_le L R).trans (by omega))

theorem card_incident_eq {i : Fin n} (hi : i ∈ interior n w) :
    (incident (window n w) i).card = w := by
  have hh := mem_interior.1 hi
  let f (k : Fin w) : Fin (n + 1 - w) := ⟨i.val - k.val, by omega⟩
  have he : (univ : Finset (Fin w)).card ≤ (incident (window n w) i).card := by
    refine card_le_card_of_injOn f (fun k _ => ?_) ?_
    · rw [mem_coe, mem_incident, mem_window]
      dsimp [f]
      omega
    · intro k _ l _ h
      simp only [f, Fin.ext_iff] at h
      omega
  exact le_antisymm (card_incident i) (by simpa using he)

/-- The two adjacent windows make i inaccessible to any disjoint loss. -/
theorem guards (hw : 2 ≤ w) {B : Finset (Fin n)} (he : (interior n w)ᶜ ⊆ B)
    {i : Fin n} (hi : i ∈ interior n w) :
    ∃ G, G.card ≤ 2 ∧ Guards (window n w) B i G w := by
  have hh := mem_interior.1 hi
  let l : Fin (n + 1 - w) := ⟨i.val - w, by omega⟩
  let r : Fin (n + 1 - w) := ⟨i.val + 1, by omega⟩
  let G := ({l, r} : Finset (Fin (n + 1 - w)))
  have hg (j : Fin n) : j ∈ lost (window n w) G ↔
      (i.val - w ≤ j.val ∧ j.val < i.val) ∨
      (i.val < j.val ∧ j.val ≤ i.val + w) := by
    simp only [G, lost, biUnion_insert, singleton_biUnion, mem_union, mem_window, l, r]
    omega
  refine ⟨G, ?_, ?_, ?_, ?_⟩
  · exact (card_insert_le l {r}).trans (by simp)
  · refine disjoint_left.2 fun k hk h => ?_
    have he := (hg i).1 ((mem_lost _).2 ⟨k, hk, (mem_incident _).1 h⟩)
    omega
  · intro k hk
    rw [mem_incident, mem_window] at hk
    rw [mem_touching]
    by_cases hc : k.val < i.val
    · refine ⟨⟨i.val - 1, by omega⟩, (hg _).2 ?_, mem_window.2 ?_⟩ <;> dsimp <;> omega
    · refine ⟨⟨i.val + 1, by omega⟩, (hg _).2 ?_, mem_window.2 ?_⟩ <;> dsimp <;> omega
  · intro j hj hne
    by_cases hj' : j ∈ lost (window n w) G
    · exact Or.inl hj'
    have hji : j ∈ interior n w :=
      Classical.byContradiction fun hv => hj (he (mem_compl.2 hv))
    rw [hg] at hj'
    have hd : Disjoint (incident (window n w) j) (incident (window n w) i) := by
      refine disjoint_left.2 fun a ha ha' => ?_
      rw [mem_incident, mem_window] at ha ha'
      omega
    right
    rw [sdiff_eq_self_of_disjoint hd, card_incident_eq hji]

end HazardLoss.Line
