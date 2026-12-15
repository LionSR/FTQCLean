/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.HGPSingleShotCount

/-!
# A menu of towers on the clock

In the basic model of Gottesman (`arXiv:1310.2984v3`, line 95 of the source) every location
takes one time step. The clock of `FTQCLean/FT/HGPSingleShotProtocol.lean` runs a family of
towers from given start times, each on its schedule (`SingleShotSpace.clockTimeline`,
`SingleShotSpace.windowLayout`). A protocol whose gate slots
choose their correction pair from a menu (`FTQCLean/FT/HGPSingleShotTowerMenu.lean`) has up to two
candidate towers per slot: the own tower of the slot and an alternate. The source prepares "up to
two ancilla preparations" per logical location (line 655; line 597 for the `π/8` gate) and may
prepare upcoming ancillas ahead of time (line 515). This file gives the start times of such a
menu.

The towers are indexed by a finite linear order `ι` with a slot map `slot : ι → Fin M` whose
fibres have at most `r` members. Tower `t` takes the `slotRank slot t`-th sub-window of length
`L` of the protocol step `slot t` of length `Pt`: it starts at

`menuStart Pt L slot t = slot t · Pt + slotRank slot t · L`.

For the menu, `r = 2`, and `slotRank` is `0` for the own tower of a slot and `1` for its
alternate, which comes later in the menu. Once `r L ≤ Pt` and `0 < L`, the windows
`[menuStart t, menuStart t + L - 1]` are pairwise disjoint (`pairwise_menuWindow`), so the clock
serves the layout of the menu and its width is at most the data qubits, plus the syndrome
ancillas of the largest slot of blocks, plus the largest tower
(`SingleShotSpace.clockLayout_serves`, `SingleShotSpace.width_clockTimeline_le`); and every window
ends before the next protocol step (`menuStart_add_lt`).

**Scope restriction (sequential menu; no wait locations inside towers):** both candidate towers
of a slot run, one after the other, before the gate of the slot, whichever of them the branch
uses; the towers of distinct slots run in distinct protocol steps. The locations of a tower run
on its schedule, which for the towers of the protocol is sequential, one location per time step,
so a qubit of a tower that no location acts on at a time step has no wait location there and no
fault; in the basic model of the source (line 95) it would have one. Between the end of the
schedule of a tower and the injection of its pair its output qubits have no locations. See
`docs/paper-gaps/gottesman_unencoding.tex`.

## Main definitions

* `SingleShotSpace.slotRank`, `SingleShotSpace.menuStart`.

## Main statements

* `SingleShotSpace.pairwise_menuWindow`, `SingleShotSpace.menuStart_add_lt`.
-/

open Finset FTQCLean

namespace SingleShotSpace

/-! ### The rank of a tower among the towers of its slot -/

section Rank

variable {ι α : Type*} [Fintype ι] [LinearOrder ι] [DecidableEq α]

/-- **The rank of a tower in its slot**: the number of earlier towers assigned to the same
slot. -/
def slotRank (slot : ι → α) (t : ι) : ℕ :=
  #(univ.filter fun t' => t' < t ∧ slot t' = slot t)

/-- The rank of a tower is less than the number `r` bounding the towers of a slot. -/
theorem slotRank_lt {slot : ι → α} {r : ℕ} (hfib : ∀ c, #(univ.filter fun t => slot t = c) ≤ r)
    (t : ι) : slotRank slot t < r := by
  refine lt_of_lt_of_le (card_lt_card ?_) (hfib (slot t))
  refine (ssubset_iff_of_subset fun t' ht' => ?_).2 ⟨t, by simp, by simp⟩
  simp only [mem_filter, mem_univ, true_and] at ht' ⊢
  exact ht'.2

/-- Of two towers of one slot, the later one has the larger rank. -/
theorem slotRank_lt_slotRank {slot : ι → α} {t t' : ι} (hs : slot t = slot t') (h : t < t') :
    slotRank slot t < slotRank slot t' := by
  refine card_lt_card ((ssubset_iff_of_subset fun u hu => ?_).2 ⟨t, by simp [h, hs], by simp⟩)
  simp only [mem_filter, mem_univ, true_and] at hu ⊢
  exact ⟨hu.1.trans h, hu.2.trans hs⟩

end Rank

/-! ### The menu on the clock -/

section Menu

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {M : ℕ}

/-- **The start of a menu tower**: tower `t` starts in the protocol step `slot t`, of length
`Pt`, after the windows of length `L` of the earlier towers of its slot. -/
def menuStart (Pt L : ℕ) (slot : ι → Fin M) (t : ι) : ℕ :=
  (slot t : ℕ) * Pt + slotRank slot t * L

variable {Pt L r : ℕ} {slot : ι → Fin M}

/-- A window ends before the windows that come after it in its protocol step, and before the
next protocol step. -/
theorem menuStart_add_le {t t' : ι} (hfib : ∀ c, #(univ.filter fun t => slot t = c) ≤ r)
    (hrL : r * L ≤ Pt)
    (h : (slot t : ℕ) < slot t' ∨ slot t = slot t' ∧ t < t') :
    menuStart Pt L slot t + L ≤ menuStart Pt L slot t' := by
  have hr := slotRank_lt hfib t
  have h1 : (slotRank slot t + 1) * L ≤ r * L := Nat.mul_le_mul_right L hr
  rw [add_one_mul] at h1
  unfold menuStart
  rcases h with h | ⟨hs, h⟩
  · have h2 : ((slot t : ℕ) + 1) * Pt ≤ (slot t' : ℕ) * Pt := Nat.mul_le_mul_right Pt h
    rw [add_one_mul] at h2
    omega
  · have h2 : (slotRank slot t + 1) * L ≤ slotRank slot t' * L :=
      Nat.mul_le_mul_right L (slotRank_lt_slotRank hs h)
    rw [add_one_mul] at h2
    rw [hs]
    omega

/-- **The windows of the menu towers are pairwise disjoint** once at most `r` towers share a slot
and `r` windows of length `L > 0` fit in a protocol step. -/
theorem pairwise_menuWindow (hL0 : 0 < L) (hfib : ∀ c, #(univ.filter fun t => slot t = c) ≤ r)
    (hrL : r * L ≤ Pt) :
    Pairwise fun t t' : ι => menuStart Pt L slot t + (L - 1) < menuStart Pt L slot t' ∨
      menuStart Pt L slot t' + (L - 1) < menuStart Pt L slot t := by
  intro t t' htt
  have key : ∀ {u u' : ι}, ((slot u : ℕ) < slot u' ∨ slot u = slot u' ∧ u < u') →
      menuStart Pt L slot u + (L - 1) < menuStart Pt L slot u' := fun h => by
    have := menuStart_add_le hfib hrL h
    omega
  rcases lt_trichotomy (slot t : ℕ) (slot t') with h | h | h
  · exact Or.inl (key (Or.inl h))
  · have hs : slot t = slot t' := Fin.ext h
    rcases lt_or_gt_of_ne htt with h' | h'
    · exact Or.inl (key (Or.inr ⟨hs, h'⟩))
    · exact Or.inr (key (Or.inr ⟨hs.symm, h'⟩))
  · exact Or.inr (key (Or.inl h))

/-- **A menu tower ends within its protocol step**: its window ends before the time step
`(slot t + 1) Pt`. -/
theorem menuStart_add_lt (hL0 : 0 < L) (hfib : ∀ c, #(univ.filter fun t => slot t = c) ≤ r)
    (hrL : r * L ≤ Pt) (t : ι) :
    menuStart Pt L slot t + (L - 1) < ((slot t : ℕ) + 1) * Pt := by
  have hr := slotRank_lt hfib t
  have h1 : (slotRank slot t + 1) * L ≤ r * L := Nat.mul_le_mul_right L hr
  rw [add_one_mul] at h1
  rw [menuStart, add_one_mul]
  omega

end Menu

end SingleShotSpace
