/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.HGPSingleShotCount

/-!
# A menu of towers on the clock

In the basic model of Gottesman (`arXiv:1310.2984v3`, line 95 of the source) every location
takes one time step. The clock of `FTQCLean/FT/HGPSingleShotCount.lean` runs one Steane tower per
protocol step, its locations one per time step. A protocol whose gate slots choose their
correction pair from a menu (`FTQCLean/FT/HGPSingleShotTowerMenu.lean`) has up to two candidate
towers per slot: the own tower of the slot and an alternate. The source prepares "up to two
ancilla preparations" per logical location (line 655; line 597 for the `π/8` gate) and may
prepare upcoming ancillas ahead of time (line 515). This file puts such a menu on the clock.

The towers are a family `X : ι → Circ Out` with a slot map `slot : ι → Fin M` whose fibres have
at most `r` members. Tower `t` takes the `slotRank slot t`-th sub-window of length `L` of the
protocol step `slot t` of length `Pt`: all its qubits are alive during

`[slot t · Pt + slotRank slot t · L, slot t · Pt + slotRank slot t · L + L − 1]`

(`menuStart`, `menuTowerTimeline`), and its locations act one per time step in the order of the
circuit (`menuTowerLayout`). For the menu, `r = 2`, and `slotRank` is `0` for the own tower of a
slot and `1` for its alternate, which comes later in the menu.

Once `r L ≤ Pt`, `0 < L` and every tower has at most `L` locations:

* the windows are pairwise disjoint (`pairwise_menuWindow`), and every window ends before the
  next protocol step (`death_menuTowerTimeline_lt`);
* the timelines serve the layout (`menuTowerLayout_serves`);
* at every time step the qubits of at most one tower are alive, so the width of the protocol is
  at most the data qubits, plus the syndrome ancillas of the largest slot of blocks, plus the
  largest tower (`width_protocolTimeline_menu_le`).

The single-tower clock of `FTQCLean/FT/HGPSingleShotCount.lean` is the case of one tower per
slot: `towerTimeline` and `towerLayout` are `windowTimeline` and `windowLayout` at the starts
`k Pt` (`towerTimeline_eq_windowTimeline`, `towerLayout_eq_windowLayout`), and
`windowLayout_serves` is the common statement behind `towerLayout_serves` and
`menuTowerLayout_serves`.

**Scope restriction (sequential menu; no wait locations inside towers):** both candidate towers
of a slot run, one after the other, before the gate of the slot, whichever of them the branch
uses; the towers of distinct slots run in distinct protocol steps. The locations of a tower run
one per time step, so a qubit of a tower that no location acts on at a time step has no wait
location there and no fault; in the basic model of the source (line 95) it would have one. See
`docs/paper-gaps/gottesman_unencoding.tex`.

## Main definitions

* `SingleShotSpace.windowTimeline`, `SingleShotSpace.windowLayout`: a piece of qubits alive in one
  window, and towers laid out sequentially from given start times.
* `SingleShotSpace.slotRank`, `SingleShotSpace.menuStart`, `SingleShotSpace.menuTowerTimeline`,
  `SingleShotSpace.menuTowerLayout`.

## Main statements

* `SingleShotSpace.windowLayout_serves`, `SingleShotSpace.menuTowerLayout_serves`.
* `SingleShotSpace.pairwise_menuWindow`, `SingleShotSpace.death_menuTowerTimeline_lt`.
* `SingleShotSpace.width_protocolTimeline_menu_le`.
-/

open Finset FTQCLean

namespace SingleShotSpace

open FTQCLean.Tower

/-! ### Towers laid out from given start times -/

section Window

/-- **The timeline of a piece alive in one window**: every qubit alive during `[b, b + L - 1]`. -/
def windowTimeline (b L : ℕ) (Pq : Type*) : Timeline Pq where
  birth _ := b
  death _ := b + (L - 1)

/-- The tower timeline of `FTQCLean/FT/HGPSingleShotCount.lean` is the window starting at
`k Pt`. -/
theorem towerTimeline_eq_windowTimeline (Pt L k : ℕ) (Pq : Type*) :
    towerTimeline Pt L k Pq = windowTimeline (k * Pt) L Pq :=
  rfl

variable {Out : Type} {ι : Type*}

/-- **The sequential schedule of towers from given start times**: location `j` of tower `k` acts
on the qubits of its operation at the time step `st k + i`, `i` the position of `j` in the time
order of the tower. -/
def windowLayout (st : ι → ℕ) (X : ι → Circ Out) :
    CircuitLayout (Σ k, (X k).Loc) (Σ k, (X k).Q) where
  qubits l := ((X l.1).frag.op l.2).support.map (Function.Embedding.sigmaMk l.1)
  time l := st l.1 + (X l.1).frag.order.idxOf l.2

/-- The tower layout of `FTQCLean/FT/HGPSingleShotCount.lean` starts tower `k` at `k Pt`. -/
theorem towerLayout_eq_windowLayout {Nt : ℕ} (Pt : ℕ) (X : Fin Nt → Circ Out) :
    towerLayout Pt X = windowLayout (fun k : Fin Nt => (k : ℕ) * Pt) X :=
  rfl

/-- **Window timelines serve the sequential schedule** when every tower has at most `L`
locations and the windows `[st k, st k + L - 1]` of distinct towers are disjoint: every location
acts on qubits alive at its time step, and no two locations share a time step. -/
theorem windowLayout_serves {L : ℕ} (st : ι → ℕ) (X : ι → Circ Out)
    (hL : ∀ k, Fintype.card (X k).Loc ≤ L)
    (hdisj : Pairwise fun k l => st k + (L - 1) < st l ∨ st l + (L - 1) < st k) :
    (Timeline.sigma fun k => windowTimeline (st k) L (X k).Q).Serves (windowLayout st X) where
  alive := by
    rintro ⟨k, j⟩ q hq
    obtain ⟨q', -, rfl⟩ := Finset.mem_map.1 hq
    have h1 := List.idxOf_lt_length_of_mem ((X k).frag.mem_order j)
    have h2 := (X k).frag.nodup.length_le_card
    have h3 : Fintype.card (X k).frag.Loc ≤ L := hL k
    simp only [Timeline.sigma, windowTimeline, windowLayout, Function.Embedding.sigmaMk_apply]
    omega
  disjoint := by
    rintro ⟨k, j⟩ ⟨k', j'⟩ hne ht
    exfalso
    apply hne
    have hi : ∀ (k : ι) (j : (X k).Loc), (X k).frag.order.idxOf j < L := fun k j => by
      have h1 := List.idxOf_lt_length_of_mem ((X k).frag.mem_order j)
      have h2 := (X k).frag.nodup.length_le_card
      have h3 : Fintype.card (X k).frag.Loc ≤ L := hL k
      omega
    simp only [windowLayout] at ht
    have hj := hi k j
    have hj' := hi k' j'
    obtain rfl : k = k' := by
      by_contra hkk
      rcases hdisj hkk with h | h <;> omega
    have hidx : (X k).frag.order.idxOf j = (X k).frag.order.idxOf j' := by omega
    rw [List.idxOf_inj ((X k).frag.mem_order j)] at hidx
    rw [hidx]

end Window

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

/-- **The timeline of menu tower `t`**: every qubit alive during
`[menuStart Pt L slot t, menuStart Pt L slot t + L - 1]` (Gottesman `arXiv:1310.2984v3`, line
515 of the source: ancillas may be prepared ahead of their use; line 655: up to two ancilla
preparations per logical location). -/
def menuTowerTimeline (Pt L : ℕ) (slot : ι → Fin M) (t : ι) (Pq : Type*) : Timeline Pq :=
  windowTimeline (menuStart Pt L slot t) L Pq

/-- **The sequential schedule of a menu of towers**: location `j` of tower `t` acts at the time
step `menuStart Pt L slot t + i`, `i` the position of `j` in the time order of the tower. -/
def menuTowerLayout {Out : Type} (Pt L : ℕ) (slot : ι → Fin M) (X : ι → Circ Out) :
    CircuitLayout (Σ t, (X t).Loc) (Σ t, (X t).Q) :=
  windowLayout (menuStart Pt L slot) X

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

/-- **A menu tower dies within its protocol step**: its qubits are dead before the time step
`(slot t + 1) Pt`. -/
theorem death_menuTowerTimeline_lt (hL0 : 0 < L)
    (hfib : ∀ c, #(univ.filter fun t => slot t = c) ≤ r) (hrL : r * L ≤ Pt) (t : ι)
    {Pq : Type*} (q : Pq) :
    (menuTowerTimeline Pt L slot t Pq).death q < ((slot t : ℕ) + 1) * Pt := by
  have hr := slotRank_lt hfib t
  have h1 : (slotRank slot t + 1) * L ≤ r * L := Nat.mul_le_mul_right L hr
  rw [add_one_mul] at h1
  simp only [menuTowerTimeline, windowTimeline, menuStart]
  rw [add_one_mul]
  omega

/-- **The menu timelines serve the sequential schedule of the menu** when every tower has at most
`L` locations, at most `r` towers share a slot and `r L ≤ Pt`: every location acts on qubits
alive at its time step, and no two locations share a time step. -/
theorem menuTowerLayout_serves {Out : Type} (X : ι → Circ Out)
    (hL : ∀ t, Fintype.card (X t).Loc ≤ L) (hL0 : 0 < L)
    (hfib : ∀ c, #(univ.filter fun t => slot t = c) ≤ r) (hrL : r * L ≤ Pt) :
    (Timeline.sigma fun t => menuTowerTimeline Pt L slot t (X t).Q).Serves
      (menuTowerLayout Pt L slot X) :=
  windowLayout_serves _ X hL (pairwise_menuWindow hL0 hfib hrL)

/-- **The width of a protocol running a menu of towers** (Gottesman `arXiv:1310.2984v3`, Section
7, eq. (39), and line 515 of the source): at every time step the qubits of at most one menu tower
are alive, so the width is at most the data qubits, plus the syndrome ancillas of the largest
slot of blocks, plus the largest tower. -/
theorem width_protocolTimeline_menu_le (Qd A : Type*) [Fintype Qd] [Fintype A] {β : Type*}
    [Fintype β] {D T S₀ s : ℕ} (hS₀ : 0 < S₀) (slotB : β → Fin s) {P : ι → Type*}
    [∀ t, Fintype (P t)] (hL0 : 0 < L) (hfib : ∀ c, #(univ.filter fun t => slot t = c) ≤ r)
    (hrL : r * L ≤ Pt) (D' : ℕ) :
    (protocolTimeline Qd A D T S₀ s slotB fun t => menuTowerTimeline Pt L slot t (P t)).width
        D' ≤
      Fintype.card Qd + (univ.sup fun σ => #(univ.filter fun i => slotB i = σ)) *
        Fintype.card A + univ.sup fun t => Fintype.card (P t) :=
  width_protocolTimeline_le Qd hS₀ slotB _
    (a := menuStart Pt L slot) (b := fun t => menuStart Pt L slot t + (L - 1))
    (fun _ _ => ⟨le_rfl, le_rfl⟩) (pairwise_menuWindow hL0 hfib hrL) D'

end Menu

end SingleShotSpace
