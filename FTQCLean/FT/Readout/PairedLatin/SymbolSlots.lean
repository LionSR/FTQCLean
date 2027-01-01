/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Readout.PairedLatin.Axes
import FTQCLean.Stabilizer.CheckCost.PairedLatin.Panels

/-!
# Reservations for the symbols

Use eight slots for the ordinary flanks and stars. For a patch
edge between `x` and `y`, give `x` the reversed index of `y`
and conversely. Each row sees distinct neighbors, and the
smaller own index gets the earlier tick. Dense panels use the
same order. The final window is reserved for cells and the
common site.
-/

open Finset Function Symp.Checks.PairedLatin BipartiteEdgeColoring

namespace PauliReadout.PairedLatin

variable {H D W J : Type*} [DecidableEq H] [DecidableEq D] [DecidableEq W]
  [Fintype H] [Fintype D] [Fintype W] {M : Chords H W} {u : ℕ}

def shortCenter (p : H ⊕ D) (r : ℕ) : Site H D W J :=
  if r = 1 then corner false p else if r = 3 then corner true p else fork p

def short (F : Filling M D) : Symbol H D → ℕ → Site H D W J
  | .inl none, _ => .inr none
  | .inl (some h), r => shortCenter (.inl h) r
  | .inr (.inl d), r => shortCenter (.inr d) r
  | .inr (.inr (.inl p)), r =>
    if r = 0 then flank true p else if r = 2 then corner false p else fork p
  | .inr (.inr (.inr p)), r =>
    if r = 0 then flank false p else if r = 4 then corner true (F.mate.symm p)
    else fork (F.mate.symm p)

theorem short_center (F : Filling M D) (p : H ⊕ D) (r : ℕ) :
    short (J := J) F (center p) r = shortCenter p r := by cases p <;> rfl

private theorem same_cell (F : Filling M D) {x y : ↥(board (H ⊕ D) W)}
    (hz : F.value x = F.value y) (he : x.val.1 = y.val.1) : x = y := by
  have hh := F.latin.row (F.value y) y.val.1
  have hx : x.val ∈ F.latin.cells (F.value y) := by
    rw [← hz]
    exact Classical.choose_spec ((F.latin.mem x.val).mp x.property)
  have hy : y.val ∈ F.latin.cells (F.value y) :=
    Classical.choose_spec ((F.latin.mem y.val).mp y.property)
  apply Subtype.ext
  exact card_le_one.mp ((Nat.le_add_right _ _).trans_eq hh) _
    (mem_filter.mpr ⟨hx, he⟩) _ (mem_filter.mpr ⟨hy, rfl⟩)

namespace Numbering

variable (N : Numbering H D W u) (F : Filling M D)

def late (z : Symbol H D) (i : Site H D W J) (t : ℕ) : Prop :=
  (i = .inr none ∧ t = 6 * u + N.symbol z) ∨
    ∃ e, F.value e = z ∧ i = cell e ∧ t = finalSlot (3 * u) (N.symbol z) (N.x e.val.1)

theorem late_exclusive {z : Symbol H D} {i k : Site H D W J} {t : ℕ}
    (hi : N.late F z i t) (hk : N.late F z k t) : i = k := by
  have hh (x) := final_bound (N.symbol_le z) (N.x_lt x)
  rcases hi with ⟨rfl, rfl⟩ | ⟨x, hx, rfl, rfl⟩ <;>
    rcases hk with ⟨rfl, h⟩ | ⟨y, hy, rfl, h⟩
  · rfl
  · have := hh y.val.1
    omega
  · have := hh x.val.1
    omega
  have he := final_inj (N.x_lt x.val.1) (N.x_lt y.val.1) h
  exact congrArg cell (same_cell F (hx.trans hy.symm) (N.x_inj he))

theorem late_start {z : Symbol H D} {i : Site H D W J} {t : ℕ} (hi : N.late F z i t) :
    6 * u ≤ t := by
  rcases hi with ⟨_, rfl⟩ | ⟨x, _, _, rfl⟩
  · omega
  have := final_bound (N.symbol_le z) (N.x_lt x.val.1)
  omega

variable [Fintype J] (P : Panels M J)

def patchTime (h : H) := 3 * u + 10 + (u - 1 - N.y (.inl h))

def panelTime (h : H) := 3 * u + 10 + u + N.y (.inl h)

def viaPatch (M : Chords H W) (z : Symbol H D) (i : Site H D W J) (t : ℕ) : Prop :=
  ∃ h k : H, z = center (.inl h) ∧ t = N.patchTime k ∧
    ∃ b w, i = chord b w ∧ ends (h, k) = ends (M.x b w, M.y b w)

def viaPanel (z : Symbol H D) (i : Site H D W J) (t : ℕ) : Prop :=
  ∃ h : H, z = center (.inl h) ∧ t = N.panelTime h ∧
    ∃ j, i = .inr (some j) ∧ h ∈ P.left j ∪ P.right j

omit [Fintype J] in
theorem patch_exclusive {z : Symbol H D} {i l : Site H D W J} {t : ℕ}
    (hi : N.viaPatch M z i t) (hl : N.viaPatch M z l t) (hs : M.Simple) : i = l := by
  obtain ⟨h, k, rfl, rfl, b, w, rfl, hw⟩ := hi
  obtain ⟨h', k', he, ht, c, v, rfl, hv⟩ := hl
  obtain rfl : h = h' := Sum.inl.inj (center_inj he)
  have h₁ := N.y_lt (.inl k)
  have h₂ := N.y_lt (.inl k')
  unfold patchTime at ht
  obtain rfl : k = k' := Sum.inl.inj (N.y_inj (by omega))
  have hx : (b, w) = (c, v) := hs (hw.symm.trans hv)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hx
  rfl

theorem panel_exclusive {z : Symbol H D} {i l : Site H D W J} {t : ℕ}
    (hi : N.viaPanel P z i t) (hl : N.viaPanel P z l t) : i = l := by
  obtain ⟨h, rfl, _, j, rfl, hj⟩ := hi
  obtain ⟨h', he, _, k, rfl, hk⟩ := hl
  obtain rfl : h = h' := Sum.inl.inj (center_inj he)
  have hjk : j = k := by
    by_contra hn
    exact disjoint_left.mp (P.separate hn) hj hk
  rw [hjk]

end Numbering

end PauliReadout.PairedLatin
