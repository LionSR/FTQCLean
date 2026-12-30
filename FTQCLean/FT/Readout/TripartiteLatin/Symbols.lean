/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Readout.TripartiteLatin.Axes

/-!
# Early and late symbol reservations

A symbol serves its own double, the two side triangles and
its star, where applicable. A final window contains the
common site and all filled cells of that color.
-/

open Finset Function Symp.Checks.TripartiteLatin
open Symp.Checks.PairedLatin (Piece Trio ends sides ends_eq board free outer)
open Symp.Checks.PairedLatin.Piece

set_option synthInstance.maxSize 512

namespace PauliReadout.TripartiteLatin

open PairedLatin (finalSlot final_bound final_inj)

variable {H X D J R : Type*} [DecidableEq H] [DecidableEq X] [DecidableEq D]
  [Fintype H] [Fintype X] [Fintype D]
  {M : Pairs H X (Outer H X D)} {n : ℕ}

def shortCenter (p : H ⊕ D) (r : ℕ) : Site H X D J R :=
  if r = 1 then corner false p else if r = 3 then corner true p else fork p

def short (F : Filling M) : Alphabet H X D → ℕ → Site H X D J R
  | .inl none, _ => .inr none
  | .inl (some (.inl h)), r => shortCenter (.inl h) r
  | .inl (some (.inr (b, x))), _ => spare b x
  | .inr (.inl d), r => shortCenter (.inr d) r
  | .inr (.inr (.inl p)), r =>
    if r = 0 then flank true p else if r = 2 then corner false p else fork p
  | .inr (.inr (.inr p)), r =>
    if r = 0 then flank false p else if r = 4 then corner true (F.mate.symm p)
    else fork (F.mate.symm p)

theorem short_center (F : Filling M) (p : H ⊕ D) (r : ℕ) :
    short (J := J) (R := R) F (pivot p) r = shortCenter p r := by cases p <;> rfl

private theorem same_cell (F : Filling M) {x y : ↥(board (Outer H X D) (H ⊕ D))}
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

variable [Fintype J] (N : Numbering H X D J n) (F : Filling M)

def late (z : Alphabet H X D) (i : Site H X D J R) (t : ℕ) : Prop :=
  (i = .inr none ∧ t = 2 * n + N.z z) ∨
    ∃ e, F.value e = z ∧ i = cell e ∧ t = finalSlot n (N.z z) (N.x e.val.1)

theorem late_exclusive {z : Alphabet H X D} {i k : Site H X D J R} {t : ℕ}
    (hi : N.late F z i t) (hk : N.late F z k t) : i = k := by
  have hh (x) := final_bound (N.z_le z) (N.x_lt x)
  rcases hi with ⟨rfl, rfl⟩ | ⟨x, hx, rfl, rfl⟩ <;>
    rcases hk with ⟨rfl, h⟩ | ⟨y, hy, rfl, h⟩
  · rfl
  · have := hh y.val.1
    omega
  · have := hh x.val.1
    omega
  have he := final_inj (N.x_lt x.val.1) (N.x_lt y.val.1) h
  exact congrArg cell (same_cell F (hx.trans hy.symm) (N.x_inj he))

theorem late_start {z : Alphabet H X D} {i : Site H X D J R} {t : ℕ} (hi : N.late F z i t) :
    2 * n ≤ t := by
  rcases hi with ⟨_, rfl⟩ | ⟨x, _, _, rfl⟩
  · omega
  have := final_bound (N.z_le z) (N.x_lt x.val.1)
  omega

end Numbering

end PauliReadout.TripartiteLatin
