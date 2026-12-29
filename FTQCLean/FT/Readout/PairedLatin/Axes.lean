/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Readout.PairedLatin.Numbering

/-!
# Reservations of the two axes

Each axis row has one reservation for the common site, one
for its outer, inner or patch site and one per cell. A deleted
diagonal cell uses its old time for the corresponding double.
-/

open Function Symp.Checks.PairedLatin

namespace PauliReadout.PairedLatin

abbrev Site (H D W J : Type*) [DecidableEq H] [DecidableEq D] [DecidableEq W]
    [Fintype H] [Fintype D] [Fintype W] :=
  (Double (H ⊕ D) W ⊕ Triangle (H ⊕ D) W ⊕ (H ⊕ D)) ⊕ Option J

variable {H D W J : Type*} [DecidableEq H] [DecidableEq D] [DecidableEq W]
  [Fintype H] [Fintype D] [Fintype W] {M : Chords H W} {u : ℕ}

def diag (p : (H ⊕ D) ⊕ W) : Site H D W J := .inl (.inl (.inl p))

def cell (e : ↥(board (H ⊕ D) W)) : Site H D W J := .inl (.inr (.inl (.inl e)))

def flank (b : Bool) (p : H ⊕ D) : Site H D W J := .inl (.inl (.inr (b, p)))

def corner (b : Bool) (p : H ⊕ D) : Site H D W J := .inl (.inr (.inl (.inr (b, .inl p))))

def chord (b : Bool) (w : W) : Site H D W J := .inl (.inr (.inl (.inr (b, .inr w))))

def fork (p : H ⊕ D) : Site H D W J := .inl (.inr (.inr p))

def grid (x y : Track (H ⊕ D) W) : Site H D W J :=
  if he : (x, y) ∈ board (H ⊕ D) W then cell ⟨(x, y), he⟩
  else x.elim (fun _ => .inr none) diag

theorem grid_cell (e : ↥(board (H ⊕ D) W)) :
    grid (J := J) e.val.1 e.val.2 = cell e := by
  rcases e with ⟨⟨x, y⟩, he⟩
  exact dite_eq_left he

theorem grid_diag (p : (H ⊕ D) ⊕ W) :
    grid (J := J) (.inr p) (.inr p) = diag p := by simp [grid, free]

def lateral (F : Filling M D) (b : Bool) : Track (H ⊕ D) W → Site H D W J
  | .inl p => flank b (if b then F.τ.symm p else p)
  | .inr (.inl p) => corner b (if b then F.shift.symm p else p)
  | .inr (.inr w) => chord b w

namespace Numbering

variable (N : Numbering H D W u) (F : Filling M D)

/-- First-axis reservations in the opening window. -/
def left (x : Track (H ⊕ D) W) (i : Site H D W J) (t : ℕ) : Prop :=
  (i = .inr none ∧ t = N.x x) ∨ (i = lateral F false x ∧ t = N.x x + 1) ∨
    ∃ y, i = grid x y ∧ t = first (3 * u) (N.x x) (N.x y)

/-- Second-axis reservations in the overlapping middle window. -/
def right (y : Track (H ⊕ D) W) (i : Site H D W J) (t : ℕ) : Prop :=
  (i = .inr none ∧ t = 3 * u + N.x y) ∨ (i = lateral F true y ∧ t = 3 * u - 2) ∨
    ∃ x, i = grid x y ∧ t = second (3 * u) (N.x x) (N.x y)

theorem left_exclusive {x : Track (H ⊕ D) W} {i k : Site H D W J} {t : ℕ}
    (hi : N.left F x i t) (hk : N.left F x k t) : i = k := by
  rcases hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨y, rfl, rfl⟩ <;>
    rcases hk with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨z, rfl, h⟩
  all_goals
    try have := first_bound (N.x_lt x) (N.x_lt y)
    try have := first_bound (N.x_lt x) (N.x_lt z)
    first | rfl | omega |
      exact congrArg (grid x) (N.x_inj (first_inj (N.x_lt y) (N.x_lt z) h))

theorem right_exclusive (hu : 10 ≤ u) {y : Track (H ⊕ D) W} {i k : Site H D W J} {t : ℕ}
    (hi : N.right F y i t) (hk : N.right F y k t) : i = k := by
  have hb : 4 ≤ 3 * u := by omega
  rcases hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨x, rfl, rfl⟩ <;>
    rcases hk with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨z, rfl, h⟩
  all_goals
    try have := second_bound hb (N.x_lt x) (N.x_lt y)
    try have := second_bound hb (N.x_lt z) (N.x_lt y)
    first | rfl | omega |
      exact congrArg (fun v => grid v y)
        (N.x_inj (second_inj hb (N.x_lt x) (N.x_lt y) (N.x_lt z) h))

end Numbering

end PauliReadout.PairedLatin
