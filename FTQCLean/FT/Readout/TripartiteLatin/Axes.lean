/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Readout.TripartiteLatin.Numbering

/-!
# Row and column reservations for a tripartite design

Each line serves its ordinary lateral contact and one edge
per full batch. The first axis takes the extra contacts after
its grid window, the second axis just before its own window.
-/

open Finset Function Symp.Checks.TripartiteLatin
open Symp.Checks.PairedLatin (Piece Trio ends sides ends_eq board free outer)
open Symp.Checks.PairedLatin.Piece

set_option synthInstance.maxSize 512

namespace PauliReadout.TripartiteLatin

abbrev Site (H X D J R : Type*) (ρ : ℕ) [DecidableEq H] [DecidableEq X] [DecidableEq D]
    [Fintype H] [Fintype X] [Fintype D] :=
  (Twin H X D ⊕ (Face H X D ρ ⊕ R) ⊕ (H ⊕ D)) ⊕ Option J

variable {H X D J R : Type*} {ρ : ℕ} [DecidableEq H] [DecidableEq X] [DecidableEq D]
  [Fintype H] [Fintype X] [Fintype D]
  {M : Pairs H X (Slots H X D ρ)} {n : ℕ}

def diag (p : Outer H X D ⊕ (H ⊕ D)) : Site H X D J R ρ := .inl (.inl (.inl p))

def cell (e : ↥(board (Outer H X D) (H ⊕ D))) : Site H X D J R ρ :=
  .inl (.inr (.inl (.inl (.inl e))))

def flank (b : Bool) (p : H ⊕ D) : Site H X D J R ρ := .inl (.inl (.inr (b, .inl p)))

def spare (b : Bool) (x : X) : Site H X D J R ρ := .inl (.inl (.inr (b, .inr x)))

def corner (b : Bool) (p : H ⊕ D) : Site H X D J R ρ :=
  .inl (.inr (.inl (.inl (.inr (b, .inl p)))))

def chord (b : Bool) (w : Slots H X D ρ) : Site H X D J R ρ :=
  .inl (.inr (.inl (.inl (.inr (b, .inr w)))))

def inside (r : R) : Site H X D J R ρ := .inl (.inr (.inl (.inr r)))

def fork (p : H ⊕ D) : Site H X D J R ρ := .inl (.inr (.inr p))

def grid (x y : Index H X D) : Site H X D J R ρ :=
  if he : (x, y) ∈ board (Outer H X D) (H ⊕ D) then cell ⟨(x, y), he⟩
  else x.elim (fun _ => .inr none) diag

theorem grid_cell (e : ↥(board (Outer H X D) (H ⊕ D))) :
    grid (J := J) (R := R) (ρ := ρ) e.val.1 e.val.2 = cell e := by
  rcases e with ⟨⟨x, y⟩, he⟩
  exact dite_eq_left he

theorem grid_diag (p : Outer H X D ⊕ (H ⊕ D)) :
    grid (J := J) (R := R) (ρ := ρ) (.inr p) (.inr p) = diag p := by simp [grid, free]

def lateral (F : Filling M) (b : Bool) : Index H X D → Site H X D J R ρ
  | .inl (.inl p) => flank b (if b then F.τ.symm p else p)
  | .inl (.inr x) => spare b x
  | .inr (.inl (.inl p)) => corner b (if b then F.shift.symm p else p)
  | .inr (.inl (.inr x)) => chord b (.inl (.inr x))
  | .inr (.inr p) => chord b (.inl (.inl p))


namespace Numbering

open PairedLatin (first_bound first_inj second second_bound second_inj)

variable [Fintype J] (N : Numbering H X D J n ρ) (F : Filling M)

/-- Row reservations in the opening window. -/
def left (x : Index H X D) (i : Site H X D J R ρ) (t : ℕ) : Prop :=
  (i = .inr none ∧ t = N.x x) ∨ (i = lateral F false x ∧ t = N.x x + 1) ∨
    (∃ y, i = grid x y ∧ t = PairedLatin.first n (N.x x) (N.x y)) ∨
    ∃ r, i = chord false (.inr (F.plan.perm false (r, x))) ∧ t = n + 2 + r.val

/-- Column reservations in the overlapping middle window. -/
def right (y : Index H X D) (i : Site H X D J R ρ) (t : ℕ) : Prop :=
  (i = .inr none ∧ t = n + N.x y) ∨ (i = lateral F true y ∧ t = n - 2) ∨
    (∃ x, i = grid x y ∧ t = second n (N.x x) (N.x y)) ∨
    ∃ r, i = chord true (.inr (F.plan.perm true (r, y))) ∧ t = n - 3 - r.val

theorem left_exclusive {x : Index H X D} {i k : Site H X D J R ρ} {t : ℕ}
    (hi : N.left F x i t) (hk : N.left F x k t) : i = k := by
  have := N.x_lt x
  rcases hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨y, rfl, rfl⟩ | ⟨r, rfl, rfl⟩ <;>
    rcases hk with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨z, rfl, h⟩ | ⟨s, rfl, h⟩
  case inr.inr.inr.inr.inr.inr => rw [show r = s by omega]
  all_goals
    try have := first_bound (N.x_lt x) (N.x_lt y)
    try have := first_bound (N.x_lt x) (N.x_lt z)
    first | rfl | omega |
      exact congrArg (grid x) (N.x_inj (first_inj (N.x_lt y) (N.x_lt z) h))

theorem right_exclusive (hu : 10 ≤ n) {y : Index H X D} {i k : Site H X D J R ρ} {t : ℕ}
    (hi : N.right F y i t) (hk : N.right F y k t) : i = k := by
  have hb : 4 ≤ n := by omega
  have := N.batches
  rcases hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨x, rfl, rfl⟩ | ⟨r, rfl, rfl⟩ <;>
    rcases hk with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨z, rfl, h⟩ | ⟨s, rfl, h⟩
  case inr.inr.inr.inr.inr.inr => rw [show r = s by omega]
  all_goals
    try have := second_bound hb (N.x_lt x) (N.x_lt y)
    try have := second_bound hb (N.x_lt z) (N.x_lt y)
    first | rfl | omega |
      exact congrArg (fun v => grid v y)
        (N.x_inj (second_inj hb (N.x_lt x) (N.x_lt y) (N.x_lt z) h))

end Numbering

end PauliReadout.TripartiteLatin
