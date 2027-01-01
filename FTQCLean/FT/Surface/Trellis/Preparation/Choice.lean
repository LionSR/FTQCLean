/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Initialization.Residual

/-!
# Fixed finite search on a spatial slice

Use one static enumeration of the data words throughout the
experiment. Start with the zero increment, and replace the incumbent
only on strict improvement. In particular a tie cannot dislodge zero.
The enumeration and tie rule have no access to observations.
-/

open Finset Matrix SurfaceComputation

namespace LatticeSurgery.Seam.Parallel.Initialization

namespace Trellis

abbrev Word (P : Type) := P → F2

variable {P : Type}

def prefer (c : Word P → ℕ) (x y : Word P) := if c y < c x then y else x

private theorem fold_le (c : Word P → ℕ) (l : List (Word P)) (x : Word P) :
    c (l.foldl (prefer c) x) ≤ c x := by
  induction l generalizing x with
  | nil => exact le_rfl
  | cons a l ih =>
    rw [List.foldl_cons]
    refine (ih _).trans ?_
    unfold prefer
    split <;> omega

private theorem tested (c : Word P → ℕ) (l : List (Word P)) (x z : Word P) (h : z ∈ l) :
    c (l.foldl (prefer c) x) ≤ c z := by
  induction l generalizing x with
  | nil => simp at h
  | cons a l ih =>
    rw [List.foldl_cons]
    rcases List.mem_cons.mp h with rfl|h
    · refine (fold_le _ _ _).trans ?_
      unfold prefer
      split <;> omega
    exact ih _ h

private theorem stable {c : Word P → ℕ} (h : ∀ x, c 0 ≤ c x) (l : List (Word P)) :
    l.foldl (prefer c) 0 = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.foldl_cons, prefer, ite_eq_right (h a).not_gt, ih]

variable [Fintype P]

noncomputable def enumeration (P : Type) [Fintype P] : List (Word P) := by
  classical
  exact (univ : Finset (Word P)).toList

theorem length : (enumeration P).length = 2 ^ Fintype.card P := by
  classical
  simp only [enumeration, length_toList, card_univ, Word, Fintype.card_fun,
    show Fintype.card F2 = 2 from rfl]

noncomputable def pick (c : Word P → ℕ) : Word P :=
  (enumeration P).foldl (prefer c) 0

theorem best (c : Word P → ℕ) (x : Word P) : c (pick c) ≤ c x := by
  classical
  exact tested c (enumeration P) 0 x (by simp [enumeration])

theorem pick_zero {c : Word P → ℕ} (h : ∀ x, c 0 ≤ c x) : pick c = 0 :=
  stable h _

end Trellis

end LatticeSurgery.Seam.Parallel.Initialization
