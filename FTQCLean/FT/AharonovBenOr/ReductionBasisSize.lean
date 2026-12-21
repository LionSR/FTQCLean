/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.ReductionBasisPaid

/-!
# One recursion step with two physical interfaces

Both panels are serial in time. Their work qudits can be reused
between panels. No assumption about their relative sizes is needed.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F H K S : Ports} {G : Alphabet Q} {J O : Type}

variable {m k r : ℕ} {P : Book G S m} {c : Coding Q S}
namespace Entrance

variable {e : A ↪ J} {L R : Reader G S m}
    {w p : ℕ} {u : Net G J A B} {v : Terminal G J B}

theorem input_space (u : Net G J A B) : Fintype.card A ≤ u.space := by
  induction u with
  | gate => exact le_max_left _ _
  | thenDo _ _ hu _ => exact hu.trans (le_max_left _ _)
  | @both A _ C _ u v hu hv =>
    change Fintype.card (A ⊕ C) ≤ u.space + v.space
    rw [Fintype.card_sum]
    exact Nat.add_le_add hu hv
  | wires u i _ hu => exact (Fintype.card_congr i).trans_le hu

theorem head_time (v : Terminal G J B) (a : Net G J C A) (u : Net G J A B) :
    (v.finish (a.thenDo u)).ticks = a.ticks + (v.finish u).ticks := by
  rcases v with ⟨_ | t, e⟩
  · rfl
  exact Nat.add_assoc _ _ _

theorem head_space (v : Terminal G J B) (a : Net G J C A) (u : Net G J A B) :
    (v.finish (a.thenDo u)).space = max a.space (v.finish u).space := by
  rcases v with ⟨_ | t, e⟩
  · rfl
  exact max_assoc _ _ _

variable [Nonempty A] [Nonempty B]

theorem time (e : A ↪ J) (v : Terminal G J B) (u : Net G J A B) (hs : P.Schedule w p)
    (L R : Reader G S m) :
    ((v.expand P R).finish (step P L e u)).ticks ≤
      (v.finish u).ticks * (L.body.ticks + (w + R.body.ticks)) := by
  rw [step, head_time, (L.panel _).time, mul_add]
  exact Nat.add_le_add (Nat.le_mul_of_pos_left _ (v.finish u).ticks_pos) (v.step_time u hs R)

theorem space (e : A ↪ J) (v : Terminal G J B) (u : Net G J A B) (hs : P.Schedule w p)
    (L R : Reader G S m) :
    ((v.expand P R).finish (step P L e u)).space ≤
      (v.finish u).space * max L.body.space (max p R.body.space) := by
  rw [step, head_space, (L.panel _).space]
  exact max_le (Nat.mul_le_mul (input_space (v.finish u)) (le_max_left _ _))
    ((v.step_space u hs R).trans (Nat.mul_le_mul_left _ (le_max_right _ _)))

end Entrance

end

end FTQCLean.AharonovBenOr.LevelReduction
