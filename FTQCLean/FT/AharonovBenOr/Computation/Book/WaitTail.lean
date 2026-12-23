/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Book.Retainable

/-!
# Identifying the final physical wait on every output wire
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

def WaitTail : {A B : Ports} → Net G.clocked J A B → Prop
  | _, _, .gate _ g => g = none
  | _, _, .thenDo _ v => WaitTail v
  | _, _, .both u v => WaitTail u ∧ WaitTail v
  | _, _, .wires u _ _ => WaitTail u

theorem tail_index (v : Net G.clocked J A B) (f : J → I) :
    WaitTail (v.index f) ↔ WaitTail v := by
  induction v with
  | gate => rfl
  | thenDo _ _ _ h => exact h
  | both _ _ a b => exact and_congr a b
  | wires _ _ _ h => exact h

variable {u : Script G.clocked S S}

theorem tail_place {v : Script G.clocked A B} (hn : v.events.length ≤ m) :
    WaitTail (Script.place v hn) ↔ WaitTail v := by
  have he : WaitTail (Script.place v hn).forget ↔ WaitTail (Script.place v hn) :=
    tail_index _ _
  rw [Script.place_forget] at he
  exact he.symm

theorem tail_panel {v : Net G.clocked (Fin m) S S} (h : WaitTail v)
    (t : ℕ) (tag : stripe t → Fin m → J) : WaitTail (Panel.stripes v t tag).net := by
  induction t with
  | zero => exact (tail_index _ _).mpr h
  | succ t ih => exact ⟨ih _, (tail_index _ _).mpr h⟩

theorem tail_parallel (h : WaitTail u) (A : Ports) [Nonempty A] :
    WaitTail (parallelRecovery u A) :=
  tail_panel ((tail_place le_rfl).mpr h) (Fintype.card A - 1)
    (fun _ _ => ())

theorem tail_delay (G : Alphabet Q) (S : Ports) [Nonempty S] (t : ℕ) :
    WaitTail (passes (delayBlock G S) t) := by
  have h : WaitTail (delayBlock G S) :=
    tail_parallel (u := delaySymbol G) rfl S
  cases t <;> exact h

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
