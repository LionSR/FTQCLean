/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Read.Joint
import FTQCLean.FT.AharonovBenOr.Network.Circuit.Volume

/-!
# Timing and occurrence accounting for physical readout

The terminal addresses are reserved outside the physical event
list. A level expansion uses each new location at most once and
keeps the new terminal addresses out of the event list.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F H K S : Ports} {G : Alphabet Q} {J O : Type}

variable {m k r : ℕ} {P : Book G S m} {c : Coding Q S}
open SupportedChannel

variable {α : A → Bool} {β : B → Bool} {δ : C → Bool}
    {U : Space Q B A} {V : Space (words S Q) B A}

theorem Net.output_space (u : Net G J A B) : Fintype.card B ≤ u.space := by
  induction u with
  | gate => exact le_max_right _ _
  | thenDo _ _ _ hv => exact hv.trans (le_max_right _ _)
  | @both _ B _ D u v hu hv =>
    change Fintype.card (B ⊕ D) ≤ u.space + v.space
    rw [Fintype.card_sum]
    exact Nat.add_le_add hu hv
  | wires u _ o hu => exact (Fintype.card_congr o).trans_le hu

namespace Terminal

variable {u : Net G J A B} {v : Terminal G J B} {w p : ℕ}

structure Paid (v : Terminal G J B) (u : Net G J A B) : Prop where
  timed : (v.finish u).Timed
  once : (v.finish u).events.Nodup
  fresh : ∀ i, v.marks i ∉ (v.finish u).events

variable [Nonempty B]

theorem reorder (v : Terminal G J B) (u : Net G J A B)
    (P : Book G S m) (R : Reader G S m) :
    Reorders ((P.grow (v.finish u)).thenDo (R.panel v.marks).net)
      ((v.expand P R).finish (P.grow u)) := by
  rcases v with ⟨_ | t, e⟩
  · exact .refl _
  exact .assoc _ _ _

theorem Paid.next (h : v.Paid u) (hs : P.Schedule w p) (R : Reader G S m) :
    (v.expand P R).Paid (P.grow u) := by
  have hr := v.reorder u P R
  have sep (i : B) (j : Fin m) : (v.marks i, j) ∉ (P.grow (v.finish u)).events :=
    fun hx => h.fresh i (P.parent_mem _ _ hx)
  refine ⟨hr.timed ⟨hs.timed_grow _ h.timed, (R.panel _).timed R.timed⟩, ?_, ?_⟩
  · apply hr.events.nodup_iff.mp
    rw [Net.events, List.nodup_append]
    refine ⟨hs.once_grow _ h.once, R.panel_once _, ?_⟩
    intro x hx y hy he
    obtain ⟨i, a, _, rfl⟩ := (R.panel _).loc _ hy
    exact sep i a (he ▸ hx)
  intro i hi
  have hh := hr.events.mem_iff.mpr hi
  rw [Net.events, List.mem_append] at hh
  exact hh.elim (sep i.1 (R.last i.2)) (R.panel_fresh _ i)

theorem step_time (v : Terminal G J B) (u : Net G J A B) (hs : P.Schedule w p) (R : Reader G S m) :
    ((v.expand P R).finish (P.grow u)).ticks ≤ (v.finish u).ticks * (w + R.body.ticks) := by
  rw [← (v.reorder u P R).ticks, Net.ticks, hs.ticks_grow, (R.panel _).time, mul_add]
  exact Nat.add_le_add_left (Nat.le_mul_of_pos_left _ (v.finish u).ticks_pos) _

theorem step_space (v : Terminal G J B) (u : Net G J A B)
    (hs : P.Schedule w p) (R : Reader G S m) :
    ((v.expand P R).finish (P.grow u)).space ≤ (v.finish u).space * max p R.body.space := by
  refine (v.reorder u P R).space.trans ?_
  rw [Net.space, (R.panel _).space]
  exact max_le ((hs.space_grow _).trans (Nat.mul_le_mul_left _ (le_max_left _ _)))
    (Nat.mul_le_mul (v.finish u).output_space (le_max_right _ _))

end Terminal

end

end FTQCLean.AharonovBenOr.LevelReduction
