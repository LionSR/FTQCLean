/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.ReductionBasisSparse
import FTQCLean.FT.AharonovBenOr.ReductionReadPaid

/-!
# Reserving disjoint input and output names

Reserve slots at the extremes of the circuit are descendants of
different roots. Each substitution keeps those slots disjoint
from the paid events and from each other.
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

structure Paid (e : A ↪ J) (v : Terminal G J B) (u : Net G J A B) : Prop where
  right : v.Paid u
  fresh : ∀ i, e i ∉ (v.finish u).events
  sep : ∀ i j, e i ≠ v.marks j

theorem head_events (v : Terminal G J B) (a : Net G J C A) (u : Net G J A B) :
    (v.finish (a.thenDo u)).events = a.events ++ (v.finish u).events := by
  rcases v with ⟨_ | t, e⟩
  · rfl
  exact List.append_assoc _ _ _

theorem head_timed {a : Net G J C A} (ha : a.Timed) (ht : (v.finish u).Timed) :
    (v.finish (a.thenDo u)).Timed := by
  rcases v with ⟨_ | t, e⟩
  · exact ⟨ha, ht⟩
  exact ⟨⟨ha, ht.1⟩, ht.2⟩

variable [Nonempty A] [Nonempty B]

omit [Nonempty A] in
theorem Paid.reserved (h : Paid e v u) (P : Book G S m) (R : Reader G S m)
    (i : A) (j : Fin m) :
    (e i, j) ∉ ((v.expand P R).finish (P.grow u)).events := by
  intro hi
  have he := (v.reorder u P R).events.mem_iff.mpr hi
  rw [Net.events, List.mem_append] at he
  rcases he with ha | hb
  · exact h.fresh i (P.parent_mem _ _ ha)
  obtain ⟨x, y, _, hh⟩ := (R.panel _).loc _ hb
  exact h.sep i x (Prod.mk.inj hh).1.symm

theorem Paid.next (h : Paid e v u) (hs : P.Schedule w p) (L R : Reader G S m) :
    Paid (L.below e) (v.expand P R) (step P L e u) := by
  have hr := h.right.next hs R
  refine ⟨⟨head_timed ((L.panel _).timed L.timed) hr.timed, ?_, ?_⟩, ?_, ?_⟩
  · rw [step, head_events, List.nodup_append]
    refine ⟨L.panel_once _, hr.once, ?_⟩
    intro x hx y hy he
    obtain ⟨i, j, _, rfl⟩ := (L.panel _).loc _ hx
    exact h.reserved P R i j (he.symm ▸ hy)
  · intro i hi
    rw [step, head_events, List.mem_append] at hi
    rcases hi with ha | hb
    · obtain ⟨j, a, _, he⟩ := (L.panel _).loc _ ha
      exact h.sep j i.1 (Prod.mk.inj he).1
    exact hr.fresh i hb
  · intro i hi
    rw [step, head_events, List.mem_append] at hi
    exact hi.elim (L.panel_fresh _ i) (h.reserved P R i.1 _)
  exact fun i j he => h.sep i.1 j.1 (Prod.mk.inj he).1

end Entrance

end

end FTQCLean.AharonovBenOr.LevelReduction
