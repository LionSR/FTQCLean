/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Pulse.Splice

/-!
# The reserved input symbols remain physical and separate at every level
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Seam

open PhysicalClock SupportedChannel

variable {W : Target.SetUp Q} {c : Code Q S} {v : Script H S S}
    {P : Book G S m} {R : Reader G S m}

open Entrance

variable {p : J → Bool} {e : A ↪ J} {u : Net G J A B}

structure Present (u : Net G J A B) (e : A ↪ J) (p : J → Bool) : Prop where
  active : ∀ i, p (e i)
  once : (u.events.filter p).Nodup
  fresh : ∀ i, e i ∉ u.events.filter p

theorem Present.next [Nonempty A] (h : Present u e p) (L : Reader G S m)
    (hs : P.Schedule d b) : Present (step P L e u) (L.below e) (child p) := by
  refine ⟨fun i => h.active i.1, ?_, ?_⟩
  · rw [step, Net.events, List.filter_append, List.nodup_append]
    refine ⟨(L.panel_once _).filter _, grow_active hs _ h.once, ?_⟩
    intro x hx y hy he
    obtain ⟨i, j, _, rfl⟩ := (L.panel _).loc _ (List.mem_filter.mp hx).1
    exact h.fresh i (parent_active P _ _ (he.symm ▸ hy))
  intro i hi
  rw [step, Net.events, List.filter_append, List.mem_append] at hi
  rcases hi with h₁ | h₂
  · exact L.panel_fresh _ i (List.mem_filter.mp h₁).1
  exact h.fresh i.1 (parent_active P _ _ h₂)

theorem retain_basis (h : Present u e p) (z : J → Bool) :
    retain p z ∘ e = z ∘ e := by
  funext i
  simp [retain, h.active]

theorem scope_step [Nonempty A] (L : Reader G S m) (P : Book G S m)
    (hu : ∀ i ∈ u.events, p i) (he : ∀ i, p (e i)) :
    ∀ j ∈ (step P L e u).events, child p j := by
  intro j hj
  rw [step, Net.events, List.mem_append] at hj
  rcases hj with hh | hh
  · obtain ⟨i, t, _, rfl⟩ := (L.panel _).loc _ hh
    exact he i
  exact hu _ (P.parent_mem u j hh)

end Seam

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
