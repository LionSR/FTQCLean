/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Memory.Rectangle
import FTQCLean.FT.AharonovBenOr.Network.Circuit.Volume

/-!
# Physical clock and non-overlapping occurrence sets of the classical book
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Stored

variable {x a : Q}

attribute [local instance] cellPins rowPins

theorem body_schedule (x : Q) (g : Op) (e : Slots g.take ↪ Fin m) :
    (body x g e).events.Nodup ∧ (body x g e).Timed ∧ (body x g e).ticks = 3 ∧
    (body x g e).space ≤ max (Fintype.card g.take) (Fintype.card g.give) * 25 := by
  let _ := input_pins g
  have ha := line_tick (G := alphabet x) Op.copy (first e)
  have hb := line_tick (G := alphabet x) Op.vote (second e)
  have hc := line_tick (G := alphabet x) g (third e)
  refine ⟨?_, ⟨⟨ha.timed, hb.timed⟩, hc.timed⟩, ?_, ?_⟩
  · refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨ha.once, hb.once, ?_⟩, hc.once, ?_⟩
    · intro i hi j hj hij
      obtain ⟨s, rfl⟩ := (ha.used i).mp hi
      obtain ⟨t, rfl⟩ := (hb.used j).mp hj
      exact Sum.inl_ne_inr (e.injective hij)
    intro i hi j hj hij
    obtain ⟨t, rfl⟩ := (hc.used j).mp hj
    rcases List.mem_append.mp hi with hi | hi
    · obtain ⟨s, rfl⟩ := (ha.used i).mp hi
      exact Sum.inl_ne_inr (e.injective hij)
    obtain ⟨s, rfl⟩ := (hb.used i).mp hi
    exact Sum.inl_ne_inr (Sum.inr.inj (e.injective hij))
  · simp only [body, repair, Net.ticks, ha.ticks, hb.ticks]
    exact congrArg (2 + ·) hc.ticks
  simp only [body, repair, Net.space, ha.space, hb.space]
  erw [hc.space]
  change max (max (Fintype.card (grid g.take Cell) * 5)
    (Fintype.card (grid g.take Cell) * 5)) (5 * arity g.take g.give) ≤
      arity g.take g.give * 25
  rw [max_self]
  cases g <;> decide

theorem schedule (x : Q) : (book x).Schedule 3 25 :=
  ⟨fun g => (body_schedule x g (assign g)).1,
    fun g => (body_schedule x g (assign g)).2.1,
    fun g => (body_schedule x g (assign g)).2.2.1,
    fun g => (body_schedule x g (assign g)).2.2.2⟩

end Stored

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
