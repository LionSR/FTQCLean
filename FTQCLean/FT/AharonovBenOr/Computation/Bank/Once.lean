/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Bank.Labels

/-!
# Source positions and the two bank layers are disjoint
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Launch

open Selector PhysicalClock SupportedChannel

variable {x : Q} {ε μ : ℝ} {W : Target.SetUp Q}

open Stored

variable (x : Q) [Nonempty A] (u : Net G J A B)

theorem program_once (hn : u.events.Nodup) : (program x u).events.Nodup := by
  have ha : (prepare G x A).events.Nodup := spread_once (initGate G x) A
    (List.nodup_singleton ())
  have hb : (measure G x A).events.Nodup := spread_once (readGate G x) A
    (List.nodup_singleton ())
  rw [program, first, rest, Net.events, Net.events, Net.events_index, Net.events_index,
    Net.events_index, (includeNet_clock _ _).events]
  refine List.nodup_append'.mpr ⟨ha.map Sum.inl_injective, ?_, ?_⟩
  · refine List.nodup_append'.mpr ⟨hb.map (Sum.inr_injective.comp Sum.inl_injective),
      hn.map (Sum.inr_injective.comp Sum.inr_injective), ?_⟩
    intro i hi hj
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hi
    obtain ⟨b, _, h⟩ := List.mem_map.mp hj
    cases Sum.inr.inj h
  intro i hi hj
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hi
  rcases List.mem_append.mp hj with hh | hh
  · obtain ⟨b, _, h⟩ := List.mem_map.mp hh
    cases h
  obtain ⟨b, _, h⟩ := List.mem_map.mp hh
  cases h

theorem program_timed (ht : u.Timed) : (program x u).Timed :=
  ⟨(Net.timed_index _ _).mpr ((spread (initGate G x) A).timed True.intro),
    (Net.timed_index _ _).mpr ((spread (readGate G x) A).timed True.intro),
    (Net.timed_index _ _).mpr ((includeNet_clock x u).timed ht)⟩

theorem first_tick (x : Q) (G : Alphabet Q) (J : Type) (A : Ports) [Nonempty A] :
    (first G J x A).ticks = 1 :=
  (Net.ticks_index _ _).trans (spread (initGate G x) A).time

theorem program_ticks : (program x u).ticks = 1 + (1 + u.ticks) := by
  have h : (measure G x A).ticks = 1 := (spread (readGate G x) A).time
  rw [program, rest, Net.ticks, Net.ticks, first_tick, Net.ticks_index, Net.ticks_index,
    h, (includeNet_clock _ _).ticks]

end Launch

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
