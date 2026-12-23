/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Induction.Banked
import FTQCLean.FT.AharonovBenOr.Network.Circuit.Schedule

/-!
# Allocating addresses to copies of a recovery

An injection preserves the one-fault budget, including when only
a subset of the available addresses is actually used. No change of
the underlying record law or of the hardware is needed.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {A B C D E F Q X Y Z : Ports}

variable {G : Alphabet Q} {m n : ℕ} {S : Ports} {c : Coding Q S}

theorem tally_index (e : Fin n ↪ Fin m) (h : Fin m → Bool) :
    tally (h ∘ e) ≤ tally h := by
  rw [tally_eq_filter_card, tally_eq_filter_card, ← Finset.card_map e]
  refine card_le_card ?_
  intro i hi
  obtain ⟨a, ha, rfl⟩ := mem_map.mp hi
  exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ha).2⟩

theorem Repair.index {u : Stage G n S A A} (hu : Repair c u) (e : Fin n ↪ Fin m) :
    Repair c (u.index e) := by
  constructor
  · rw [Net.path_index]
    exact hu.quiet
  intro h ht
  rw [Net.path_index]
  exact hu.noisy _ ((tally_index e h).trans ht)

theorem Banked.index {u : Stage G n S A A} (hu : Banked c u) (e : Fin n ↪ Fin m) :
    Banked c (u.index e) := by
  induction hu with
  | single a => exact .single (a.index e)
  | pair _ _ a b => exact .pair a b
  | move d _ a => exact .move d a

theorem Net.only_once {u : Net G (Fin n) A B} {e : Fin n ↪ Fin m}
    (h : (u.index e).events.Nodup) : u.events.Nodup := by
  rw [events_index] at h
  exact List.Nodup.of_map e h

end

end FTQCLean.AharonovBenOr.LevelReduction
