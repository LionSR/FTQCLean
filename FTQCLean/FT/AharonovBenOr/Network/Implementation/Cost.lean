/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Implementation.Basic

/-!
# Occupied locations, workspace and time under a second compiler
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D S : Ports} {G H K : Alphabet Q} {J O : Type}
    {s t w m k r : ℕ} {μ η ε q : ℝ} {P : Book G S m} {c : Coding Q S}
namespace Implementation

variable {L : Implementation G H s}

theorem Fits.space_expand (h : L.Fits t w) (u : Net G J A B) :
    (L.expand u).space ≤ u.space * w := by
  induction u with
  | gate j g => rw [expand, Net.space_index]; exact h.space g
  | thenDo u v hu hv =>
    exact max_le (hu.trans (Nat.mul_le_mul_right _ (le_max_left _ _)))
      (hv.trans (Nat.mul_le_mul_right _ (le_max_right _ _)))
  | both u v hu hv =>
    rw [Net.space, add_mul]
    exact Nat.add_le_add hu hv
  | wires u i o hu => exact hu

theorem Fits.volume (h : L.Fits t w) (u : Net G J A B) :
    (L.expand u).events.length ≤ u.events.length * s := by
  induction u with
  | gate j g =>
    rw [expand, Net.events_index, List.length_map, Net.events, List.length_singleton, one_mul]
    exact h.count g
  | thenDo u v hu hv | both u v hu hv =>
    rw [expand, Net.events, Net.events, List.length_append, List.length_append, add_mul]
    exact Nat.add_le_add hu hv
  | wires u i o hu => exact hu

theorem Fits.nodup (h : L.Fits t w) (u : Net G J A B) (hu : u.events.Nodup) :
    (L.expand u).events.Nodup := by
  induction u with
  | gate j g =>
    rw [expand, Net.events_index]
    exact (h.once g).map (fun _ _ he => (Prod.mk.inj he).2)
  | thenDo u v ih jh | both u v ih jh =>
    obtain ⟨au, av, sep⟩ := List.nodup_append.mp hu
    refine List.nodup_append.mpr ⟨ih au, jh av, ?_⟩
    intro x hx y hy he
    exact sep _ (L.owner _ _ hx) _ (L.owner _ _ hy) (congrArg Prod.fst he)
  | wires u i o ih => exact ih hu

variable [DecidableEq J]

def compile (L : Implementation G H s) (u : Net G J A B) :=
  (L.expand u).packed

theorem Fits.compile (h : L.Fits t w) (u : Net G J A B)
    (hu : u.events.Nodup) (ht : u.Timed) :
    (L.compile u).Numbered ∧ (L.compile u).Timed ∧
      (L.compile u).ticks = u.ticks * t ∧ (L.compile u).space ≤ u.space * w ∧
      (L.compile u).events.length ≤ u.events.length * s :=
  ⟨Net.packed_numbered (h.nodup u hu), ((L.expand u).packed_timed).mpr (h.timed_expand u ht),
    (Net.packed_ticks _).trans (h.ticks_expand u),
    (Net.packed_space _).trans_le (h.space_expand u),
    (Net.packed_length _).trans_le (h.volume u)⟩

end Implementation

end

end FTQCLean.AharonovBenOr.LevelReduction
