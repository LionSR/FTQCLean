/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Selector.Menu

/-!
# Changing a menu preserves paths and occurrences
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Selector

open Stored

variable {x a : Q}

theorem embed_full (x : Q) (u : Net G J A B) (h : J → Bool) :
    (embed x u).full ((menu G x).intact J) h = u.full (G.intact J) h := by
  induction u with
  | gate => rfl
  | thenDo _ _ hu hv | both _ _ hu hv => rw [embed, Net.full, Net.full, hu, hv]
  | wires _ _ _ hu => rw [embed, Net.full, Net.full, hu]

theorem stored_path (G : Alphabet Q) (u : Circuit x J A B) (h : J → Bool) :
    (storeOn G u).path h = u.path h := by
  induction u with
  | gate => rfl
  | thenDo _ _ hu hv | both _ _ hu hv => rw [storeOn, Net.path, Net.path, hu, hv]
  | wires _ _ _ hu => rw [storeOn, Net.path, Net.path, hu]

structure SameClock (u : Net G J A B) (v : Net H J A B) : Prop where
  events : v.events = u.events
  ticks : v.ticks = u.ticks
  space : v.space = u.space
  timed : u.Timed → v.Timed

theorem embed_clock (x : Q) (u : Net G J A B) : SameClock u (embed x u) := by
  induction u with
  | gate => exact ⟨rfl, rfl, rfl, id⟩
  | thenDo _ _ hu hv | both _ _ hu hv =>
    constructor <;> simp only [embed, Net.events, Net.ticks, Net.space, Net.Timed,
      hu.events, hv.events, hu.ticks, hv.ticks, hu.space, hv.space]
    have := hu.timed
    have := hv.timed
    tauto
  | wires _ _ _ hu => exact ⟨hu.events, hu.ticks, hu.space, hu.timed⟩

theorem stored_clock (G : Alphabet Q) (u : Circuit x J A B) : SameClock u (storeOn G u) := by
  induction u with
  | gate => exact ⟨rfl, rfl, rfl, id⟩
  | thenDo _ _ hu hv | both _ _ hu hv =>
    constructor <;> simp only [storeOn, Net.events, Net.ticks, Net.space, Net.Timed,
      hu.events, hv.events, hu.ticks, hv.ticks, hu.space, hv.space]
    have := hu.timed
    have := hv.timed
    tauto
  | wires _ _ _ hu => exact ⟨hu.events, hu.ticks, hu.space, hu.timed⟩

end Selector

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
