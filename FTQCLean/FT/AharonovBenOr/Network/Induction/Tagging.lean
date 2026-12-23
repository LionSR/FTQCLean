/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Induction.Script
import FTQCLean.FT.AharonovBenOr.Network.Circuit.Pairs

/-!
# Fresh occurrence names for physical scripts

Construct a disjoint address type by recursion on the circuit.
An injection into a shared recipe slot set is chosen only once,
after scheduling. All legal faults refer to the compiled net.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {A B C D E F Q X Y Z : Ports}

variable {G : Alphabet Q}

namespace Script

structure Tagged (u : Script G A B) where
  keys : Ports
  net : Net G keys A B
  erases : net.forget = u
  once : net.events.Nodup
  size : Fintype.card keys = u.events.length

theorem twice_once {u : Script G A B} {v : Script G C D} (t : Tagged u) (s : Tagged v) :
    ((t.net.index (Sum.inl (β := s.keys))).events ++
      (s.net.index (Sum.inr (α := t.keys))).events).Nodup := by
  rw [Net.events_index, Net.events_index]
  refine List.nodup_append'.mpr ⟨t.once.map Sum.inl_injective, s.once.map Sum.inr_injective, ?_⟩
  intro i hi hj
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp hi
  obtain ⟨y, _, hy⟩ := List.mem_map.mp hj
  cases hy

theorem twice_size {u : Script G A B} {v : Script G C D} (t : Tagged u) (s : Tagged v) :
    Fintype.card (side t.keys s.keys) = (u.events ++ v.events).length := by
  change Fintype.card (t.keys ⊕ s.keys) = _
  rw [Fintype.card_sum, t.size, s.size, List.length_append]

def tag : {A B : Ports} → (u : Script G A B) → Tagged u
  | _, _, .gate _ g =>
    ⟨one, .gate () g, rfl, List.nodup_singleton _, Fintype.card_unit⟩
  | _, _, .thenDo u v =>
    let t := tag u
    let s := tag v
    ⟨side t.keys s.keys, (t.net.index Sum.inl).thenDo (s.net.index Sum.inr),
      congrArg₂ Net.thenDo ((Net.forget_index _ _).trans t.erases)
        ((Net.forget_index _ _).trans s.erases),
      twice_once t s, twice_size t s⟩
  | _, _, .both u v =>
    let t := tag u
    let s := tag v
    ⟨side t.keys s.keys, (t.net.index Sum.inl).both (s.net.index Sum.inr),
      congrArg₂ Net.both ((Net.forget_index _ _).trans t.erases)
        ((Net.forget_index _ _).trans s.erases),
      twice_once t s, twice_size t s⟩
  | _, _, .wires u d e =>
    let t := tag u
    ⟨t.keys, t.net.wires d e, congrArg (fun w => Net.wires w d e) t.erases,
      t.once, t.size⟩

variable (u : Script G A B) {m : ℕ} (h : u.events.length ≤ m)

def slot : (tag u).keys ↪ Fin m :=
  Classical.choice (Function.Embedding.nonempty_of_card_le (by
    rw [(tag u).size, Fintype.card_fin]
    exact h))

def place := (tag u).net.index (slot u h)

theorem place_once : (place u h).events.Nodup := by
  rw [place, Net.events_index]
  exact (tag u).once.map (slot u h).injective

theorem place_forget : (place u h).forget = u :=
  (Net.forget_index _ _).trans (tag u).erases

theorem place_ticks : (place u h).ticks = u.ticks := by
  rw [← Net.forget_ticks, place_forget]

theorem place_space : (place u h).space = u.space := by
  rw [← Net.forget_space, place_forget]

theorem place_timed : (place u h).Timed ↔ u.Timed := by
  rw [← Net.forget_timed, place_forget]

theorem place_branch (a : Fin m → Bool) (d : Hardware G (Fin m))
    (i : ((place u h).run a d).Index) :
    ∃ k ≤ tally a, Branch u k (((place u h).run a d).op i) := by
  refine ⟨_, (place u h).fired_le a (place_once u h), ?_⟩
  have hv := Net.run_branch a d (place u h) i
  rwa [place_forget] at hv

end Script

end

end FTQCLean.AharonovBenOr.LevelReduction
