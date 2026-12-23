/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Memory.Weave
import FTQCLean.FT.AharonovBenOr.Network.Induction.UniformLine
import FTQCLean.FT.AharonovBenOr.Network.Circuit.Volume

/-!
# Simultaneous instances of a rectangular circuit with private occurrences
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

def UniqueTag (tag : S → J → I) :=
  ∀ i j k l, tag i j = tag k l → i = k ∧ j = l

structure Rack (u : Net G J A B) (tag : S → J → I) where
  net : Net G I (grid A S) (grid B S)
  time : net.ticks = u.ticks
  width : net.space = Fintype.card S * u.space
  timed : u.Timed → net.Timed
  inside : ∀ i ∈ net.events, ∃ s j, tag s j = i
  once : u.events.Nodup → UniqueTag tag → net.events.Nodup
  paths : ∀ h, net.path h ≤ bunch (fun s => u.path (h ∘ tag s))

namespace Rack

variable {u : Net G J A B}

def single (u : Net G J A B) (tag : one → J → I) : Rack u tag where
  net := (u.index (tag ())).wires (loneColumn A) (loneColumn B)
  time := Net.ticks_index _ _
  width := by
    change (u.index _).space = Fintype.card Unit * u.space
    rw [Net.space_index, Fintype.card_unit, one_mul]
  timed := (Net.timed_index _ _).mpr
  inside i hi := by
    rw [Net.events, Net.events_index] at hi
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hi
    exact ⟨(), j, rfl⟩
  once hu ht := by
    rw [Net.events, Net.events_index]
    exact hu.map fun _ _ he => (ht _ _ _ _ he).2
  paths h := by
    rw [Net.path, Net.path_index]
    exact bunch_one (fun i => u.path (h ∘ tag i))

def pair (tag : side S T → J → I)
    (l : Rack u (S := S) (tag ∘ Sum.inl)) (r : Rack u (S := T) (tag ∘ Sum.inr)) :
    Rack u tag where
  net := (l.net.both r.net).wires (across A S T) (across B S T)
  time := by rw [Net.ticks, Net.ticks, l.time, r.time, max_self]
  width := by
    change l.net.space + r.net.space = Fintype.card (S ⊕ T) * u.space
    rw [l.width, r.width, Fintype.card_sum, add_mul]
  timed h := ⟨l.timed h, r.timed h, l.time.trans r.time.symm⟩
  inside i hi := by
    rw [Net.events, Net.events] at hi
    rcases List.mem_append.mp hi with h | h
    · obtain ⟨j, k, hk⟩ := l.inside i h
      exact ⟨.inl j, k, hk⟩
    obtain ⟨j, k, hk⟩ := r.inside i h
    exact ⟨.inr j, k, hk⟩
  once hu ht := by
    rw [Net.events, Net.events, List.nodup_append]
    refine ⟨l.once hu ?_, r.once hu ?_, ?_⟩
    · intro i j k n he
      obtain ⟨hi, hj⟩ := ht (.inl i) j (.inl k) n he
      exact ⟨Sum.inl.inj hi, hj⟩
    · intro i j k n he
      obtain ⟨hi, hj⟩ := ht (.inr i) j (.inr k) n he
      exact ⟨Sum.inr.inj hi, hj⟩
    intro i hi j hj he
    obtain ⟨a, k, rfl⟩ := l.inside _ hi
    obtain ⟨b, n, rfl⟩ := r.inside _ hj
    exact Sum.inl_ne_inr (ht (.inl a) k (.inr b) n he).1
  paths h := by
    refine le_trans ?_ (bunch_pair (S := S) (T := T) _)
    apply Submodule.map_mono
    apply Submodule.span_le.mpr
    rintro _ ⟨M, hm, N, hn, rfl⟩
    exact parallel_mem (l.paths _ hm) (r.paths _ hn)

end Rack

end Stored

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
