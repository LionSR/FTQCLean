/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Basis.Resources
import FTQCLean.FT.AharonovBenOr.Network.Implementation.Names

/-!
# An input-independent circuit with two physical interfaces

The three summands label logical events, incoming symbols and reports.
The supplied word is never inspected by the compiler or scheduler.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F H K S : Ports} {G : Alphabet Q} {J O : Type}

variable {m k r : ℕ} {P : Book G S m} {c : Coding Q S}
namespace Entrance

def initial (J : Type) (A B : Ports) : A ↪ (J ⊕ A) ⊕ B :=
  ⟨fun i => Sum.inl (Sum.inr i), fun _ _ h => Sum.inr.inj (Sum.inl.inj h)⟩

def final (J : Type) (A B : Ports) : B ↪ (J ⊕ A) ⊕ B :=
  ⟨Sum.inr, fun _ _ h => Sum.inr.inj h⟩

def front (u : Net G J A B) : Net G ((J ⊕ A) ⊕ B) A B :=
  u.index (fun j => Sum.inl (Sum.inl j))

theorem paid (u : Net G J A B) (hn : u.events.Nodup) (ht : u.Timed) :
    Paid (initial J A B) (Terminal.root G (final J A B)) (front u) := by
  refine ⟨⟨(Net.timed_index _ _).mpr ht, ?_, ?_⟩, ?_, ?_⟩
  · change (front u).events.Nodup
    rw [front, Net.events_index]
    exact hn.map (fun _ _ he => Sum.inl.inj (Sum.inl.inj he))
  · intro i hi
    change Sum.inr i ∈ (front u).events at hi
    rw [front, Net.events_index] at hi
    obtain ⟨j, _, he⟩ := List.mem_map.mp hi
    cases he
  · intro i hi
    change Sum.inl (Sum.inr i) ∈ (front u).events at hi
    rw [front, Net.events_index] at hi
    obtain ⟨j, _, he⟩ := List.mem_map.mp hi
    cases he
  intro i j he
  cases he

theorem expected_front (u : Net G J A B) (x : Wire A Q) [DecidableEq O] (f : Wire B Q → O) :
    expected (front u) x f = expected u x f := by
  rw [expected, front, Net.ideal_index]
  rfl

variable (P : Book G S m) (L R : Reader G S m) [Nonempty S] [Nonempty A] [Nonempty B]

def tail (r : ℕ) (_u : Net G J A B) :=
  (Terminal.root G (final J A B)).compile P R r

def executed (r : ℕ) (u : Net G J A B) :=
  (tail P R r u).finish (compile P L r (initial J A B) (front u))

abbrev fullTimeline (r : ℕ) (u : Net G J A B) (ht : (executed P L R r u).Timed) :=
  (tail P R r u).timeline (compile P L r (initial J A B) (front u)) ht

theorem fullTimeline_spec (r : ℕ) (u : Net G J A B) (ht : (executed P L R r u).Timed) :
    Reorders (executed P L R r u) (fullTimeline P L R r u ht).net :=
  Terminal.timeline_spec _ _ ht

end Entrance

end

end FTQCLean.AharonovBenOr.LevelReduction
