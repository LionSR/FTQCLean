/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.ReductionReadResources
import FTQCLean.FT.AharonovBenOr.ReductionImplementationNames

/-!
# Adding decoder trees to a numbered source

The original source sites and terminal report names occupy
disjoint summands. The assignment is independent of the path,
noise rates, and all control outcomes.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F H K S : Ports} {G : Alphabet Q} {J O : Type}

variable {m k r : ℕ} {P : Book G S m} {c : Coding Q S}
open SupportedChannel

variable {α : A → Bool} {β : B → Bool} {δ : C → Bool}
    {U : Space Q B A} {V : Space (words S Q) B A}

namespace Release

def leaf (J : Type) (B : Ports) : B ↪ J ⊕ B :=
  ⟨Sum.inr, fun _ _ h => Sum.inr.inj h⟩

def front (u : Net G J A B) : Net G (J ⊕ B) A B := u.index Sum.inl

theorem paid (u : Net G J A B) (hn : u.events.Nodup) (ht : u.Timed) :
    (Terminal.root G (leaf J B)).Paid (front u) := by
  refine ⟨(Net.timed_index _ _).mpr ht, ?_, ?_⟩
  · change (front u).events.Nodup
    rw [front, Net.events_index]
    exact hn.map (fun _ _ he => Sum.inl.inj he)
  intro i hi
  change Sum.inr i ∈ (front u).events at hi
  rw [front, Net.events_index] at hi
  obtain ⟨j, _, he⟩ := List.mem_map.mp hi
  cases he

theorem expected (u : Net G J start B) [DecidableEq O] (f : Wire B Q → O) :
    (front u).expected f = u.expected f := by
  rw [Net.expected, front, Net.ideal_index]
  rfl

variable (P : Book G S m) (R : Reader G S m) [Nonempty S] [Nonempty B]

def tail (r : ℕ) (_u : Net G J A B) :
    Terminal G (sites m r (J ⊕ B)) (region S r B) :=
  (Terminal.root G (leaf J B)).compile P R r

def executed (r : ℕ) (u : Net G J A B) :=
  (tail P R r u).finish (P.compile r (front u))

abbrev fullTimeline (r : ℕ) (u : Net G J A B) (ht : (executed P R r u).Timed) :=
  (tail P R r u).timeline (P.compile r (front u)) ht

theorem fullTimeline_spec (r : ℕ) (u : Net G J A B) (ht : (executed P R r u).Timed) :
    Reorders (executed P R r u) (fullTimeline P R r u ht).net :=
  Terminal.timeline_spec _ _ ht

end Release

end

end FTQCLean.AharonovBenOr.LevelReduction
