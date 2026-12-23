/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Exposure.Bound
import FTQCLean.FT.AharonovBenOr.Network.Basis.Coherent

/-!
# Every physical subdraw can use the path lemma for its ambient marked set
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Seam

open PhysicalClock SupportedChannel SignedClock RecordChronology

variable {W : Target.SetUp Q} {c : Code Q S} {v : Script H S S}
    {P : Book G S m} {L R : Reader G S m}

def selective (d : Hardware G J) (e : J → Bool) : Hardware G J where
  replace j g := if e j then d.replace j g else G.gate g
  complete j g := by
    split
    · exact d.complete j g
    exact G.complete g

theorem enlarge {e f : J → Bool} (h : ∀ j, e j → f j)
    (u : Net G J A B) (d : Hardware G J) :
    u.run e d = u.run f (selective d e) := by
  induction u with
  | gate j g =>
    by_cases hj : e j
    · simp [Net.run, selective, hj, h j hj]
    simp [Net.run, selective, hj]
  | thenDo _ _ a b | both _ _ a b => rw [Net.run, Net.run, a, b]
  | wires _ _ _ a => rw [Net.run, Net.run, a]

open Entrance

variable [DecidableEq J] [Nonempty S] [Nonempty A] [Nonempty B]
    {u : Net G J A B} {E F : Finset (Occurrence P L R r u)}

theorem inside [Fintype J] (h : E ⊆ F) (i) :
    Entrance.flags P L R u E i → Entrance.flags P L R u F i := by
  rw [struck, struck]
  exact fun ⟨j, hj, he⟩ => ⟨j, h hj, he⟩

def working (P : Book G S m) (L : Reader G S m) (r : ℕ) (u : Net G J A B) :=
  Entrance.compile P L r (initial J A B) (front u)

omit [Nonempty A] [Nonempty B] [DecidableEq J] in
theorem part (T : Terminal G J B) (u : Net G J A B) :
    u.events.Sublist (T.finish u).events := by
  rcases T with ⟨_ | y, _⟩
  · exact .refl _
  exact List.sublist_append_left _ _

end Seam

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
