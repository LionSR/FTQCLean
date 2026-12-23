/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Basis.Circuit

/-!
# The hardware occurrence set of the combined computation

Addresses include both panels. Only the occupied addresses are
possible fault sites, including paid waits and discard operations.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F H K S : Ports} {G : Alphabet Q} {J O : Type}

variable {m k r : ℕ} {P : Book G S m} {c : Coding Q S}
open PhysicalClock

namespace Entrance

variable (P : Book G S m) (L R : Reader G S m) [Nonempty S] [Nonempty A] [Nonempty B]

def addressed (r : ℕ) (u : Net G J A B) :=
  (executed P L R r u).index (address m r ((J ⊕ A) ⊕ B))

variable [DecidableEq J]

abbrev Occurrence (r : ℕ) (u : Net G J A B) := (addressed P L R r u).Live

theorem count {u : Net G J A B} (hn : (executed P L R r u).events.Nodup) :
    Fintype.card (Occurrence P L R r u) = (executed P L R r u).events.length := by
  rw [Fintype.card_coe, addressed, Net.events_index,
    List.toFinset_card_of_nodup (hn.map (address m r ((J ⊕ A) ⊕ B)).injective), List.length_map]

def locate (r : ℕ) (u : Net G J A B) (j : ((J ⊕ A) ⊕ B) × Address m r) :
    Option (Occurrence P L R r u) :=
  if h : j ∈ (addressed P L R r u).events.toFinset then some ⟨j, h⟩ else none

theorem locate_iff (u : Net G J A B) (j : ((J ⊕ A) ⊕ B) × Address m r) (x : Occurrence P L R r u) :
    locate P L R r u j = some x ↔ j = x.val := by
  constructor
  · unfold locate
    split
    · exact fun he => congrArg Subtype.val (Option.some.inj he)
    simp
  rintro rfl
  simp [locate, x.property]

variable [Fintype J]

theorem once (r : ℕ) (u : Net G J A B) : ReuseLE (locate P L R r u) 1 :=
  reuseLE_one _ fun i j a hi hj =>
    ((locate_iff P L R u i a).mp hi).trans ((locate_iff P L R u j a).mp hj).symm

def flags (u : Net G J A B) (F : Finset (Occurrence P L R r u)) :=
  flatten m r (marks (pull (locate P L R r u) F))

theorem struck (u : Net G J A B) (F : Finset (Occurrence P L R r u))
    (i : sites m r ((J ⊕ A) ⊕ B)) :
    flags P L R u F i = true ↔ ∃ a ∈ F, address m r ((J ⊕ A) ⊕ B) i = a.val := by
  rw [flags, physical_hit]
  exact exists_congr fun a => and_congr_right fun _ => locate_iff P L R u _ a

end Entrance

end

end FTQCLean.AharonovBenOr.LevelReduction
