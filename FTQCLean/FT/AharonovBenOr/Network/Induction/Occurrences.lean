/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Induction.Threshold

/-!
# Draw the faults directly on the compiled circuit

The finite law is indexed by occurrences that actually appear in
the schedule. A missing address has no random variable. The padded
tree used in counting is eliminated from the measured result.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {A B C D E F Q X Y Z : Ports}

open PhysicalClock

variable {G : Alphabet Q} {S : Ports} {m r k w p : ℕ} {J O Ω : Type}
    [DecidableEq J] (P : Book G S m)

namespace Book

def locations (r : ℕ) (u : Net G J A B) : Finset (J × Address m r) :=
  ((P.compile r u).events.map (address m r J)).toFinset

abbrev Occurrence (r : ℕ) (u : Net G J A B) := ↥(P.locations r u)

theorem occurrence_count {u : Net G J A B} (hn : (P.compile r u).events.Nodup) :
    Fintype.card (P.Occurrence r u) = (P.compile r u).events.length := by
  rw [Fintype.card_coe, locations,
    List.toFinset_card_of_nodup (hn.map (address m r J).injective), List.length_map]

def locate (r : ℕ) (u : Net G J A B) (j : J × Address m r) : Option (P.Occurrence r u) :=
  if h : j ∈ P.locations r u then some ⟨j, h⟩ else none

theorem locate_iff (u : Net G J A B) (j : J × Address m r) (x : P.Occurrence r u) :
    P.locate r u j = some x ↔ j = x.val := by
  constructor
  · unfold locate
    split
    · exact fun he => congrArg Subtype.val (Option.some.inj he)
    simp
  rintro rfl
  simp [locate, x.property]

theorem locate_once [Fintype J] (r : ℕ) (u : Net G J A B) : ReuseLE (P.locate r u) 1 :=
  reuseLE_one _ fun i j a hi hj =>
    ((P.locate_iff u i a).mp hi).trans ((P.locate_iff u j a).mp hj).symm

def flag (u : Net G J A B) (F : Finset (P.Occurrence r u)) (i : sites m r J) : Bool :=
  decide (address m r J i ∈ F.image Subtype.val)

theorem flagged (u : Net G J A B) (F : Finset (P.Occurrence r u)) (i : sites m r J) :
    P.flag u F i = true ↔ ∃ a ∈ F, address m r J i = a.val := by
  simp only [flag, decide_eq_true_eq, mem_image]
  exact exists_congr fun _ => and_congr_right fun _ => eq_comm

theorem flag_eq [Fintype J] (u : Net G J A B) (F : Finset (P.Occurrence r u)) :
    P.flag u F = flatten m r (marks (pull (P.locate r u) F)) := by
  funext i
  rw [Bool.eq_iff_iff, P.flagged, physical_hit]
  exact exists_congr fun a => and_congr_right fun _ => (P.locate_iff u _ a).symm

variable [Fintype Ω] [DecidableEq O]

/-- Unaveraged quantum execution depends on the recorded fault set and
on any additional side information sampled in the very same draw. -/
def measured (c : Coding Q S) (r : ℕ) (u : Net G J start B) (f : Wire B Q → O)
    (law : FaultRecordLaw (P.Occurrence r u) Ω)
    (d : Finset (P.Occurrence r u) × Ω → Hardware G (sites m r J)) : O → ℝ :=
  mix law fun x => SupportedChannel.born (f ∘ c.outcome r B)
    (((P.compile r u).run (P.flag u x.1) (d x)).map 1)

theorem measured_eq [Fintype J] (c : Coding Q S) (r : ℕ)
    (u : Net G J start B) (f : Wire B Q → O)
    (law : FaultRecordLaw (P.Occurrence r u) Ω)
    (d : Finset (P.Occurrence r u) × Ω → Hardware G (sites m r J)) :
    P.measured c r u f law d = P.average c r u f (P.locate r u) law d := by
  unfold measured average output execute
  simp only [flag_eq]

end Book

end

end FTQCLean.AharonovBenOr.LevelReduction
