/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Circuit.AddressedFaultBudget
import FTQCLean.FT.AharonovBenOr.Gadget.Recovery.ExtractionFaultHistory

/-!
# Shared physical occurrence charge for a dit recovery

A scheduled extraction gate stays in one column and a private terminal
gate stays in one lane. The proof charges marked time positions before
it projects to coordinates, so coincident spatial coordinates cannot
make independently occurring replacements free.
-/

open Matrix Finset

namespace FTQCLean.AharonovBenOr.RecoveryFaultSets

open AddressedFaultSupport JointExtractionFault RecoveryLaneFault RecoveryFaultLocations
open RepeatedExtraction FeedbackGate QuantumCircuit

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]

local notation "Ports" => PrivateReports.Site I p
local notation "W" => Word I p

theorem extraction_ports_column (visits : List (I × I))
    (g : Gate (fun _ : RepeatedExtraction.Site I I => ZMod p))
    (hg : g ∈ addressedExtraction visits) :
    ∃ i : I, ∀ x ∈ g.ports, x.2 = i := by
  obtain ⟨v, _, rfl⟩ : ∃ v ∈ visits, addressed (extractionGate v) = g := by
    rw [addressedExtraction, extractionSchedule, List.map_map] at hg
    exact List.mem_map.mp hg
  refine ⟨v.2, ?_⟩
  intro x hx
  change x ∈ {(none, v.2), (some v.1, v.2)} at hx
  rcases Finset.mem_insert.mp hx with h | h
  · exact congrArg Prod.snd h
  · exact congrArg Prod.snd (Finset.mem_singleton.mp h)

theorem ExtractionHistory.card_coordinates_le_replacements {s : Schedule I}
    (H : ExtractionHistory s p) : H.coordinates.card ≤ replacementCount H.steps := by
  unfold ExtractionHistory.coordinates
  refine card_image_faultPorts_le_count Prod.snd _ ?_
  intro g hg
  obtain ⟨i, hi⟩ := extraction_ports_column s.visits g (H.schedule_eq ▸ hg)
  exact card_image_ports_le_one_of_constant Prod.snd g i hi

theorem TailHistory.card_coordinates_le_replacements {C : LinearCode (ZMod p) I} {q : ℕ}
    {order : List I} {waits : List Ports} (T : TailHistory C q order waits) :
    T.coordinates.card ≤ replacementCount T.steps := by
  unfold TailHistory.coordinates
  refine card_image_faultPorts_le_count Prod.fst _ ?_
  intro g hg
  obtain ⟨i, hi⟩ := tailWithWaits_ports C q order waits g (T.schedule_eq ▸ hg)
  exact card_image_ports_le_one_of_constant Prod.fst g i
    (fun x hx => (PrivateReports.mem_laneSites i x).mp (hi hx))

/-- The append starts after the prefix; a marked position in one list
never gets deduplicated against an occurrence in the other list. -/
def appendCharge {s : Schedule I} {C : LinearCode (ZMod p) I} {q : ℕ}
    {waits : List Ports} (H : ExtractionHistory s p) (T : TailHistory C q s.order waits) : ℕ :=
  replacementCount H.steps + replacementCount T.steps

theorem card_union_coordinates_le_appendCharge {s : Schedule I}
    {C : LinearCode (ZMod p) I} {q : ℕ} {waits : List Ports}
    (H : ExtractionHistory s p) (T : TailHistory C q s.order waits) :
    (H.coordinates ∪ T.coordinates).card ≤ appendCharge H T :=
  (Finset.card_union_le _ _).trans
    (Nat.add_le_add H.card_coordinates_le_replacements T.card_coordinates_le_replacements)

theorem extraction_card_le_appendCharge {s : Schedule I}
    {C : LinearCode (ZMod p) I} {q : ℕ} {waits : List Ports}
    (H : ExtractionHistory s p) (T : TailHistory C q s.order waits) :
    H.coordinates.card ≤ appendCharge H T :=
  H.card_coordinates_le_replacements.trans (Nat.le_add_right _ _)

/-- If both stages are unmarked their matrices are exactly the scheduled
ideal matrices, including the identity contribution of scheduled waits. -/
theorem appendCharge_zero_evaluations {s : Schedule I}
    {C : LinearCode (ZMod p) I} {q : ℕ} {waits : List Ports}
    (H : ExtractionHistory s p) (T : TailHistory C q s.order waits)
    (h : appendCharge H T = 0) :
    evalHistory H.steps = eval (addressedExtraction s.visits) ∧
      evalHistory T.steps = eval (tailGates C q s.order) := by
  obtain ⟨hX, hT⟩ := Nat.add_eq_zero_iff.mp h
  constructor
  · rw [evalHistory_eq_eval_of_replacementCount_eq_zero H.steps hX, H.schedule_eq]
  · rw [evalHistory_eq_eval_of_replacementCount_eq_zero T.steps hT, T.schedule_eq,
      eval_tailWithWaits]

/-- Accounting for an earlier window and this appended circuit using
one budget. An earlier charge of one forces all appended gates ideal;
a zero earlier charge leaves at most one appended coordinate. -/
theorem split_single_charge {s : Schedule I} {C : LinearCode (ZMod p) I} {q : ℕ}
    {waits : List Ports} (H : ExtractionHistory s p) (T : TailHistory C q s.order waits)
    (earlier : ℕ) (h : earlier + appendCharge H T ≤ 1) :
    (earlier = 0 ∧ (H.coordinates ∪ T.coordinates).card ≤ 1) ∨
      (earlier = 1 ∧ appendCharge H T = 0) := by
  by_cases h0 : earlier = 0
  · left
    exact ⟨h0, (card_union_coordinates_le_appendCharge H T).trans (by simpa [h0] using h)⟩
  · right
    omega

end FTQCLean.AharonovBenOr.RecoveryFaultSets
