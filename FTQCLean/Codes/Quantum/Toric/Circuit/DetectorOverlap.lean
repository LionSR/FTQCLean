/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.Toric.Circuit.DetectorGeometry
import FTQCLean.ForMathlib.Combinatorics.Walks.ConnectedSetCount

/-!
# Detector overlap graph on charged toric circuit locations

Adjacency is defined by possible physical detector columns, including every
Pauli label at a CNOT. The neighborhood estimate is independent of both time
and lattice size. The connected-set bound counts candidate sets of locations.
-/

open Finset

namespace Toric.Extraction

variable {L T : ℕ}

private def slotsAt : Wire L → Finset (Slot L)
  | .inl a => [Slot.prep (.inl a), .cnot .east a, .cnot .north a, .cnot .south a,
      .cnot .west a, .read a].toFinset
  | .inr e => [Slot.prep (.inr e), .readIdle e, .finalIdle e].toFinset

private theorem mem_slotsAt (s : Slot L) : s ∈ slotsAt s.anchor := by
  cases s with
  | prep w => cases w <;> simp [Slot.anchor, slotsAt]
  | cnot d a => cases d <;> simp [Slot.anchor, slotsAt]
  | _ => simp [Slot.anchor, slotsAt]

private theorem slotsAt_card_le (w : Wire L) : (slotsAt w).card ≤ 6 := by
  cases w with
  | inl a => exact List.toFinset_card_le _
  | inr e => exact (List.toFinset_card_le _).trans (show 3 ≤ 6 by decide)

instance : Fintype (Slot L) where
  elems := univ.biUnion slotsAt
  complete s := mem_biUnion.mpr ⟨s.anchor, mem_univ _, mem_slotsAt s⟩

/-- Exactly the additional final data-idle layer is restricted to the last
round. Perfect terminal measurements have detectors and no fault locations. -/
def Slot.available (s : Slot L) (t : Fin T) : Prop :=
  match s with
  | .finalIdle _ => t.val + 1 = T
  | _ => True

abbrev ChargedLocation (L T : ℕ) := {i : Fin T × Slot L // i.2.available i.1}

instance (i : Fin T × Slot L) : Decidable (i.2.available i.1) := by
  rcases i with ⟨t,s⟩
  cases s <;> unfold Slot.available <;> infer_instance

/-- An upper bound on the total hardware locations. There are six slots per
ancilla and three per data wire before restricting the final idle to one round. -/
theorem card_chargedLocation_le : Fintype.card (ChargedLocation L T) ≤ 18 * T * L ^ 2 := by
  have ha (a : Anc L) : (slotsAt (.inl a)).card ≤ 6 := slotsAt_card_le _
  have he (e : Edge L) : (slotsAt (.inr e)).card ≤ 3 := List.toFinset_card_le _
  have hslots : Fintype.card (Slot L) ≤ 18 * L ^ 2 := by
    change (univ.biUnion (@slotsAt L)).card ≤ _
    apply Finset.card_biUnion_le.trans
    rw [Fintype.sum_sum_type]
    calc
      _ ≤ (∑ _ : Anc L, 6) + ∑ _ : Edge L, 3 :=
        Nat.add_le_add (sum_le_sum fun a _ => ha a) (sum_le_sum fun e _ => he e)
      _ = _ := by simp [Site, pow_two]; ring
  calc
    _ ≤ Fintype.card (Fin T × Slot L) := Fintype.card_subtype_le _
    _ = T * Fintype.card (Slot L) := by simp
    _ ≤ T * (18 * L ^ 2) := Nat.mul_le_mul_left _ hslots
    _ = _ := by ring

/-- Two distinct hardware locations are adjacent exactly when some Pauli
or readout labels on those locations can excite a common detector. -/
def detectorOverlap (hL : 2 ≤ L) (T : ℕ) : SimpleGraph (ChargedLocation L T) where
  Adj i j := i ≠ j ∧ ∃ (f g : Fault L) (k : Fin (T+1)) (a : Anc L),
    f.slot = i.val.2 ∧ g.slot = j.val.2 ∧
    detectorColumn hL i.val.1 f k a ≠ 0 ∧ detectorColumn hL j.val.1 g k a ≠ 0
  symm := ⟨by
    rintro i j ⟨hne,f,g,k,a,hf,hg,hi,hj⟩
    exact ⟨hne.symm,g,f,k,a,hg,hf,hj,hi⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

noncomputable instance (hL : 2 ≤ L) : DecidableRel (detectorOverlap hL T).Adj :=
  Classical.decRel _

private def candidateAnchors (w : Wire L) := (detectorNeighborhood w).biUnion detectorSources

private theorem candidateAnchors_card_le (w : Wire L) : (candidateAnchors w).card ≤ 6400 :=
  (card_biUnion_le_card_mul _ _ 80 (fun u _ => card_detectorSources_le u)).trans
    (Nat.mul_le_mul_right 80 (card_detectorNeighborhood_le w))

private def candidateSlots (w : Wire L) := (candidateAnchors w).biUnion slotsAt

private theorem candidateSlots_card_le (w : Wire L) : (candidateSlots w).card ≤ 38400 :=
  (card_biUnion_le_card_mul _ _ 6 (fun u _ => slotsAt_card_le u)).trans
    (Nat.mul_le_mul_right 6 (candidateAnchors_card_le w))

attribute [local irreducible] detectorNeighborhood detectorSources

private theorem mem_candidateSlots {w v : Wire L} {s : Slot L}
    (hf : v ∈ detectorNeighborhood w) (hg : v ∈ detectorNeighborhood s.anchor) :
    s ∈ candidateSlots w := by
  have hs : s.anchor ∈ candidateAnchors w :=
    (Finset.mem_biUnion (s := detectorNeighborhood w) (t := detectorSources)
      (b := s.anchor)).mpr ⟨v, hf, (mem_detectorSources_iff s.anchor v).mpr hg⟩
  exact (Finset.mem_biUnion (s := candidateAnchors w) (t := slotsAt) (b := s)).mpr
    ⟨s.anchor, hs, mem_slotsAt s⟩

private def adjacentTimes (t : ℕ) : Finset ℕ := [t-1,t,t + 1].toFinset

private theorem mem_adjacentTimes {j t k : ℕ} (ht : k = t ∨ k = t + 1)
    (hj : k = j ∨ k = j + 1) : j ∈ adjacentTimes t := by
  simp only [adjacentTimes, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false]
  omega

private def indexLocation (i : ChargedLocation L T) : ℕ × Slot L := (i.val.1.val, i.val.2)

private theorem indexLocation_injective : Function.Injective (@indexLocation L T) := by
  intro i j e
  apply Subtype.ext
  exact Prod.ext (Fin.ext (congrArg Prod.fst e)) (congrArg (fun x : ℕ × Slot L => x.2) e)

/-- Uniform conservative degree bound: three source times, up to eighty
forward and eighty inverse wire routes, and at most six slots per anchor. -/
theorem detectorOverlap_degree_le (hL : 2 ≤ L) (i : ChargedLocation L T) :
    ((detectorOverlap hL T).neighborFinset i).card ≤ 115200 := by
  let w := i.val.2.anchor
  let C := adjacentTimes i.val.1.val ×ˢ candidateSlots w
  have hmap : ∀ j ∈ (detectorOverlap hL T).neighborFinset i, indexLocation j ∈ C := by
    intro j hj
    obtain ⟨_,f,g,k,a,hf,hg,h1,h2⟩ := (SimpleGraph.mem_neighborFinset _ _ _).mp hj
    obtain ⟨ht,hs⟩ := detectorColumn_locality hL _ _ _ _ h1
    obtain ⟨hu,hv⟩ := detectorColumn_locality hL _ _ _ _ h2
    rw [hf] at hs
    rw [hg] at hv
    apply mem_product.mpr
    constructor
    · exact mem_adjacentTimes ht hu
    · exact mem_candidateSlots (w := w) (v := Sum.inl a) (s := j.val.2) hs hv
  have htime : (adjacentTimes i.val.1.val).card ≤ 3 := List.toFinset_card_le _
  calc
    _ ≤ C.card := card_le_card_of_injOn _ hmap indexLocation_injective.injOn
    _ = _ := card_product _ _
    _ ≤ 115200 := Nat.mul_le_mul htime (candidateSlots_card_le w)

/-- Connected sets of potential circuit-fault locations containing a specified
root, with the concrete overlap graph substituted into the connected-set estimate. -/
theorem detectorOverlap_connected_count (hL : 2 ≤ L) (i : ChargedLocation L T) (s : ℕ)
    [DecidablePred (detectorOverlap hL T).IsConnectedFinset] :
    (#{S : Finset (ChargedLocation L T) | S.card = s ∧ i ∈ S ∧
      (detectorOverlap hL T).IsConnectedFinset S} : ℝ) ≤
      (Real.exp 1 * 115200) ^ (s - 1) := by
  exact (detectorOverlap hL T).card_connectedFinset_mem_le
    (Δ := 115200) (detectorOverlap_degree_le hL) i s

end Toric.Extraction
