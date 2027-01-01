/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.Toric.Circuit.DetectorOverlap

/-!
# Switching labelled circuit faults across a detector-disjoint cut

A history assigns an optional physical fault to each available hardware slot.
Labels on the same occupied slot may differ in the two histories. Comparing
their physical detector columns allows a restriction to either side of a cut
of the differing-support graph while preserving every measurement record.
-/

open Finset

namespace Toric.Extraction

variable {L T : ℕ}

abbrev LocationLabel (i : ChargedLocation L T) := {f : Fault L // f.slot = i.val.2}

abbrev FaultAssignment (L T : ℕ) := (i : ChargedLocation L T) → Option (LocationLabel i)

/-- Install the occupied slots of a round in a fixed order. -/
noncomputable def assignedRound (A : FaultAssignment L T) (t : ℕ) : List (Fault L) :=
  (univ : Finset (ChargedLocation L T)).toList.filterMap fun i =>
    if i.val.1.val = t then (A i).map Subtype.val else none

noncomputable def assignedRounds (A : FaultAssignment L T) : List (List (Fault L)) :=
  List.ofFn fun t : Fin T => assignedRound A t

/-- Evaluate a single labelled fault. An unoccupied slot contributes zero. -/
def fromLabel {M : Type*} [Zero M] {i : ChargedLocation L T}
    (label : Option (LocationLabel i)) (φ : Fault L → M) : M :=
  (label.map (fun f => φ f.val)).getD 0

private theorem sum_filterMap {α β M : Type*} [AddCommMonoid M] (xs : List α)
    (f : α → Option β) (g : β → M) :
    ((xs.filterMap f).map g).sum = (xs.map fun x => ((f x).map g).getD 0).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : f x <;> simp [h, ih]

/-- Sum an observable over the physical insertions in a single round. -/
theorem sum_assignedRound {M : Type*} [AddCommMonoid M] (A : FaultAssignment L T)
    (t : ℕ) (φ : Fault L → M) :
    ((assignedRound A t).map φ).sum =
      ∑ i, if i.val.1.val = t then fromLabel (A i) φ else 0 := by
  rw [assignedRound, sum_filterMap, Finset.sum_map_toList]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : i.val.1.val = t <;> simp [h, fromLabel]

private theorem assignedRounds_getD (A : FaultAssignment L T) (t : ℕ) :
    (assignedRounds A).getD t [] = assignedRound A t := by
  by_cases ht : t < T
  · simp [assignedRounds, List.getD, ht]
  · have hn (i : ChargedLocation L T) : i.val.1.val ≠ t := by omega
    simp [assignedRounds, List.getD, ht, assignedRound, hn]

/-- Every detector value is the XOR sum of the labelled physical columns.
The initial encoded syndrome is zero; times beyond the perfect closing slice
also evaluate to zero. -/
theorem assigned_detector (hL : 2 ≤ L) (A : FaultAssignment L T) (k : ℕ) (a : Anc L) :
    (detectorSlices hL 0 (assignedRounds A)).getD k 0 a =
      ∑ i, fromLabel (A i) (fun f => detectorColumn hL i.val.1 f k a) := by
  rw [detectorSlices_getD]
  simp only [assignedRounds_getD, sum_assignedRound, Pi.add_apply]
  cases k with
  | zero =>
    simp only [ite_true, Pi.zero_apply, zero_add, Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro i _
    cases A i <;> by_cases ht : i.val.1.val = 0 <;>
      simp [ht, fromLabel, detectorColumn, eq_comm]
  | succ k =>
    simp only [Nat.succ_ne_zero, ite_false, Nat.add_one_sub_one, Finset.sum_apply,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    cases A i <;> by_cases ht : i.val.1.val = k <;> by_cases hu : i.val.1.val = k + 1 <;>
      simp_all [fromLabel, detectorColumn, add_comm, eq_comm]

private theorem slices_length (hL : 2 ≤ L) (A : List (List (Fault L))) (c : Anc L → F2) :
    (detectorSlices hL c A).length = A.length + 1 := by
  induction A generalizing c with
  | nil => rfl
  | cons f A ih => simp [detectorSlices, ih]

/-- The finite column equations are equivalent to equality of the full physical
record, including the perfect terminal syndrome. -/
theorem assigned_records_eq_iff (hL : 2 ≤ L) (A B : FaultAssignment L T) :
    records hL (assignedRounds A) 1 = records hL (assignedRounds B) 1 ↔
      ∀ (k : Fin (T + 1)) (a : Anc L),
        (∑ i, fromLabel (A i) (fun f => detectorColumn hL i.val.1 f k a)) =
        ∑ i, fromLabel (B i) (fun f => detectorColumn hL i.val.1 f k a) := by
  rw [records_eq_iff_detectorSlices_eq]
  constructor
  · intro h k a
    rw [← assigned_detector, ← assigned_detector, h]
  · intro h
    have len (F : FaultAssignment L T) :
        (detectorSlices hL 0 (assignedRounds F)).length = T + 1 := by
      simp [slices_length, assignedRounds]
    apply List.ext_getElem ((len A).trans (len B).symm)
    intro k hk hl
    funext a
    have he := h ⟨k, (len A) ▸ hk⟩ a
    rw [← assigned_detector, ← assigned_detector] at he
    simpa [List.getD, hk, hl] using he

/-- Use the actual label on the chosen locations and the estimate elsewhere. -/
def switchAssignment (A B : FaultAssignment L T) (C : Finset (ChargedLocation L T)) :
    FaultAssignment L T := fun i => if i ∈ C then A i else B i

private theorem exists_column_ne_zero (hL : 2 ≤ L) {i : ChargedLocation L T}
    (p q : Option (LocationLabel i)) (k : Fin (T + 1)) (a : Anc L)
    (h : fromLabel p (fun f => detectorColumn hL i.val.1 f k a) ≠
      fromLabel q (fun f => detectorColumn hL i.val.1 f k a)) :
    ∃ f : Fault L, f.slot = i.val.2 ∧ detectorColumn hL i.val.1 f k a ≠ 0 := by
  by_contra! hn
  have hz (l : Option (LocationLabel i)) :
      fromLabel l (fun f => detectorColumn hL i.val.1 f k a) = 0 := by
    cases l with
    | none => rfl
    | some x => exact hn x.val x.property
  exact h ((hz p).trans (hz q).symm)

/-- A component or union of components of the differing locations has no overlap
edge to another differing location outside it. A zero-detector letter may be
isolated and still belongs to the hardware history. -/
def DetectorCut (hL : 2 ≤ L) (A B : FaultAssignment L T)
    (C : Finset (ChargedLocation L T)) : Prop :=
  ∀ i ∈ C, ∀ j ∉ C, A i ≠ B i → A j ≠ B j → ¬ (detectorOverlap hL T).Adj i j

theorem switch_records_eq (hL : 2 ≤ L) (A B : FaultAssignment L T)
    (C : Finset (ChargedLocation L T))
    (same : records hL (assignedRounds A) 1 = records hL (assignedRounds B) 1)
    (cut : DetectorCut hL A B C) :
    records hL (assignedRounds (switchAssignment A B C)) 1 = records hL (assignedRounds B) 1 := by
  apply (assigned_records_eq_iff hL _ _).mpr
  intro k a
  let col (i : ChargedLocation L T) (l : Option (LocationLabel i)) :=
    fromLabel l (fun f => detectorColumn hL i.val.1 f k a)
  change (∑ i, col i (switchAssignment A B C i)) = ∑ i, col i (B i)
  by_cases inside : ∃ i ∈ C, col i (A i) ≠ col i (B i)
  · obtain ⟨i,hi,hd⟩ := inside
    obtain ⟨f,hf,hfcol⟩ := exists_column_ne_zero hL _ _ k a hd
    refine Eq.trans ?_ ((assigned_records_eq_iff hL _ _).mp same k a)
    apply Finset.sum_congr rfl
    intro j _
    change col j (switchAssignment A B C j) = col j (A j)
    by_cases hj : j ∈ C
    · simp [switchAssignment, hj]
    · simp only [switchAssignment, ite_eq_right hj]
      by_contra hjcol
      obtain ⟨g,hg,hgcol⟩ := exists_column_ne_zero hL _ _ k a hjcol
      exact cut i hi j hj (fun e => hd (congrArg (col i) e))
        (fun e => hjcol (congrArg (col j) e.symm))
        ⟨fun e => hj (e ▸ hi),f,g,k,a,hf,hg,hfcol,hgcol⟩
  · push Not at inside
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i ∈ C <;> simp [switchAssignment, hi, inside]

/-- Number of occupied hardware locations in a region. A two-output CNOT Pauli
is charged once, including when both histories use different labels there. -/
def occupied (A : FaultAssignment L T) (C : Finset (ChargedLocation L T)) : ℕ :=
  (C.filter fun i => (A i).isSome).card

/-- At a switch, the outside charges cancel. -/
theorem occupied_le_of_switch (A B : FaultAssignment L T) (C : Finset (ChargedLocation L T))
    (h : occupied B univ ≤ occupied (switchAssignment A B C) univ) :
    occupied B C ≤ occupied A C := by
  classical
  have split (F : FaultAssignment L T) : occupied F univ = occupied F C + occupied F Cᶜ := by
    rw [← Finset.union_compl C]
    simp only [occupied, Finset.filter_union]
    apply Finset.card_union_of_disjoint
    exact (disjoint_compl_right).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  rw [split, split] at h
  have inside : occupied (switchAssignment A B C) C = occupied A C := by
    unfold occupied
    congr 1
    exact Finset.filter_congr fun i hi => by simp [switchAssignment, hi]
  have outside : occupied (switchAssignment A B C) Cᶜ = occupied B Cᶜ := by
    unfold occupied
    congr 1
    exact Finset.filter_congr fun i hi => by simp [switchAssignment, Finset.mem_compl.mp hi]
  omega

/-- An exhaustive minimum-count reference estimate has no more occupied sites
than the actual history on *each* detector-separated component. -/
theorem minimum_occupied_on_cut (hL : 2 ≤ L) (A B : FaultAssignment L T)
    (C : Finset (ChargedLocation L T))
    (same : records hL (assignedRounds A) 1 = records hL (assignedRounds B) 1)
    (cut : DetectorCut hL A B C)
    (minimum : ∀ F : FaultAssignment L T,
      records hL (assignedRounds F) 1 = records hL (assignedRounds B) 1 →
      occupied B univ ≤ occupied F univ) :
    occupied B C ≤ occupied A C := by
  exact occupied_le_of_switch A B C (minimum _ (switch_records_eq hL A B C same cut))

private theorem assignedRound_slots (A : FaultAssignment L T) (t : ℕ) :
    (assignedRound A t).map Fault.slot =
      (univ : Finset (ChargedLocation L T)).toList.filterMap (fun i =>
        if i.val.1.val = t ∧ (A i).isSome then some i.val.2 else none) := by
  unfold assignedRound
  rw [List.map_filterMap]
  congr 1
  funext i
  by_cases ht : i.val.1.val = t <;> cases A i with
  | none => simp [ht]
  | some f => simp [ht, f.property]

theorem assignedRound_nodup (A : FaultAssignment L T) (t : ℕ) :
    ((assignedRound A t).map Fault.slot).Nodup := by
  rw [assignedRound_slots]
  apply List.Nodup.filterMap _ (Finset.nodup_toList _)
  intro i j s hi hj
  split at hi <;> simp_all only [Option.mem_def, Option.some.injEq, reduceCtorEq]
  split at hj <;> simp_all only [Option.some.injEq, reduceCtorEq]
  apply Subtype.ext
  exact Prod.ext (Fin.ext (by grind)) (by grind)

private theorem admissible_indexed (hs : List (List (Fault L)))
    (unique : ∀ fs ∈ hs, (fs.map Fault.slot).Nodup)
    (terminal : ∀ (i : Fin hs.length), i.val + 1 < hs.length →
      ∀ e, Slot.finalIdle e ∉ hs[i].map Fault.slot) : Admissible hs := by
  induction hs with
  | nil => trivial
  | cons fs hs ih =>
    refine ⟨unique fs (by simp), ?_, ih (fun gs hg => unique gs (by simp [hg])) ?_⟩
    · intro hn e
      have hpos : 0 < hs.length := List.length_pos_iff.mpr hn
      exact terminal ⟨0, by simp⟩ (by simpa) e
    · intro i hi e
      exact terminal ⟨i.val + 1, by simp⟩ (by simpa) e

/-- The assignment representation produces admissible histories in the original
circuit-distance model, including the restriction on final data idles. -/
theorem assignedRounds_admissible (A : FaultAssignment L T) : Admissible (assignedRounds A) := by
  apply admissible_indexed
  · intro fs hf
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hf
    exact assignedRound_nodup A i
  · intro i hbefore e he
    have hit : i.val < T := by simpa [assignedRounds] using i.isLt
    have hbt : i.val + 1 < T := by simpa [assignedRounds] using hbefore
    change Slot.finalIdle e ∈ ((List.ofFn fun t : Fin T => assignedRound A t)[i.val]).map
      Fault.slot at he
    simp only [List.getElem_ofFn, assignedRound_slots, List.mem_filterMap] at he
    obtain ⟨j, _, hj⟩ := he
    split at hj <;> simp_all only [Option.some.injEq, reduceCtorEq]
    have hav := j.property
    have eq : j.val.2 = Slot.finalIdle e := by assumption
    rw [eq] at hav
    change j.val.1.val + 1 = T at hav
    omega

/-- The assignment count is exactly the number of charged list entries used
in the physical circuit-distance theorem. -/
theorem cost_assignedRounds (A : FaultAssignment L T) :
    cost (assignedRounds A) = occupied A univ := by
  have per (t : Fin T) : (assignedRound A t).length =
      ∑ i : ChargedLocation L T, if i.val.1 = t ∧ (A i).isSome then 1 else 0 := by
    have hlen : (assignedRound A t).length =
        ((assignedRound A t).map (fun _ => (1 : ℕ))).sum := by simp
    rw [hlen]
    rw [sum_assignedRound]
    apply Finset.sum_congr rfl
    intro i _
    by_cases ht : i.val.1 = t <;> cases A i <;> simp_all [fromLabel, Fin.ext_iff]
  simp only [cost, List.length_flatten, assignedRounds, List.map_ofFn, Function.comp_def,
    Fin.sum_ofFn, per]
  rw [Finset.sum_comm]
  rw [occupied, Finset.card_filter]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : (A i).isSome <;> simp [h]

/-- A minimum-count solution exists for every attainable record. Its definition
requires no efficient search algorithm. -/
theorem exists_minimum_assignment (hL : 2 ≤ L) (A : FaultAssignment L T) :
    ∃ B : FaultAssignment L T, records hL (assignedRounds B) 1 = records hL (assignedRounds A) 1 ∧
      ∀ F : FaultAssignment L T, records hL (assignedRounds F) 1 = records hL (assignedRounds A) 1 →
        occupied B univ ≤ occupied F univ := by
  classical
  let P (n : ℕ) := ∃ F : FaultAssignment L T,
    records hL (assignedRounds F) 1 = records hL (assignedRounds A) 1 ∧ occupied F univ = n
  have hex : ∃ n, P n := ⟨_, A, rfl, rfl⟩
  obtain ⟨B,hB,hcost⟩ := Nat.find_spec hex
  exact ⟨B,hB,fun F hF => hcost ▸ Nat.find_min' hex ⟨F,hF,rfl⟩⟩

/-- Differing nonempty labels at a shared site charge each history once. -/
theorem half_actual_of_occupied (A B : FaultAssignment L T) (C : Finset (ChargedLocation L T))
    (hdiff : ∀ i ∈ C, A i ≠ B i) (hm : occupied B C ≤ occupied A C) :
    C.card ≤ 2 * occupied A C := by
  have cover : C ⊆ (C.filter fun i => (A i).isSome) ∪ (C.filter fun i => (B i).isSome) := by
    intro i hi
    have hd := hdiff i hi
    cases ha : A i <;> cases hb : B i <;> simp_all
  have hcount : C.card ≤ occupied A C + occupied B C :=
    (Finset.card_le_card cover).trans (Finset.card_union_le _ _)
  omega

/-- At least half the differing sites on a separated component are actual
faults. A site with two different nonempty labels is counted once per history. -/
theorem half_actual_on_cut (hL : 2 ≤ L) (A B : FaultAssignment L T)
    (C : Finset (ChargedLocation L T)) (hdiff : ∀ i ∈ C, A i ≠ B i)
    (same : records hL (assignedRounds A) 1 = records hL (assignedRounds B) 1)
    (cut : DetectorCut hL A B C)
    (minimum : ∀ F : FaultAssignment L T,
      records hL (assignedRounds F) 1 = records hL (assignedRounds B) 1 →
      occupied B univ ≤ occupied F univ) : C.card ≤ 2 * occupied A C := by
  exact half_actual_of_occupied A B C hdiff (minimum_occupied_on_cut hL A B C same cut minimum)

end Toric.Extraction
