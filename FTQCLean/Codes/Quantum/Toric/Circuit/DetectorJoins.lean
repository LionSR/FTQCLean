/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.Toric.Circuit.DetectorEdges

/-!
# Charged-location Z decoding as a weighted detector T-join

A T-join selects labelled graph edges whose odd boundary is the observed set
of star detectors. At each charged location one or more selected edges can
be replaced by at most one physical Pauli label. Conversely a physical label
contributes at most one edge. The weight may vary between locations but is
the same for all nonidentity choices at a given location.
-/

namespace Toric.Extraction.DetectorGraph

open Finset DetectorCover

variable {L T : ℕ}

/-- Actual star detector record of the labelled physical fault history. -/
def historyWord (hL : 2 ≤ L) (A : FaultAssignment L T) : Word L T :=
  ∑ i, localWord hL (A i)

theorem historyWord_eq_records (hL : 2 ≤ L) (A : FaultAssignment L T) (v : Detector L T) :
    historyWord hL A v =
      (detectorDifferences 0 (records hL (assignedRounds A) 1)).getD v.1 0 (.inl v.2) := by
  have hd := detectorDifferences_records hL (assignedRounds A) 1 0
  rw [Pauli.syndrome_one, zero_add] at hd
  rw [hd, assigned_detector, historyWord, Finset.sum_apply]
  apply sum_congr rfl
  intro i _
  cases A i <;> rfl

/-- Finite edge selection in each hardware-location fibre of the multigraph. -/
abbrev Selection (hL : 2 ≤ L) (T : ℕ) := (i : ChargedLocation L T) → Finset (LocalEdge hL i)

/-- Odd-degree vector of the selected detector edges. -/
def oddBoundary {hL : 2 ≤ L} (J : Selection hL T) : Word L T := ∑ i, ∑ e ∈ J i, e.val

def historyCost (w : ChargedLocation L T → ℝ) (A : FaultAssignment L T) : ℝ :=
  ∑ i, if (A i).isSome then w i else 0

def edgeCost {hL : 2 ≤ L} (w : ChargedLocation L T → ℝ) (J : Selection hL T) : ℝ :=
  ∑ i, ((J i).card : ℝ) * w i

/-- At unit cost the physical objective recovers the distinct fault count of
the perfect-terminal memory circuit. -/
theorem historyCost_unit (A : FaultAssignment L T) :
    historyCost (fun _ => 1) A = (cost (assignedRounds A) : ℝ) := by
  rw [cost_assignedRounds, occupied, card_filter, Nat.cast_sum, historyCost]
  apply sum_congr rfl
  intro i _
  split <;> simp

private theorem selection_of_label (hL : 2 ≤ L) {i : ChargedLocation L T}
    (p : Option (LocationLabel i)) : ∃ S : Finset (LocalEdge hL i),
      (∑ e ∈ S, e.val) = localWord hL p ∧ S.card ≤ (if p.isSome then 1 else 0) := by
  classical
  cases p with
  | none => exact ⟨∅,by simp [localWord, fromLabel], by simp⟩
  | some f =>
    by_cases hz : zSignature hL i.val.1 f.val = 0
    · exact ⟨∅,by simp [localWord, fromLabel, hz], by simp⟩
    · exact ⟨{⟨_,hz,f,rfl⟩}, by simp [localWord, fromLabel], by simp⟩

private theorem label_of_selection (hL : 2 ≤ L) {i : ChargedLocation L T}
    (S : Finset (LocalEdge hL i)) : ∃ p : Option (LocationLabel i),
      localWord hL p = ∑ e ∈ S, e.val := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨none,by simp [localWord, fromLabel]⟩
  | @insert e S ne ih =>
    obtain ⟨p,hp⟩ := ih
    obtain ⟨f,hf⟩ := e.property.2
    obtain ⟨r,hr⟩ := localWord_add hL (some f) p
    refine ⟨r,?_⟩
    rwa [sum_insert ne, ← hf, ← hp]

/-- Consolidate edges separately at each charged slot. The local XOR is
preserved even if every selected edge at a location cancels. -/
theorem consolidate (hL : 2 ≤ L) (J : Selection hL T) :
    ∃ K : Selection hL T, (∀ i, (∑ e ∈ K i, e.val) = ∑ e ∈ J i, e.val) ∧
      (∀ i, (K i).card ≤ 1) ∧ ∀ i, (K i).card ≤ (J i).card := by
  classical
  suffices h : ∀ i, ∃ S : Finset (LocalEdge hL i),
      (∑ e ∈ S, e.val) = (∑ e ∈ J i, e.val) ∧ S.card ≤ 1 ∧ S.card ≤ (J i).card by
    choose K hs hc hk using h
    exact ⟨K,hs,hc,hk⟩
  intro i
  by_cases he : J i = ∅
  · exact ⟨∅,by simp [he],by simp,by simp⟩
  · obtain ⟨p,hp⟩ := label_of_selection hL (J i)
    obtain ⟨S,hs,hc⟩ := selection_of_label hL p
    have one : S.card ≤ 1 := hc.trans (by split <;> decide)
    exact ⟨S,hs.trans hp,one,one.trans (Finset.ne_empty_iff_nonempty.mp he).card_pos⟩

/-- Under strictly positive per-location charges *every* optimal join uses
each location at most once. Parallel edges at other locations keep their own cost. -/
theorem minimumJoin_fibre_card (hL : 2 ≤ L) (w : ChargedLocation L T → ℝ) (hw : ∀ i, 0 < w i)
    (J : Selection hL T)
    (optimal : ∀ K : Selection hL T, oddBoundary K = oddBoundary J → edgeCost w J ≤ edgeCost w K)
    (i : ChargedLocation L T) : (J i).card ≤ 1 := by
  obtain ⟨K,hs,one,le⟩ := consolidate hL J
  have lo := optimal K (sum_congr rfl fun j _ => hs j)
  by_contra! big
  apply (not_lt_of_ge lo)
  apply Finset.sum_lt_sum
  · intro j _
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (le j)) (hw j).le
  · exact ⟨i,mem_univ _,mul_lt_mul_of_pos_right (Nat.cast_lt.mpr ((one i).trans_lt big)) (hw i)⟩

/-- Physical to graph: omit invisible columns, retaining the hardware
location on every remaining edge. -/
theorem history_to_join (hL : 2 ≤ L) (w : ChargedLocation L T → ℝ) (hw : ∀ i, 0 ≤ w i)
    (A : FaultAssignment L T) : ∃ J : Selection hL T,
      oddBoundary J = historyWord hL A ∧ edgeCost w J ≤ historyCost w A := by
  choose J hJ hc using fun i => selection_of_label hL (A i)
  refine ⟨J,sum_congr rfl (fun i _ => hJ i),sum_le_sum (fun i _ => ?_)⟩
  have h := hc i
  by_cases occ : (A i).isSome
  · simp only [occ, ite_true] at h ⊢
    simpa using mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h : ((J i).card : ℝ) ≤ (1 : ℕ)) (hw i)
  · simp [occ] at h
    simp [occ,h]

/-- Project the selected representative to a genuine purely Z-sector fault
at the original slot, keeping the relevant ancilla read flips. -/
def projectLabel {i : ChargedLocation L T} (p : Option (LocationLabel i)) :
    Option (LocationLabel i) :=
  p.map fun f => ⟨f.val.project .z,(Fault.slot_project ..).trans f.property⟩

theorem projectLabel_idem {i : ChargedLocation L T} (p : Option (LocationLabel i)) :
    projectLabel (projectLabel p) = projectLabel p := by
  cases p with
  | none => rfl
  | some f =>
    apply congrArg some
    apply Subtype.ext
    obtain ⟨f,_⟩ := f
    cases f with
    | read a b => cases a <;> rfl
    | _ => rfl

private theorem local_project (hL : 2 ≤ L) {i : ChargedLocation L T}
    (p : Option (LocationLabel i)) :
    localWord hL (projectLabel p) = localWord hL p := by
  cases p with
  | none => rfl
  | some f => exact signature_project hL _ _

/-- Graph to physical: consolidate each fibre. A vanishing sum needs no fault;
a nonzero sum costs one physical location regardless of the number of edges. -/
theorem join_to_history (hL : 2 ≤ L) (w : ChargedLocation L T → ℝ) (hw : ∀ i, 0 ≤ w i)
    (J : Selection hL T) : ∃ A : FaultAssignment L T,
      (∀ i, projectLabel (A i) = A i) ∧ historyWord hL A = oddBoundary J ∧
      historyCost w A ≤ edgeCost w J := by
  classical
  choose p hp using fun i => label_of_selection hL (J i)
  let A : FaultAssignment L T := fun i =>
    if (∑ e ∈ J i, e.val) = 0 then none else projectLabel (p i)
  refine ⟨A, ?_,sum_congr rfl (fun i _ => ?_),sum_le_sum (fun i _ => ?_)⟩
  · intro i
    dsimp only [A]
    split <;> first | rfl | apply projectLabel_idem
  · dsimp only [A]
    split
    · rename_i hz
      exact hz.symm
    · exact (local_project _ _).trans (hp i)
  · by_cases occ : (A i).isSome
    · have nonempty : (J i).Nonempty := by
        by_contra! no
        simp [A, no] at occ
      have h : (1 : ℝ) ≤ (J i).card := by exact_mod_cast nonempty.card_pos
      simpa [occ] using mul_le_mul_of_nonneg_right h (hw i)
    · simp [occ, mul_nonneg (Nat.cast_nonneg _) (hw i)]

/-- Exact equivalence at every budget for star records, with independent positive
charges for distinct locations and a common charge for their Pauli labels. -/
theorem feasible_iff_join (hL : 2 ≤ L) (w : ChargedLocation L T → ℝ) (hw : ∀ i, 0 < w i)
    (D : Word L T) (budget : ℝ) :
    (∃ A : FaultAssignment L T, historyWord hL A = D ∧ historyCost w A ≤ budget) ↔
      ∃ J : Selection hL T, oddBoundary J = D ∧ edgeCost w J ≤ budget := by
  constructor
  · rintro ⟨A,hA,hc⟩
    obtain ⟨J,hJ,le⟩ := history_to_join hL w (fun i => (hw i).le) A
    exact ⟨J,hJ.trans hA,le.trans hc⟩
  · rintro ⟨J,hJ,hc⟩
    obtain ⟨A,_,hA,le⟩ := join_to_history hL w (fun i => (hw i).le) J
    exact ⟨A,hA.trans hJ,le.trans hc⟩

/-- For attainable observations the physical and labelled T-join minima are
attained at the same cost; the physical minimizer can be purely Z-sector. -/
theorem common_minimum (hL : 2 ≤ L) (w : ChargedLocation L T → ℝ) (hw : ∀ i, 0 < w i)
    (D : Word L T) (attainable : ∃ A : FaultAssignment L T, historyWord hL A = D) :
    ∃ (A : FaultAssignment L T) (J : Selection hL T),
      (∀ i, projectLabel (A i) = A i) ∧ historyWord hL A = D ∧ oddBoundary J = D ∧
      historyCost w A = edgeCost w J ∧
      (∀ B, historyWord hL B = D → historyCost w A ≤ historyCost w B) ∧
      (∀ K : Selection hL T, oddBoundary K = D → edgeCost w J ≤ edgeCost w K) := by
  classical
  let (i : ChargedLocation L T) : Fintype (LocalEdge hL i) := Fintype.ofFinite _
  let feasible := univ.filter fun J : Selection hL T => oddBoundary J = D
  obtain ⟨B,hB⟩ := attainable
  obtain ⟨K,hK,_⟩ := history_to_join hL w (fun i => (hw i).le) B
  have hn : feasible.Nonempty := ⟨K,mem_filter.mpr ⟨mem_univ _,hK.trans hB⟩⟩
  obtain ⟨J,hJ,hmin⟩ := feasible.exists_min_image (edgeCost w) hn
  have fit := (mem_filter.mp hJ).2
  have lo (K : Selection hL T) (hk : oddBoundary K = D) : edgeCost w J ≤ edgeCost w K :=
    hmin K (mem_filter.mpr ⟨mem_univ _,hk⟩)
  obtain ⟨A,hz,hA,le⟩ := join_to_history hL w (fun i => (hw i).le) J
  have phys (C : FaultAssignment L T) (hc : historyWord hL C = D) :
      edgeCost w J ≤ historyCost w C := by
    obtain ⟨E,hE,he⟩ := history_to_join hL w (fun i => (hw i).le) C
    exact (lo E (hE.trans hc)).trans he
  have eq := le_antisymm le (phys A (hA.trans fit))
  exact ⟨A,J,hz,hA.trans fit,fit,eq,fun C hc => eq ▸ phys C hc,lo⟩

end Toric.Extraction.DetectorGraph
