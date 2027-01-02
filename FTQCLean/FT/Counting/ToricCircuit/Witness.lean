/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.Toric.Circuit.Distance
import FTQCLean.Codes.Quantum.Toric.Circuit.DetectorSwitch
import FTQCLean.FT.Counting.Peierls.Decoders

/-!
# Connected witnesses for physical Pauli faults in toric extraction

A mismatch of Pauli labels at a shared hardware slot is represented by a
single physical output Pauli. This permits application of the circuit distance
to the number of distinct locations in a connected component.

The logical winding of a sector (`sectorWinding`) is a sum over the locations of a labelled
history (`sectorWinding_evolved`), and two histories with the same record that differ by a logical
operator differ in the winding of some sector (`exists_sectorWinding_ne`). These are public so
that other witness arguments (`FTQCLean.FT.Counting.Leakage.Threshold`) can use them.
-/

open Finset

namespace Toric.Extraction

variable {L T : ℕ}

private theorem evolved_components (s : Sector) (hs : List (List (Fault L))) (E : Pauli (Edge L)) :
    s.component (evolved hs E) = s.component E +
      (hs.map fun fs => s.component (install fs).output).sum := by
  induction hs generalizing E with
  | nil => simp [evolved]
  | cons fs rest ih =>
    change s.component (evolved rest ((install fs).output * E)) = _
    rw [ih, component_mul, List.map_cons, List.sum_cons]
    abel

theorem assigned_evolved (s : Sector) (A : FaultAssignment L T) :
    s.component (evolved (assignedRounds A) 1) =
      ∑ i, fromLabel (A i) (fun f => s.component f.insert.output) := by
  have hz : s.component (1 : Pauli (Edge L)) = 0 := by cases s <;> rfl
  rw [evolved_components, hz, zero_add]
  simp only [assignedRounds, List.map_ofFn, Function.comp_def, Fin.sum_ofFn, install_output,
    sum_assignedRound]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp [← Fin.ext_iff]

private noncomputable def mergedLabel {i : ChargedLocation L T} (f g : LocationLabel i) :
    LocationLabel i :=
  let ex := f.val.exists_product g.val (f.property.trans g.property.symm)
  ⟨ex.choose, ex.choose_spec.1.trans f.property⟩

private theorem merged_insert {i : ChargedLocation L T} (f g : LocationLabel i) :
    (mergedLabel f g).val.insert = f.val.insert.combine g.val.insert :=
  (f.val.exists_product g.val (f.property.trans g.property.symm)).choose_spec.2

noncomputable def labelProduct {i : ChargedLocation L T} :
    Option (LocationLabel i) → Option (LocationLabel i) → Option (LocationLabel i)
  | none, q => q
  | some f, none => some f
  | some f, some g => some (mergedLabel f g)

theorem labelProduct_add {i : ChargedLocation L T} (p q : Option (LocationLabel i))
    {M : Type*} [AddZeroClass M] (v : Insertions L → M)
    (h : ∀ f g, v (f.combine g) = v f + v g) :
    fromLabel (labelProduct p q) (fun f => v f.insert) =
      fromLabel p (fun f => v f.insert) + fromLabel q (fun f => v f.insert) := by
  cases p <;> cases q <;> simp [fromLabel, labelProduct, merged_insert, h]

/-- One physical label per location on the cut. Phases of local Pauli products
can be present; the detector and final binary observables are phase insensitive. -/
noncomputable def componentDifference (C : Finset (ChargedLocation L T))
    (A B : FaultAssignment L T) : FaultAssignment L T :=
  fun i => if i ∈ C then labelProduct (A i) (B i) else none

/-- No occupied fault locations in any round. -/
def emptyAssignment (L T : ℕ) : FaultAssignment L T := fun _ => none

theorem cost_componentDifference_le (C : Finset (ChargedLocation L T))
    (A B : FaultAssignment L T) :
    cost (assignedRounds (componentDifference C A B)) ≤ C.card := by
  rw [cost_assignedRounds]
  apply Finset.card_le_card
  intro i hi
  by_contra h
  have hv := (Finset.mem_filter.mp hi).2
  simp [componentDifference, h] at hv

theorem componentDifference_records (hL : 2 ≤ L) (A B : FaultAssignment L T)
    (C : Finset (ChargedLocation L T))
    (same : records hL (assignedRounds A) 1 = records hL (assignedRounds B) 1)
    (cut : DetectorCut hL A B C) :
    records hL (assignedRounds (componentDifference C A B)) 1 =
      records hL (assignedRounds (emptyAssignment L T)) 1 := by
  apply (assigned_records_eq_iff hL _ _).mpr
  intro k a
  let v (i : ChargedLocation L T) (ins : Insertions L) : F2 :=
    (if k.val = i.val.1.val then ins.flip a else 0) +
    (if k.val = i.val.1.val + 1 then ins.nextDetector hL a else 0)
  have hv (i : ChargedLocation L T) (f g : Insertions L) :
      v i (f.combine g) = v i f + v i g := by
    by_cases h : k.val = i.val.1.val <;> by_cases j : k.val = i.val.1.val + 1 <;>
      simp [v, h, j, flip_combine, nextDetector_combine]
  let col (i : ChargedLocation L T) (l : Option (LocationLabel i)) :=
    fromLabel l (fun f => v i f.insert)
  have eq := (assigned_records_eq_iff hL _ _).mp (switch_records_eq hL A B C same cut) k a
  change (∑ i, col i (switchAssignment A B C i)) = ∑ i, col i (B i) at eq
  change (∑ i, col i (componentDifference C A B i)) = ∑ i, col i none
  calc
    _ = ∑ i, (col i (switchAssignment A B C i) + col i (B i)) := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : i ∈ C
      · simp only [switchAssignment, componentDifference, ite_eq_left hi]
        exact labelProduct_add _ _ (v i) (hv i)
      · simp [switchAssignment, componentDifference, hi, F2.add_self, col, fromLabel]
    _ = _ := by rw [Finset.sum_add_distrib, eq, F2.add_self]; simp [col, fromLabel]

private theorem cancel_winding (v : F2 × F2) : v + v = 0 :=
  Prod.ext (F2.add_self v.1) (F2.add_self v.2)

/-- The logical winding of a sector: for `s = z` the winding of an edge vector around the torus
through the site `u`, for `s = x` the dual winding. -/
def sectorWinding (s : Sector) (u : Site L) : (Edge L → F2) →+ F2 × F2 :=
  match s with
  | .z => (winding u).toAddMonoidHom
  | .x => { toFun := dualWinding u
            map_zero' := (winding u.swap).map_zero
            map_add' := fun _ _ => (winding u.swap).map_add _ _ }

/-- The contribution of the location `i` of the history `A` to the logical winding of the sector
`s`. -/
def sectorWindingTerm (s : Sector) (u : Site L) (A : FaultAssignment L T)
    (i : ChargedLocation L T) :=
  sectorWinding s u (fromLabel (A i) fun f => s.component f.insert.output)

/-- The logical winding of the final data is the sum of the windings of the locations. -/
theorem sectorWinding_evolved (s : Sector) (u : Site L) (A : FaultAssignment L T) :
    sectorWinding s u (s.component (evolved (assignedRounds A) 1)) =
      ∑ i, sectorWindingTerm s u A i := by
  rw [assigned_evolved, map_sum]
  rfl

/-- The logical winding of the component difference of `A` and `B` on `C` is the sum over `C` of
the windings of both histories. -/
theorem sectorWinding_componentDifference (s : Sector) (u : Site L) (A B : FaultAssignment L T)
    (C : Finset (ChargedLocation L T)) :
    sectorWinding s u (s.component (evolved (assignedRounds (componentDifference C A B)) 1)) =
      ∑ i ∈ C, (sectorWindingTerm s u A i + sectorWindingTerm s u B i) := by
  rw [sectorWinding_evolved, ← Finset.sum_filter_add_sum_filter_not _ (fun i => i ∈ C)]
  simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]
  have zeroOutside : ∀ i ∈ (univ.filter fun i : ChargedLocation L T => i ∉ C),
      sectorWindingTerm s u (componentDifference C A B) i = 0 := by
    intro i hi
    simp [sectorWindingTerm, componentDifference, (Finset.mem_filter.mp hi).2, fromLabel]
  rw [Finset.sum_eq_zero zeroOutside, add_zero]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [sectorWindingTerm, componentDifference, ite_eq_left hi, labelProduct_add _ _
    (fun h : Insertions L => s.component h.output) (output_combine s), map_add]

/-- Physical memory failure is stabilizer inequivalence up to global phase at
the final data branch of two histories. -/
def CircuitLogicalFailure (hL : 2 ≤ L) (A B : FaultAssignment L T) : Prop :=
  ¬ ∃ k : ZMod 4, GenPauli.scalar k *
    (evolved (assignedRounds A) 1 * evolved (assignedRounds B) 1) ∈ (toricCode L hL).toStabCode

/-- Two histories with the same record that differ by a logical operator differ in the logical
winding of some sector. -/
theorem exists_sectorWinding_ne (hL : 2 ≤ L) (A B : FaultAssignment L T) (u : Site L)
    (same : records hL (assignedRounds A) 1 = records hL (assignedRounds B) 1)
    (bad : CircuitLogicalFailure hL A B) :
    ∃ s, sectorWinding s u (s.component (evolved (assignedRounds A) 1)) ≠
      sectorWinding s u (s.component (evolved (assignedRounds B) 1)) := by
  by_contra! hn
  apply bad
  apply (pauliCorrection_iff hL u u _ _).mpr
  have last := congrArg List.getLast? same
  rw [last_record, last_record, Option.some.injEq] at last
  exact ⟨last, hn .z, hn .x⟩

/-- A failed minimum-location estimate with the actual complete record contains
a connected set of at least `L` differing physical slots. At least half of
these slots are occupied by the actual history. -/
theorem exists_connected_circuit_witness (hL : 2 ≤ L) (A B : FaultAssignment L T)
    (same : records hL (assignedRounds A) 1 = records hL (assignedRounds B) 1)
    (minimum : ∀ F : FaultAssignment L T,
      records hL (assignedRounds F) 1 = records hL (assignedRounds B) 1 →
      occupied B univ ≤ occupied F univ)
    (bad : CircuitLogicalFailure hL A B) :
    ∃ C : Finset (ChargedLocation L T), (detectorOverlap hL T).IsConnectedFinset C ∧
      (∀ i ∈ C, A i ≠ B i) ∧ DetectorCut hL A B C ∧
      CircuitLogicalFailure hL (componentDifference C A B) (emptyAssignment L T) ∧
      L ≤ C.card ∧ C.card ≤ 2 * occupied A C := by
  classical
  let u : Site L := (⟨0, by omega⟩, ⟨0, by omega⟩)
  obtain ⟨s,hs⟩ := exists_sectorWinding_ne hL A B u same bad
  let D := univ.filter fun i => A i ≠ B i
  let mark i := sectorWindingTerm s u A i + sectorWindingTerm s u B i
  have total : ∑ i ∈ D, mark i ≠ 0 := by
    intro zero
    have hz (i : ChargedLocation L T) (hi : A i = B i) : mark i = 0 := by
      simp [mark, sectorWindingTerm, hi, cancel_winding]
    have all : ∑ i, mark i = 0 := by
      rw [← Finset.sum_filter_add_sum_filter_not _ (fun i => A i ≠ B i), zero]
      simp only [zero_add]
      exact Finset.sum_eq_zero fun i hi => hz i (not_not.mp (mem_filter.mp hi).2)
    change ∑ i, (sectorWindingTerm s u A i + sectorWindingTerm s u B i) = 0 at all
    rw [Finset.sum_add_distrib] at all
    apply hs
    rw [sectorWinding_evolved, sectorWinding_evolved]
    calc
      _ = (∑ i, sectorWindingTerm s u A i) + ((∑ i, sectorWindingTerm s u B i) +
          (∑ i, sectorWindingTerm s u B i)) := by rw [cancel_winding, add_zero]
      _ = _ := by rw [← add_assoc, all, zero_add]
  obtain ⟨C,hsub,hconn,hiso,hmark⟩ :=
    (detectorOverlap hL T).exists_isolated_connected_sum_ne_zero D mark total
  have hd : ∀ i ∈ C, A i ≠ B i := fun i hi => (mem_filter.mp (hsub hi)).2
  have cut : DetectorCut hL A B C := fun i hi j hj _ hdj =>
    hiso i hi j (mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, hdj⟩, hj⟩)
  let F := componentDifference C A B
  let Q := emptyAssignment L T
  have hF : CircuitLogicalFailure hL F Q := by
    intro stable
    obtain ⟨_,hz,hx⟩ := (pauliCorrection_iff hL u u _ _).mp stable
    have he : sectorWinding s u (s.component (evolved (assignedRounds F) 1)) =
        sectorWinding s u (s.component (evolved (assignedRounds Q) 1)) := by
      cases s <;> assumption
    rw [sectorWinding_componentDifference, sectorWinding_evolved] at he
    exact hmark (he.trans (by simp [Q, emptyAssignment, sectorWindingTerm, fromLabel]))
  refine ⟨C,hconn,hd,cut,hF,?_,half_actual_on_cut hL A B C hd same cut minimum⟩
  have lower := distance_lower hL _ _ (componentDifference_records hL A B C same cut) hF
  have clean : cost (assignedRounds Q) = 0 := by simp [cost_assignedRounds, Q,
    emptyAssignment, occupied]
  change L ≤ cost (assignedRounds F) + cost (assignedRounds Q) at lower
  rw [clean, add_zero] at lower
  exact lower.trans
    (cost_componentDifference_le C A B)

end Toric.Extraction
