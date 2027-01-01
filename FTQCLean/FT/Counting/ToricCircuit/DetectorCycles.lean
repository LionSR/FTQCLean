/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Binary.LabelledCycles
import FTQCLean.FT.Counting.ToricCircuit.DetectorCircuitWitness

/-!
# Simple cycles of physical circuit discrepancy labels

Drop invisible slots, for which `invisible_slot` proves a stabilizer data
difference. The remaining edge labels are the original hardware locations.
A two-edge cycle on parallel labels is retained.
-/

namespace Toric.Extraction.DetectorGraph

open DetectorCover Finset

variable {L T : ℕ}

/-- Slots at which the combined actual and estimated labels excite detectors. -/
def visible (s : Sector) (hL : 2 ≤ L) (A B : FaultAssignment L T) :=
  univ.filter fun i => discrepancy s hL A B i ≠ 0

/-- Choose an orientation for each discrepancy edge. The dummy loop on silent
slots is excluded by `visible` and is never used by a decomposition. -/
noncomputable def ends (s : Sector) (hL : 2 ≤ L) (A B : FaultAssignment L T)
    (i : ChargedLocation L T) : Detector L T × Detector L T := by
  classical
  by_cases z : discrepancy s hL A B i = 0
  · exact ((0,origin hL),(0,origin hL))
  · let h := (discrepancy_endpoints s hL A B i).resolve_left z
    exact (h.choose,h.choose_spec.choose)

private theorem ends_spec (s : Sector) (hL : 2 ≤ L) (A B : FaultAssignment L T)
    {i : ChargedLocation L T} (hn : discrepancy s hL A B i ≠ 0) :
    (ends s hL A B i).1 ≠ (ends s hL A B i).2 ∧
    discrepancy s hL A B i = LabelledCycles.edgeMark (ends s hL A B) i := by
  simpa only [ends,dite_eq_right hn,LabelledCycles.edgeMark,incidence,EndpointPairing.mark] using
    ((discrepancy_endpoints s hL A B i).resolve_left hn).choose_spec.choose_spec

/-- Euler decomposition of the actual sector discrepancy at equal records. -/
theorem decompose_visible (s : Sector) (hL : 2 ≤ L) (A B : FaultAssignment L T)
    (fit : sectorRecord s hL A = sectorRecord s hL B) :
    ∃ cs : List (Finset (ChargedLocation L T)), cs.Pairwise Disjoint ∧
      (∀ C ∈ cs, LabelledCycles.IsSimpleCycle (ends s hL A B) C) ∧
      ∀ i, i ∈ visible s hL A B ↔ ∃ C ∈ cs, i ∈ C := by
  classical
  let D := visible s hL A B
  have slot (i) (hi : i ∈ D) := ends_spec s hL A B (mem_filter.mp hi).2
  apply LabelledCycles.decompose _ _ (fun i hi => (slot i hi).1)
  calc
    _ = ∑ i ∈ D, discrepancy s hL A B i := sum_congr rfl fun i hi => (slot i hi).2.symm
    _ = ∑ i, discrepancy s hL A B i := Finset.sum_filter_ne_zero ..
    _ = 0 := by
      simp only [discrepancy,sum_add_distrib]
      change sectorRecord s hL A + sectorRecord s hL B = 0
      rw [fit,F2.vec_add_self]

/-- Logical failure gives an ordered vertex-simple cycle of distinct physical
locations of length at least `L`, carrying a nonzero winding difference and
at least half actual faults. -/
theorem exists_simple_cycle (s : Sector) (hL : 2 ≤ L) (A B : FaultAssignment L T)
    (fit : sectorRecord s hL A = sectorRecord s hL B)
    (minimum : ∀ F, sectorRecord s hL F = sectorRecord s hL B → occupied B univ ≤ occupied F univ)
    (bad : s.logicalLabel (origin hL) (s.component (evolved (assignedRounds A) 1)) ≠
      s.logicalLabel (origin hL) (s.component (evolved (assignedRounds B) 1))) :
    ∃ C ⊆ visible s hL A B, LabelledCycles.IsSimpleCycle (ends s hL A B) C ∧
      IsDetectorCircuit (discrepancy s hL A B) C ∧ logicalShift s hL A B C ≠ 0 ∧
      L ≤ C.card ∧ C.card ≤ 2 * occupied A C := by
  obtain ⟨C,circ,logical,edges,large,half⟩ := exists_minimal_circuit s hL A B fit minimum bad
  have nz (i) (hi : i ∈ C) : discrepancy s hL A B i ≠ 0 := by
    obtain ⟨u,v,ne,eq⟩ := edges i hi
    intro z
    have h := congrFun (eq.symm.trans z) u
    simp [incidence,ne] at h
  have col (i) (hi : i ∈ C) := ends_spec s hL A B (nz i hi)
  have even := (sum_congr rfl fun i hi => (col i hi).2.symm).trans circ.2.1
  obtain ⟨K,sub,ne,path,closed⟩ :=
    LabelledCycles.exists_cycle _ C circ.1 (fun i hi => (col i hi).1) even
  have eq : K = C := by
    by_contra no
    apply circ.2.2 K (Finset.ssubset_iff_subset_ne.mpr ⟨sub,no⟩) ne
    exact (sum_congr rfl fun i hi => (col i (sub hi)).2).trans closed
  exact ⟨C,fun i hi => mem_filter.mpr ⟨mem_univ _,nz i hi⟩,eq ▸ path,circ,logical,large,half⟩

end Toric.Extraction.DetectorGraph
