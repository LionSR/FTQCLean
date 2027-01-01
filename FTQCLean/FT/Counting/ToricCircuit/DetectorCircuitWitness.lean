/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.Toric.Circuit.DetectorDegree
import FTQCLean.Codes.Quantum.Toric.Circuit.ReadoutProjection
import FTQCLean.FT.Counting.ToricCircuit.Witness

/-!
# Minimal closed discrepancies of a sector-wise circuit decoder

At a slot used by both histories the discrepancy is their binary sum. The
cost of switching an estimate is measured in distinct physical locations.
Closure includes every detector time, so summing over time certifies closure
of the final data. Minimality below is by edge inclusion in the labelled
detector multigraph, including its circuits of two parallel edges.
-/

namespace Toric.Extraction.DetectorGraph

open Finset DetectorCover

variable {L T : ℕ}

private def column (s : Sector) (hL : 2 ≤ L) (t : Fin T) (h : Insertions L) : Word L T :=
  fun v => (if v.1 = t.castSucc then h.flip (s.measuredCheck v.2) else 0) +
    (if v.1 = t.succ then h.nextDetector hL (s.measuredCheck v.2) else 0)

private theorem column_add (s : Sector) (hL : 2 ≤ L) (t : Fin T) (h g : Insertions L) :
    column s hL t (h.combine g) = column s hL t h + column s hL t g := by
  funext v
  simp only [column,Pi.add_apply,flip_combine,nextDetector_combine]
  split_ifs <;> abel

/-- Full sector difference column of an optional label at a charged location. -/
def sectorColumn (s : Sector) (hL : 2 ≤ L) {i : ChargedLocation L T}
    (p : Option (LocationLabel i)) : Word L T := fromLabel p fun f => column s hL i.val.1 f.insert

private theorem column_actual (s : Sector) (hL : 2 ≤ L) (t : Fin T) (f : Fault L)
    (v : Detector L T) :
    column s hL t f.insert v = detectorColumn hL t f v.1 (s.measuredCheck v.2) := by
  simp [column, detectorColumn, Fin.ext_iff]

/-- Difference word observed by a one-sector physical reference decoder. -/
def sectorRecord (s : Sector) (hL : 2 ≤ L) (A : FaultAssignment L T) : Word L T :=
  ∑ i, sectorColumn s hL (A i)

theorem sectorRecord_eq_records (s : Sector) (hL : 2 ≤ L) (A : FaultAssignment L T)
    (v : Detector L T) : sectorRecord s hL A v =
      (detectorDifferences 0 (records hL (assignedRounds A) 1)).getD v.1 0
        (s.measuredCheck v.2) := by
  have hd := detectorDifferences_records hL (assignedRounds A) 1 0
  rw [Pauli.syndrome_one, zero_add] at hd
  rw [hd, assigned_detector, sectorRecord, Finset.sum_apply]
  apply sum_congr rfl
  intro i _
  cases A i with
  | none => rfl
  | some f => exact column_actual ..

def labelData (s : Sector) {i : ChargedLocation L T} (p : Option (LocationLabel i)) :=
  fromLabel p (fun f => s.component f.insert.output)

/-- Switching the labels inside `C` adds exactly this detector vector. -/
def discrepancy (s : Sector) (hL : 2 ≤ L) (A B : FaultAssignment L T) (i : ChargedLocation L T) :=
  sectorColumn s hL (A i) + sectorColumn s hL (B i)

private def dataDifference (s : Sector) (A B : FaultAssignment L T)
    (C : Finset (ChargedLocation L T)) := ∑ i ∈ C, (labelData s (A i) + labelData s (B i))

def sectorLocation (s : Sector) : Equiv.Perm (ChargedLocation L T) :=
  match s with | .z => Equiv.refl _ | .x => CircuitDual.location (CircuitDual.physical L)

/-- Multiplying two labels at one charged slot adds their sector columns. -/
theorem sectorColumn_product (s : Sector) (hL : 2 ≤ L) {i : ChargedLocation L T}
    (p q : Option (LocationLabel i)) :
    sectorColumn s hL (labelProduct p q) = sectorColumn s hL p + sectorColumn s hL q :=
  labelProduct_add p q (column s hL i.val.1) (column_add s hL i.val.1)

/-- The slotwise XOR is one physical edge (or zero) at the corresponding
location of the common graph; two nonidentity labels still occupy one slot. -/
theorem discrepancy_label (s : Sector) (hL : 2 ≤ L) (A B : FaultAssignment L T)
    (i : ChargedLocation L T) : ∃ g : Option (LocationLabel (sectorLocation s i)),
      localWord hL g = discrepancy s hL A B i := by
  have h := sectorColumn_product s hL (A i) (B i)
  change sectorColumn s hL (labelProduct (A i) (B i)) = discrepancy s hL A B i at h
  rw [← h]
  cases he : labelProduct (A i) (B i) with
  | none => exact ⟨none,rfl⟩
  | some f =>
    cases s with
    | z => exact ⟨some f,funext fun v => (column_actual .z hL i.val.1 f.val v).symm⟩
    | x =>
      refine ⟨some (CircuitDual.label (CircuitDual.physical L) i f),funext fun v => ?_⟩
      exact (CircuitDual.column_dual hL i.val.1 v.1 f.val v.2).trans
        (column_actual .x hL i.val.1 f.val v).symm

theorem discrepancy_endpoints (s : Sector) (hL : 2 ≤ L) (A B : FaultAssignment L T)
    (i : ChargedLocation L T) : discrepancy s hL A B i = 0 ∨
      ∃ u v : Detector L T, u ≠ v ∧ discrepancy s hL A B i = incidence u v := by
  obtain ⟨g,hg⟩ := discrepancy_label s hL A B i
  rw [← hg]
  cases g with
  | none => exact Or.inl rfl
  | some f => exact signature_endpoints hL _ f.val

private theorem data_of_difference (s : Sector) (A B : FaultAssignment L T)
    (C : Finset (ChargedLocation L T)) :
    s.component (evolved (assignedRounds (componentDifference C A B)) 1) =
      dataDifference s A B C := by
  rw [assigned_evolved]
  change (∑ i, labelData s (componentDifference C A B i)) = _
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun i => i ∈ C)]
  simp only [filter_mem_eq_inter, univ_inter]
  have hz : ∑ i ∈ univ.filter (fun i => i ∉ C), labelData s (componentDifference C A B i) = 0 :=
    sum_eq_zero fun i hi => by simp [componentDifference,(mem_filter.mp hi).2,labelData,fromLabel]
  rw [hz,add_zero]
  apply sum_congr rfl
  intro i hi
  simpa only [componentDifference,ite_eq_left hi,labelData] using
    labelProduct_add (A i) (B i) (fun h : Insertions L => s.component h.output) (output_combine s)

def sumTime (D : Word L T) : Site L → F2 := fun u => ∑ k, D (k,u)

theorem sumTime_column (s : Sector) (hL : 2 ≤ L) {i : ChargedLocation L T}
    (p : Option (LocationLabel i)) :
    sumTime (sectorColumn s hL p) = s.checkBoundary (labelData s p) := by
  cases p with
  | none => funext u; simp [sumTime,sectorColumn,fromLabel,labelData]
  | some f =>
    funext u
    change (∑ k : Fin (T+1), ((if k = i.val.1.castSucc then _ else 0) +
      (if k = i.val.1.succ then _ else 0))) = _
    rw [sum_add_distrib]
    simp only [sum_ite_eq',mem_univ,ite_true,Insertions.nextDetector,Pi.add_apply,syndrome_checks]
    have cancel (a b : F2) : a + (b + a) = b := by
      rw [add_comm b a, ← add_assoc,F2.add_self,zero_add]
    cases s <;> exact cancel _ _

private theorem closed_data (s : Sector) (hL : 2 ≤ L) (A B : FaultAssignment L T)
    (C : Finset (ChargedLocation L T)) (closed : ∑ i ∈ C, discrepancy s hL A B i = 0) :
    s.checkBoundary (dataDifference s A B C) = 0 := by
  let τ : Word L T →+ (Site L → F2) :=
    { toFun := sumTime
      map_zero' := by funext u; simp [sumTime]
      map_add' := fun _ _ => by funext u; simp [sumTime,sum_add_distrib] }
  have eq := congrArg τ closed
  change τ (∑ i ∈ C, discrepancy s hL A B i) = τ 0 at eq
  simp only [map_zero,map_sum,discrepancy,map_add] at eq
  have per {i : ChargedLocation L T} (p : Option (LocationLabel i)) :
      τ (sectorColumn s hL p) = s.checkBoundary (labelData s p) := sumTime_column ..
  simpa only [per,dataDifference,map_sum,map_add] using eq

def origin (hL : 2 ≤ L) : Site L := (⟨0,by omega⟩,⟨0,by omega⟩)

/-- Binary winding shift of the physical output discrepancy on these locations. -/
def logicalShift (s : Sector) (hL : 2 ≤ L) (A B : FaultAssignment L T)
    (C : Finset (ChargedLocation L T)) := s.logicalLabel (origin hL) (dataDifference s A B C)

/-- A closed set of discrepancy labels with a nonzero logical shift has at least `L` locations. -/
theorem length_of_bad (s : Sector) (hL : 2 ≤ L) (A B : FaultAssignment L T)
    (C : Finset (ChargedLocation L T)) (closed : ∑ i ∈ C, discrepancy s hL A B i = 0)
    (bad : logicalShift s hL A B C ≠ 0) : L ≤ C.card := by
  have hc := closed_data s hL A B C closed
  let e := dataDifference s A B C
  have primalClosed : boundary (primal s e) = 0 := by
    cases s with
    | z => exact hc
    | x => exact funext fun u => congrFun hc u.swap
  by_contra! small
  apply bad
  have hw := short_closed hL s e primalClosed (fun o => by
    have h := evolved_bound (assignedRounds (componentDifference C A B)) hL s o 1
    have hz : s.component (1 : Pauli (Edge L)) = 0 := by cases s <;> rfl
    rw [hz,cut_zero,hammingNorm_zero,add_zero,data_of_difference] at h
    exact lt_of_le_of_lt (h.trans (cost_componentDifference_le C A B)) small)
  cases s <;> exact hw

/-- Switching all labels on any closed subset, even one touching other
discrepancies at a detector, preserves the fitted sector word. -/
theorem switch_closed (s : Sector) (hL : 2 ≤ L) (A B : FaultAssignment L T)
    (C : Finset (ChargedLocation L T)) (closed : ∑ i ∈ C, discrepancy s hL A B i = 0) :
    sectorRecord s hL (switchAssignment A B C) = sectorRecord s hL B := by
  unfold sectorRecord
  have replace : ∑ i ∈ C, sectorColumn s hL (A i) = ∑ i ∈ C, sectorColumn s hL (B i) := by
    simp only [discrepancy,sum_add_distrib] at closed
    rw [← add_zero (∑ i ∈ C, sectorColumn s hL (A i)),
      ← F2.vec_add_self (∑ i ∈ C, sectorColumn s hL (B i)),
      ← add_assoc,closed,zero_add]
  rw [← sum_add_sum_compl C, ← sum_add_sum_compl C (fun i => sectorColumn s hL (B i))]
  apply congrArg₂ (· + ·)
  · exact (sum_congr rfl fun i hi => by rw [switchAssignment,ite_eq_left hi]).trans replace
  · exact sum_congr rfl fun i hi => by rw [switchAssignment,ite_eq_right (mem_compl.mp hi)]

/-- A nonempty, inclusion-minimal edge set with zero boundary. In particular
two distinct locations with the same endpoint pair can be a circuit. -/
def IsDetectorCircuit {ι : Type*} (col : ι → Word L T) (C : Finset ι) : Prop :=
  C.Nonempty ∧ ∑ i ∈ C, col i = 0 ∧
    ∀ K ⊂ C, K.Nonempty → ∑ i ∈ K, col i ≠ 0

/-- The logical shift of all locations is the sum of the logical labels of the two assignments. -/
theorem total_shift (s : Sector) (hL : 2 ≤ L) (A B : FaultAssignment L T) :
    logicalShift s hL A B univ =
      s.logicalLabel (origin hL) (s.component (evolved (assignedRounds A) 1)) +
      s.logicalLabel (origin hL) (s.component (evolved (assignedRounds B) 1)) := by
  rw [← map_add,assigned_evolved,assigned_evolved,logicalShift,dataDifference,sum_add_distrib]
  rfl

/-- The logical shift is additive over a subset and its complement. -/
theorem split_shift (s : Sector) (hL : 2 ≤ L) (A B : FaultAssignment L T)
    {K C : Finset (ChargedLocation L T)} (h : K ⊆ C) :
    logicalShift s hL A B (C \ K) + logicalShift s hL A B K = logicalShift s hL A B C := by
  rw [logicalShift,logicalShift,logicalShift,← map_add]
  exact congrArg _ (sum_sdiff h)

/-- A zero difference column at one slot gives a stabilizer difference of
the two data outputs, even when both labels are occupied and `L=2`. -/
theorem invisible_slot (s : Sector) (hL : 2 ≤ L) (A B : FaultAssignment L T)
    (i : ChargedLocation L T) (zero : discrepancy s hL A B i = 0) :
    labelData s (A i) + labelData s (B i) ∈ s.stabilizers hL := by
  have closed : ∑ j ∈ {i}, discrepancy s hL A B j = 0 := by simpa using zero
  have boundary := closed_data s hL A B {i} closed
  have wind : logicalShift s hL A B {i} = 0 := by
    by_contra bad
    have le := length_of_bad s hL A B {i} closed bad
    simp at le
    omega
  let e := labelData s (A i) + labelData s (B i)
  have he : dataDifference s A B {i} = e := by simp [dataDifference,e]
  rw [he] at boundary
  rw [logicalShift,he] at wind
  have hb : s.checkBoundary e = s.checkBoundary 0 := boundary.trans (map_zero _).symm
  have hw : s.logicalLabel (origin hL) e = s.logicalLabel (origin hL) 0 :=
    wind.trans (map_zero _).symm
  change e ∈ s.stabilizers hL
  cases s with
  | z =>
    change e ∈ (toricCode L hL).C_Z
    exact add_zero e ▸ (correction_iff hL (origin hL) e 0).mpr ⟨hb,hw⟩
  | x =>
    change e ∈ (toricCode L hL).C_X
    exact add_zero e ▸ (xCorrection_iff hL (origin hL) e 0).mpr ⟨hb,hw⟩

/-- Logical failure under a minimum-count fit for just this sector gives a
nontrivial circuit of distinct physical slots. Its edges have distinct
endpoints, its length is at least the distance, and at least half its
locations are actual faults. This includes arbitrary mixed input labels. -/
theorem exists_minimal_circuit (s : Sector) (hL : 2 ≤ L) (A B : FaultAssignment L T)
    (fit : sectorRecord s hL A = sectorRecord s hL B)
    (minimum : ∀ F, sectorRecord s hL F = sectorRecord s hL B → occupied B univ ≤ occupied F univ)
    (bad : s.logicalLabel (origin hL) (s.component (evolved (assignedRounds A) 1)) ≠
      s.logicalLabel (origin hL) (s.component (evolved (assignedRounds B) 1))) :
    ∃ C : Finset (ChargedLocation L T), IsDetectorCircuit (discrepancy s hL A B) C ∧
      logicalShift s hL A B C ≠ 0 ∧
      (∀ i ∈ C, ∃ u v, u ≠ v ∧ discrepancy s hL A B i = incidence u v) ∧
      L ≤ C.card ∧ C.card ≤ 2 * occupied A C := by
  classical
  let col := discrepancy s hL A B
  let shift := logicalShift s hL A B
  let sets := univ.filter fun C : Finset (ChargedLocation L T) =>
    (∑ i ∈ C, col i) = 0 ∧ shift C ≠ 0
  have total : ∑ i, col i = 0 := by
    simp only [col,discrepancy,sum_add_distrib]
    change sectorRecord s hL A + sectorRecord s hL B = 0
    rw [fit,F2.vec_add_self]
  have nonzero : shift univ ≠ 0 := by
    rw [show shift univ = _ from total_shift s hL A B]
    intro hz
    apply bad
    have cancel (a : F2 × F2) : a + a = 0 := Prod.ext (F2.add_self _) (F2.add_self _)
    exact add_right_cancel (hz.trans (cancel _).symm)
  obtain ⟨C,mem,least⟩ := sets.exists_min_image Finset.card
    ⟨univ,mem_filter.mpr ⟨mem_univ _,total,nonzero⟩⟩
  obtain ⟨closed,logical⟩ := (mem_filter.mp mem).2
  have large := length_of_bad s hL A B C closed logical
  have nonempty := Finset.card_pos.mp (show 0 < C.card by omega)
  have smaller (K : Finset (ChargedLocation L T)) (lt : K.card < C.card)
      (hc : ∑ i ∈ K, col i = 0) : shift K = 0 := by
    by_contra hn
    exact (Nat.not_le_of_lt lt) (least K (mem_filter.mpr ⟨mem_univ _,hc,hn⟩))
  have minimal (K : Finset (ChargedLocation L T)) (sub : K ⊂ C) (ne : K.Nonempty)
      (hc : ∑ i ∈ K, col i = 0) : False := by
    have trivial := smaller K (card_lt_card sub) hc
    have rest := sum_sdiff (f := col) sub.subset
    rw [hc,add_zero,closed] at rest
    have fewer : (C \ K).card < C.card := by
      rw [card_sdiff_of_subset sub.subset]
      have := ne.card_pos
      omega
    have empty := smaller _ fewer rest
    have both := split_shift s hL A B sub.subset
    change shift (C \ K) + shift K = shift C at both
    exact logical (by simpa only [empty,trivial,zero_add] using both.symm)
  have nz (i) (hi : i ∈ C) : col i ≠ 0 := by
    have sub : {i} ⊂ C := Finset.ssubset_iff_subset_ne.mpr
      ⟨singleton_subset_iff.mpr hi,fun eq => by rw [← eq,card_singleton] at large; omega⟩
    simpa only [sum_singleton] using minimal {i} sub (singleton_nonempty _)
  have diff (i) (hi : i ∈ C) : A i ≠ B i := by
    intro eq
    exact nz i hi (by simp [col,discrepancy,eq,F2.vec_add_self])
  exact ⟨C,⟨nonempty,closed,minimal⟩,logical,
    fun i hi => (discrepancy_endpoints s hL A B i).resolve_left (nz i hi),large,
    half_actual_of_occupied A B C diff
      (occupied_le_of_switch A B C (minimum _ (switch_closed s hL A B C closed)))⟩

end Toric.Extraction.DetectorGraph
