/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Counting.ToricCircuit.DetectorCircuitWitness
import FTQCLean.Codes.Quantum.Toric.Circuit.DestructiveReadout

/-!
# Difference detectors for a destructive toric measurement

Each data bit has a distinct physical readout slot after the last extraction
round. Its flip contributes the boundary of that data edge at the terminal
time. The raw terminal check row is evaluated on the reported data word.
-/

namespace Toric.Extraction.Destructive

open Finset DetectorCover DetectorGraph

variable {L T : ℕ}

/-- All charged extraction locations, including available final idles,
followed by one charged classical read location per physical data edge. -/
abbrev Location (L T : ℕ) := ChargedLocation L T ⊕ Edge L

def Label : Location L T → Type
  | .inl i => LocationLabel i
  | .inr _ => Unit

abbrev History (L T : ℕ) := (i : Location L T) → Option (Label i)

def extraction (A : History L T) : FaultAssignment L T := fun i => A (.inl i)

def flips (A : History L T) := univ.filter fun e : Edge L => (A (.inr e)).isSome

noncomputable def physical (A : History L T) : ReadoutHistory L :=
  ⟨assignedRounds (extraction A),flips A⟩

def support (A : History L T) := univ.filter fun i => (A i).isSome

def terminal (b : Site L → F2) : Word L T := fun v => if v.1 = Fin.last T then b v.2 else 0

def bitData (e : Edge L) (b : Option Unit) : Edge L → F2 :=
  if b.isSome then Pi.single e 1 else 0

def data (s : Sector) : (i : Location L T) → Option (Label i) → Edge L → F2
  | .inl _, l => labelData s l
  | .inr e, l => bitData e l

def col (s : Sector) (hL : 2 ≤ L) : (i : Location L T) → Option (Label i) → Word L T
  | .inl _, l => sectorColumn s hL l
  | .inr e, l => terminal (s.checkBoundary (bitData e l))

def record (s : Sector) (hL : 2 ≤ L) (A : History L T) := ∑ i, col s hL i (A i)

theorem effective_eq (s : Sector) (A : History L T) :
    (physical A).effective s = ∑ i, data s i (A i) := by
  rw [Fintype.sum_sum_type]
  simp only [physical,ReadoutHistory.effective,assigned_evolved,flipMask,flips,sum_filter,
    bitData,data,labelData,extraction]
  rfl

def timeSum : Word L T →+ (Site L → F2) where
  toFun := sumTime
  map_zero' := by funext u; simp [sumTime]
  map_add' _ _ := by funext u; simp [sumTime,sum_add_distrib]

theorem timeSum_col (s : Sector) (hL : 2 ≤ L) (i : Location L T) (b : Option (Label i)) :
    timeSum (col s hL i b) = s.checkBoundary (data s i b) := by
  cases i with
  | inl i => exact sumTime_column s hL b
  | inr e => funext u; simp [timeSum,sumTime,terminal,col,data]

private theorem records_append (hL : 2 ≤ L) (hs : List (List (Fault L))) (E : Pauli (Edge L)) :
    records hL hs E = extractionRecords hL hs E ++ [Pauli.syndrome (checks hL) (evolved hs E)] := by
  induction hs generalizing E with
  | nil => rfl
  | cons fs hs ih => simp [records,extractionRecords,evolved,ih]

private theorem prefix_diff (rs tail : List (Anc L → F2)) (prev : Anc L → F2)
    (k : ℕ) (hk : k < rs.length) :
    (detectorDifferences prev (rs ++ tail)).getD k 0 = (detectorDifferences prev rs).getD k 0 := by
  induction rs generalizing k prev with
  | nil => simp at hk
  | cons a rs ih =>
    cases k with
    | zero => rfl
    | succ k => exact ih a k (by simpa using hk)

/-- Successive differences of the noisy checks, completed by the inferred
terminal row minus the preceding raw row. The sum of the preceding
differences is that raw row, since the encoded initial syndrome is zero. -/
def observed (s : Sector) (T : ℕ) (rs : List (Anc L → F2)) (v : Edge L → F2) : Word L T :=
  fun (k,u) =>
    let early (t : Fin T) := (detectorDifferences 0 rs).getD t.val 0 (s.measuredCheck u)
    Fin.lastCases (s.checkBoundary v u + ∑ t, early t) early k

/-- The inferred detector vector agrees with every physical circuit column
and every charged read flip on a compatible measured word. -/
theorem observed_eq (s : Sector) (hL : 2 ≤ L) (A : History L T) (v : Edge L → F2)
    (hv : s.checkBoundary v = s.checkBoundary ((physical A).effective s)) :
    observed s T (extractionRecords hL (physical A).rounds 1) v = record s hL A := by
  let rs := extractionRecords hL (physical A).rounds 1
  let early (t : Fin T) (u : Site L) := (detectorDifferences 0 rs).getD t.val 0 (s.measuredCheck u)
  have len : rs.length = T := by simp [rs,physical,assignedRounds]
  have prior (t : Fin T) (u : Site L) : record s hL A (t.castSucc,u) = early t u := by
    have hc : record s hL A (t.castSucc,u) = sectorRecord s hL (extraction A) (t.castSucc,u) := by
      simp [record,Fintype.sum_sum_type,col,terminal,sectorRecord,extraction,Finset.sum_apply]
    rw [hc,sectorRecord_eq_records,records_append]
    exact congrFun (prefix_diff rs _ 0 t.val (by rw [len]; exact t.isLt)) _
  have total (u : Site L) : (∑ k, record s hL A (k,u)) = s.checkBoundary v u := by
    have he : timeSum (record s hL A) = s.checkBoundary v := by
      rw [record,map_sum,hv,effective_eq,map_sum]
      exact sum_congr rfl fun i _ => timeSum_col s hL i (A i)
    exact congrFun he u
  funext ⟨k,u⟩
  induction k using Fin.lastCases with
  | cast t => simpa [observed,rs,early] using (prior t u).symm
  | last =>
    have ht := total u
    rw [Fin.sum_univ_castSucc] at ht
    simp only [prior] at ht
    simp only [observed,Fin.lastCases_last]
    rw [← ht]
    change (_ + _) + (∑ t, early t u) = _
    rw [add_right_comm, F2.add_self, zero_add]

/-- Sector projection keeps every charged read flip and projects the actual
extraction Pauli at each occupied hardware location. -/
def project (s : Sector) (A : History L T) : History L T
  | .inl i => (A (.inl i)).map fun f => ⟨f.val.project s,(Fault.slot_project ..).trans f.property⟩
  | .inr e => A (.inr e)

theorem support_project (s : Sector) (A : History L T) : support (project s A) = support A := by
  ext i
  rw [support,support,mem_filter,mem_filter]
  simp only [mem_univ,true_and]
  cases i with
  | inl i =>
    change ((A (.inl i)).map _).isSome = true ↔ _
    cases A (.inl i) <;> rfl
  | inr e => rfl

theorem record_project (s : Sector) (hL : 2 ≤ L) (A : History L T) :
    record s hL (project s A) = record s hL A := by
  apply sum_congr rfl
  intro i _
  cases i with
  | inr e => rfl
  | inl i =>
    cases ha : A (.inl i) with
    | none => simp [project,ha]; rfl
    | some f =>
      funext v
      let value (g : Fault L) :=
        (if v.1 = i.val.1.castSucc then g.insert.flip (s.measuredCheck v.2) else 0) +
        (if v.1 = i.val.1.succ then g.insert.nextDetector hL (s.measuredCheck v.2) else 0)
      have h₁ : project s A (.inl i) =
          some ⟨f.val.project s,(Fault.slot_project ..).trans f.property⟩ := by
        simp [project,ha]
        rfl
      rw [h₁]
      change value (f.val.project s) = value f.val
      simp only [value,Fault.insert_project,
        Insertions.nextDetector,Pi.add_apply,output_project,flip_project,syndrome_checks]
      cases s <;> rfl

/-- A minimum on the extended alphabet. Its input is just the sector detector
vector computed from the measured bits. Impossible records use the empty history. -/
noncomputable def estimate (s : Sector) (hL : 2 ≤ L) (D : Word L T) : History L T := by
  classical
  let P (n : ℕ) := ∃ B : History L T, record s hL B = D ∧ (support B).card = n
  exact if h : ∃ n, P n then project s (Nat.find_spec h).choose else fun _ => none

theorem estimate_spec (s : Sector) (hL : 2 ≤ L) (A : History L T) :
    let B := estimate s hL (record s hL A)
    record s hL B = record s hL A ∧
      ∀ F, record s hL F = record s hL A → (support B).card ≤ (support F).card := by
  classical
  let P (n : ℕ) := ∃ B : History L T, record s hL B = record s hL A ∧ (support B).card = n
  have h : ∃ n, P n := ⟨_,A,rfl,rfl⟩
  dsimp only
  rw [estimate,dite_eq_left h,record_project,support_project]
  exact ⟨(Nat.find_spec h).choose_spec.1, fun F hf =>
    (Nat.find_spec h).choose_spec.2.trans_le (Nat.find_min' h ⟨F,hf,rfl⟩)⟩

end Toric.Extraction.Destructive
