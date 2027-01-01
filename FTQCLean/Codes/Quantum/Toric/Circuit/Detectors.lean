/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.Toric.Circuit.FaultHistory

/-!
# Detector differences of physical toric extraction records

The incoming syndrome is known and the last raw record is a perfect measurement.
Each physical insertion contributes to the detector at its own round and the
next detector, including the terminal one. The labels are the actual joint star
and face readouts of the extraction instrument.
-/

open Matrix

namespace Toric.Extraction

variable {L : ℕ}

/-- Consecutive XOR differences, including the first record relative to `prev`. -/
def detectorDifferences (prev : Anc L → F2) : List (Anc L → F2) → List (Anc L → F2)
  | [] => []
  | r :: rs => (prev + r) :: detectorDifferences r rs

theorem detectorDifferences_injective (prev : Anc L → F2) :
    Function.Injective (detectorDifferences prev) := by
  intro rs ss h
  induction rs generalizing prev ss with
  | nil => cases ss <;> simp_all [detectorDifferences]
  | cons r rs ih =>
    cases ss with
    | nil => simp [detectorDifferences] at h
    | cons s ss =>
      obtain ⟨rfl, htail⟩ := (by simpa [detectorDifferences] using h :
        r = s ∧ detectorDifferences r rs = detectorDifferences s ss)
      rw [ih _ htail]

/-- Contribution of this round at the following detector time. -/
def Insertions.nextDetector (hL : 2 ≤ L) (h : Insertions L) : Anc L → F2 :=
  Pauli.syndrome (checks hL) h.output + h.flip

/-- A detector slice receives the delayed contribution of the preceding round
and the immediate flip of the current round. Only the delayed term remains at
the perfect terminal measurement. -/
def detectorSlices (hL : 2 ≤ L) (carry : Anc L → F2) :
    List (List (Fault L)) → List (Anc L → F2)
  | [] => [carry]
  | fs :: hs => (carry + (install fs).flip) ::
      detectorSlices hL ((install fs).nextDetector hL) hs

private theorem cancel_pair (a b c : Anc L → F2) : (a + b) + (a + c) = b + c := by
  rw [add_add_add_comm, F2.vec_add_self, zero_add]

/-- This identity is for the raw records certified by `memoryOperator_on_encoded`.
It allows an incoming data Pauli, so it also applies to suffixes of a run. -/
theorem detectorDifferences_records (hL : 2 ≤ L) (hs : List (List (Fault L)))
    (E : Pauli (Edge L)) (carry : Anc L → F2) :
    detectorDifferences (Pauli.syndrome (checks hL) E + carry) (records hL hs E) =
      detectorSlices hL carry hs := by
  induction hs generalizing E carry with
  | nil =>
    simp only [records, detectorDifferences, detectorSlices, List.cons.injEq, and_true]
    simpa using cancel_pair (Pauli.syndrome (checks hL) E) carry 0
  | cons fs hs ih =>
    simp only [records, detectorDifferences, detectorSlices, cancel_pair, List.cons.injEq, true_and]
    rw [← ih]
    congr 1
    rw [Pauli.syndrome_mul, Insertions.nextDetector, cancel_pair]

/-- Encoded input, with initial syndrome zero and the perfect closing record included. -/
theorem records_eq_iff_detectorSlices_eq (hL : 2 ≤ L) (A B : List (List (Fault L))) :
    records hL A 1 = records hL B 1 ↔ detectorSlices hL 0 A = detectorSlices hL 0 B := by
  have e (hs : List (List (Fault L))) :
      detectorDifferences 0 (records hL hs 1) = detectorSlices hL 0 hs := by
    simpa using detectorDifferences_records hL hs 1 0
  rw [← e A, ← e B, (detectorDifferences_injective 0).eq_iff]

/-- On an encoded input the actual QICLean branch is zero for inconsistent
detectors. A consistent record gives the physically evolved data up to a
unit scalar. Both sides include the perfect terminal measurement. -/
theorem memoryOperator_detector_branch (hL : 2 ≤ L) (hs : List (List (Fault L)))
    (rs : List (Anc L → F2)) {ψ : (Edge L → F2) → ℂ}
    (hψ : ψ ∈ (toricCode L hL).toStabCode.codeSpace) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ memoryOperator hs rs *ᵥ ψ =
      if detectorDifferences 0 rs = detectorSlices hL 0 hs then
        c • (Pauli.toMatrix (evolved hs 1) *ᵥ ψ) else 0 := by
  have hd : detectorDifferences 0 (records hL hs 1) = detectorSlices hL 0 hs := by
    simpa using detectorDifferences_records hL hs 1 0
  rw [← hd]
  simpa only [(detectorDifferences_injective 0).eq_iff, map_one, Matrix.one_mulVec] using
    memoryOperator_on_encoded hL hs 1 rs hψ

private theorem syndrome_output_combine (hL : 2 ≤ L) (h k : Insertions L) :
    Pauli.syndrome (checks hL) (h.combine k).output =
      Pauli.syndrome (checks hL) h.output + Pauli.syndrome (checks hL) k.output := by
  rw [← Pauli.syndrome_mul]
  simp only [syndrome_checks]
  have hx := output_combine .x h k
  have hz := output_combine .z h k
  change (h.combine k).output.x = (h.output * k.output).x at hx
  change (h.combine k).output.z = (h.output * k.output).z at hz
  rw [hx, hz]

theorem nextDetector_combine (hL : 2 ≤ L) (h k : Insertions L) :
    (h.combine k).nextDetector hL = h.nextDetector hL + k.nextDetector hL := by
  simp only [Insertions.nextDetector, syndrome_output_combine, flip_combine]
  abel

theorem install_flip (fs : List (Fault L)) :
    (install fs).flip = (fs.map fun f => f.insert.flip).sum := by
  induction fs with
  | nil => exact quiet_flip
  | cons f fs ih => exact (flip_combine f.insert (install fs)).trans (by rw [ih]; rfl)

theorem install_nextDetector (hL : 2 ≤ L) (fs : List (Fault L)) :
    (install fs).nextDetector hL = (fs.map fun f => f.insert.nextDetector hL).sum := by
  induction fs with
  | nil => simp [install, Insertions.nextDetector, quiet_output, quiet_flip]
  | cons f fs ih => exact (nextDetector_combine hL f.insert (install fs)).trans (by rw [ih]; rfl)

/-- Exact superposition at an arbitrary detector time. Missing rounds have no
faults. At index zero the incoming carry replaces the preceding round. -/
theorem detectorSlices_getD (hL : 2 ≤ L) (hs : List (List (Fault L))) (t : ℕ)
    (carry : Anc L → F2) :
    (detectorSlices hL carry hs).getD t 0 =
      (if t = 0 then carry else (((hs.getD (t-1) []).map fun f =>
        f.insert.nextDetector hL).sum)) +
      ((hs.getD t []).map fun f => f.insert.flip).sum := by
  induction hs generalizing t carry with
  | nil => cases t <;> simp [detectorSlices, List.getD]
  | cons fs hs ih =>
    cases t with
    | zero => simp [detectorSlices, List.getD, install_flip]
    | succ t =>
      cases t with
      | zero =>
        simpa [detectorSlices, List.getD, install_nextDetector] using
          (ih 0 ((install fs).nextDetector hL))
      | succ t =>
        simpa [detectorSlices, List.getD] using ih (t+1) ((install fs).nextDetector hL)

/-- Detector column of one labelled circuit location in round `t`. -/
def detectorColumn (hL : 2 ≤ L) (t : ℕ) (f : Fault L) (k : ℕ) (a : Anc L) : F2 :=
  (if k = t then f.insert.flip a else 0) +
  (if k = t+1 then f.insert.nextDetector hL a else 0)

/-- One occupied location in an otherwise quiet finite experiment. -/
def singleFaultRounds (T : ℕ) (t : Fin T) (f : Fault L) : List (List (Fault L)) :=
  List.ofFn fun j : Fin T => if j = t then [f] else []

private theorem singleFaultRounds_getD {T : ℕ} (t : Fin T) (f : Fault L) (k : ℕ) :
    (singleFaultRounds T t f).getD k [] = if k = t.val then [f] else [] := by
  by_cases hk : k < T
  · simp [singleFaultRounds, List.getD, hk, Fin.ext_iff]
  · have hne : k ≠ t.val := by omega
    simp [singleFaultRounds, List.getD, hk, hne]

/-- Each column is the actual difference of the circuit records with this
single insertion. The statement also gives zero beyond the terminal time. -/
theorem detectorColumn_eq_records {T : ℕ} (hL : 2 ≤ L) (t : Fin T) (f : Fault L)
    (k : ℕ) (a : Anc L) :
    (detectorDifferences 0 (records hL (singleFaultRounds T t f) 1)).getD k 0 a =
      detectorColumn hL t f k a := by
  have hd := detectorDifferences_records hL (singleFaultRounds T t f) 1 0
  simp only [Pauli.syndrome_one, zero_add] at hd
  rw [hd, detectorSlices_getD]
  simp only [singleFaultRounds_getD, detectorColumn, Pi.add_apply]
  by_cases h : k = t.val
  · subst k
    cases t.val <;> simp
  · by_cases hn : k = t.val + 1
    · subst k
      simp
    · by_cases hk : k = 0
      · subst k
        simp [h]
      · have hm : k-1 ≠ t.val := by omega
        simp [h, hn, hk, hm]

end Toric.Extraction
