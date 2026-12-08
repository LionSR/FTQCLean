/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.ToricReadoutProjection

/-!
# Minimum-location decoding of a destructive toric measurement

A history charges distinct extraction slots within each round and one
additional classical measurement location per flipped data edge. The decoder
sees the relevant noisy extraction outcomes and the terminal check parities
computed from the measured data word. The two logical bits stay out of its
consistency test.
-/

open Finset Matrix

namespace Toric.Extraction

variable {L : ℕ}

/-- Terminal read faults belong to distinct physical data measurements, after
all extraction rounds and any charged final data idles. -/
structure ReadoutHistory (L : ℕ) where
  rounds : List (List (Fault L))
  flips : Finset (Edge L)

def flipMask (F : Finset (Edge L)) : Edge L → F2 := ∑ e ∈ F, Pi.single e 1

@[simp] theorem flipMask_apply (F : Finset (Edge L)) (e : Edge L) :
    flipMask F e = if e ∈ F then 1 else 0 := by
  simp [flipMask, Finset.sum_apply, Pi.single_apply]

def ReadoutHistory.weight (H : ReadoutHistory L) : ℕ := cost H.rounds + H.flips.card

def ReadoutHistory.effective (H : ReadoutHistory L) (s : Sector) : Edge L → F2 :=
  s.component (evolved H.rounds 1) + flipMask H.flips

def ReadoutHistory.project (s : Sector) (H : ReadoutHistory L) : ReadoutHistory L :=
  ⟨projectRounds s H.rounds, H.flips⟩

@[simp] theorem effective_project (s : Sector) (H : ReadoutHistory L) :
    (H.project s).effective s = H.effective s := by
  have eq := evolved_project s H.rounds 1
  simp only [projectPauli_one] at eq
  simp [ReadoutHistory.project, ReadoutHistory.effective, eq]

@[simp] theorem weight_project (s : Sector) (H : ReadoutHistory L) :
    (H.project s).weight = H.weight := by simp [ReadoutHistory.project, ReadoutHistory.weight]

/-- Restrict the observed ancilla records to the measured CSS check family. -/
def checkRows (s : Sector) (rs : List (Anc L → F2)) : List (Site L → F2) :=
  rs.map fun r => r ∘ s.measuredCheck

private theorem checkRows_project (s : Sector) (hL : 2 ≤ L) (H : ReadoutHistory L) :
    checkRows s (extractionRecords hL (H.project s).rounds 1) =
      checkRows s (extractionRecords hL H.rounds 1) := by
  have eq := extractionRecords_project hL s H.rounds 1
  simp only [projectPauli_one] at eq
  rw [ReadoutHistory.project, eq]
  cases s <;> simp [checkRows, List.map_map, Function.comp_def, Sector.measuredCheck,
    Sector.keepRead]

/-- A single-sector candidate at the selected duration; its only terminal
input is the measured syndrome. The opposite terminal syndrome of the
projected Pauli is automatically zero. -/
def FitsReadout (s : Sector) (hL : 2 ≤ L) (rows : List (Site L → F2))
    (terminal : Site L → F2) (H : ReadoutHistory L) : Prop :=
  Admissible H.rounds ∧ projectRounds s H.rounds = H.rounds ∧
    checkRows s (extractionRecords hL H.rounds 1) = rows ∧
    s.checkBoundary (H.effective s) = terminal

theorem FitsReadout.rounds_length {s : Sector} {hL : 2 ≤ L} {rows : List (Site L → F2)}
    {terminal : Site L → F2} {H : ReadoutHistory L} (h : FitsReadout s hL rows terminal H) :
    H.rounds.length = rows.length := by
  simpa [checkRows] using congrArg List.length h.2.2.1

/-- The projected genuine history is an admissible witness, including the
observed read flips, for the information available to the decoder. -/
theorem true_projection_fits (s : Sector) (hL : 2 ≤ L) (H : ReadoutHistory L)
    (ha : Admissible H.rounds) :
    FitsReadout s hL (checkRows s (extractionRecords hL H.rounds 1))
      (s.checkBoundary (H.effective s)) (H.project s) :=
  ⟨admissible_project s _ ha, projection_idempotent s _, checkRows_project s hL H,
    congrArg _ (effective_project s H)⟩

/-- Noncomputable minimum-count reference decoder. No preimage is required
for impossible observations, for which the fallback has no faults. -/
noncomputable def readoutEstimate (s : Sector) (hL : 2 ≤ L) (rows : List (Site L → F2))
    (terminal : Site L → F2) : ReadoutHistory L := by
  classical
  let P (k : ℕ) := ∃ H : ReadoutHistory L, FitsReadout s hL rows terminal H ∧ H.weight = k
  exact if h : ∃ k, P k then (Nat.find_spec h).choose else ⟨[],∅⟩

theorem readoutEstimate_spec (s : Sector) (hL : 2 ≤ L) {rows : List (Site L → F2)}
    {terminal : Site L → F2} {A : ReadoutHistory L} (ha : FitsReadout s hL rows terminal A) :
    FitsReadout s hL rows terminal (readoutEstimate s hL rows terminal) ∧
      (readoutEstimate s hL rows terminal).weight ≤ A.weight := by
  classical
  let P k := ∃ H : ReadoutHistory L, FitsReadout s hL rows terminal H ∧ H.weight = k
  have hw : P A.weight := ⟨A,ha,rfl⟩
  have ex : ∃ k, P k := ⟨_,hw⟩
  unfold readoutEstimate
  rw [dite_eq_left ex]
  exact ⟨(Nat.find_spec ex).choose_spec.1,
    (Nat.find_spec ex).choose_spec.2.trans_le (Nat.find_min' ex hw)⟩

private theorem flipMask_bound (s : Sector) (o : Bool) (F : Finset (Edge L)) :
    hammingNorm (cutWord s o (flipMask F)) ≤ F.card := by
  induction F using Finset.induction_on with
  | empty => simp [flipMask, cut_zero]
  | @insert e F he ih =>
    rw [flipMask, sum_insert he, cut_add, card_insert_of_notMem he]
    exact (hammingNorm_add_le _ _).trans ((Nat.add_le_add
      (support_cut s o (oneEach_single e 1)) ih).trans_eq (Nat.add_comm 1 F.card))

private theorem effective_bound (s : Sector) (hL : 2 ≤ L) (o : Bool) (H : ReadoutHistory L) :
    hammingNorm (cutWord s o (H.effective s)) ≤ H.weight := by
  have h := evolved_bound H.rounds hL s o 1
  have hz : s.component (1 : Pauli (Edge L)) = 0 := by cases s <;> rfl
  simp only [hz, cut_zero, hammingNorm_zero, add_zero] at h
  rw [ReadoutHistory.effective, cut_add]
  exact (hammingNorm_add_le _ _).trans (Nat.add_le_add h (flipMask_bound s o _))

/-- Matching the actually measured terminal check family closes the residual
in the relevant grid. The parallel-cut proof applies at any chosen cut,
including on a size-two torus with parallel labelled edges. -/
theorem readout_directional_distance (s : Sector) (hL : 2 ≤ L) (cut : Site L)
    (A B : ReadoutHistory L) (hsyn : s.checkBoundary (A.effective s) =
      s.checkBoundary (B.effective s)) (short : A.weight + B.weight < L) :
    s.logicalLabel cut (A.effective s) = s.logicalLabel cut (B.effective s) := by
  let e := A.effective s + B.effective s
  have hz : s.checkBoundary e = 0 := by
    simp only [e, map_add, hsyn, F2.vec_add_self]
  have hc : boundary (primal s e) = 0 := by
    cases s with
    | z => exact hz
    | x => exact funext fun ⟨i,j⟩ => congrFun hz (j,i)
  have hw (o : Bool) : hammingNorm (cutWord s o e) < L := by
    rw [show e = _ from rfl, cut_add]
    exact lt_of_le_of_lt ((hammingNorm_add_le _ _).trans
      (Nat.add_le_add (effective_bound s hL o A) (effective_bound s hL o B))) short
  let origin : Site L := (⟨0,by omega⟩,⟨0,by omega⟩)
  have hw0 : winding origin (primal s e) = 0 := short_closed hL s e hc hw
  have hlabel : s.logicalLabel cut e = 0 := by
    cases s with
    | x => exact (winding_eq_of_closed hL cut.swap origin hc).trans hw0
    | z => exact (winding_eq_of_closed hL cut origin hc).trans hw0
  change s.logicalLabel cut (A.effective s + B.effective s) = 0 at hlabel
  rwa [map_add, CharTwo.add_eq_zero] at hlabel

/-- Logical result computed from the reported word and reference history.
Only the inferred terminal checks are passed to the reference decoder. -/
noncomputable def correctedReadout (s : Sector) (hL : 2 ≤ L) (cut : Site L)
    (rows : List (Site L → F2)) (v : Edge L → F2) : F2 × F2 :=
  let est := readoutEstimate s hL rows (s.checkBoundary v)
  s.logicalLabel cut (v + est.effective s)

theorem correctedReadout_of_fit (s : Sector) (hL : 2 ≤ L) (cut : Site L) (A : ReadoutHistory L)
    (ha : Admissible A.rounds) (short : 2 * A.weight < L) (v : Edge L → F2)
    (hword : s.checkBoundary (v + A.effective s) = 0) :
    correctedReadout s hL cut (checkRows s (extractionRecords hL A.rounds 1)) v =
      s.logicalLabel cut (v + A.effective s) := by
  have check : s.checkBoundary v = s.checkBoundary (A.effective s) := by
    rw [map_add] at hword
    funext u
    exact CharTwo.add_eq_zero.mp (congrFun hword u)
  have hf := true_projection_fits s hL A ha
  rw [← check] at hf
  obtain ⟨fit,le⟩ := readoutEstimate_spec s hL hf
  rw [weight_project] at le
  have shifts := readout_directional_distance s hL cut _ A (fit.2.2.2.trans check) (by omega)
  simp only [correctedReadout, map_add, shifts]

end Toric.Extraction
