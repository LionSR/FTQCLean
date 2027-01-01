/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Counting.Leakage.ThresholdDefs

/-!
# Indistinguishable toric memory histories

Circuit part of the converse for the leakage model of `LeakageThresholdDefs`.
Split a shortest logical Z loop between two histories on complementary columns.
The records agree even at the perfect terminal measurement. No Pauli correction
computed from that record can succeed on both histories.
-/

open Finset

namespace Toric.Extraction.Leakage

variable {L T : ℕ}

/-- Failure of an arbitrary record-only Pauli correction, up to stabilizer and
global phase. This includes corrections obtained by estimating a fault history. -/
def RecordFailure (hL : 2 ≤ L) (F : FaultAssignment L T)
    (D : List (Anc L → F2) → Pauli (Edge L)) : Prop :=
  ¬ ∃ k : ZMod 4, GenPauli.scalar k *
    (evolved (assignedRounds F) 1 * D (records hL (assignedRounds F) 1)) ∈
    (toricCode L hL).toStabCode

/-- A single Z-error bit in column `i` of row `j`. -/
def column (j i : Fin L) : Edge L → F2 := Pi.single (.inl (i,j)) 1

theorem sum_column (j : Fin L) : ∑ i, column j i = loops (j,j) (1,0) := by
  funext e
  rcases e with ⟨x,y⟩ | ⟨x,y⟩
  · by_cases hy : y = j <;> simp [column, Pi.single_apply, loops, hy]
  · simp [column, loops]

/-- One charged fault per column. Together they produce a silent logical
Z loop. The detector condition is checked separately for each construction. -/
structure Pattern (L T : ℕ) (j : Fin L) where
  loc : Fin L → ChargedLocation L T
  inj : Function.Injective loc
  fault : Fin L → Fault L
  slot : ∀ i, (fault i).slot = (loc i).val.2
  z : ∀ i, (fault i).insert.output.z = column j i
  silent : ∀ (hL : 2 ≤ L) (k : Fin (T + 1)) (a : Anc L),
    ∑ i, detectorColumn hL (loc i).val.1 (fault i) k a = 0

namespace Pattern

variable {j : Fin L}

/-- Activate any subset of a row of faults. -/
noncomputable def history (P : Pattern L T j) (S : Finset (Fin L)) :
    FaultAssignment L T := fun x =>
  if h : x ∈ S.image (P.loc) then
    let ex := mem_image.mp h
    some ⟨P.fault ex.choose,
      (P.slot _).trans (congrArg (fun i : ChargedLocation L T => i.val.2) ex.choose_spec.2)⟩
  else none

theorem occupied_history (P : Pattern L T j) (S : Finset (Fin L)) :
    occupiedSites (P.history S) = S.image (P.loc) := by
  ext x
  by_cases h : x ∈ S.image (P.loc) <;> simp [occupiedSites, history, h, -mem_image]

theorem sum_history (P : Pattern L T j) (S : Finset (Fin L))
    {B : Type*} [AddCommMonoid B] (φ : ChargedLocation L T → Fault L → B) :
    ∑ x, fromLabel (P.history S x) (φ x) =
      ∑ i ∈ S, φ (P.loc i) (P.fault i) := by
  rw [← sum_subset (subset_univ (S.image (P.loc))) (by
    intro x _ hx
    simp [history, hx, fromLabel]), sum_image (P.inj).injOn]
  refine sum_congr rfl fun i hi => ?_
  have h := mem_image_of_mem (P.loc) hi
  have eq := P.inj (mem_image.mp h).choose_spec.2
  simp [history, h, fromLabel, eq]

theorem sum_z (P : Pattern L T j) :
    ∑ i, (P.fault i).insert.output.z = loops (j,j) (1,0) := by
  simp_rw [P.z]
  exact sum_column j

/-- Even the complete circuit record cannot distinguish the two strings. -/
theorem records_compl (P : Pattern L T j) (hL : 2 ≤ L)
    (S : Finset (Fin L)) :
    records hL (assignedRounds (P.history S)) 1 =
      records hL (assignedRounds (P.history Sᶜ)) 1 := by
  apply (assigned_records_eq_iff _ _ _).mpr
  intro k a
  rw [sum_history, sum_history, ← CharTwo.add_eq_zero, sum_add_sum_compl]
  exact P.silent hL k a

/-- Complementary histories have a full row of Z errors as their
binary difference. This holds before choosing a decoder. -/
theorem z_compl (P : Pattern L T j) (S : Finset (Fin L)) :
    (evolved (assignedRounds (P.history S)) 1).z +
      (evolved (assignedRounds (P.history Sᶜ)) 1).z = loops (j,j) (1,0) := by
  have data (U : Finset (Fin L)) :
      (evolved (assignedRounds (P.history U)) 1).z =
      ∑ i ∈ U, (P.fault i).insert.output.z := by
    change Sector.z.component _ = _
    rw [assigned_evolved, sum_history]
    rfl
  rw [data, data, sum_add_sum_compl, P.sum_z]

/-- Every decoder using just the record fails on at least one half of the pair. -/
theorem recordFailure_or_compl (P : Pattern L T j) (hL : 2 ≤ L)
    (S : Finset (Fin L)) (D : List (Anc L → F2) → Pauli (Edge L)) :
    RecordFailure hL (P.history S) D ∨ RecordFailure hL (P.history Sᶜ) D := by
  by_contra! h
  obtain ⟨h₁, h₂⟩ := h
  unfold RecordFailure at h₁ h₂
  rw [not_not] at h₁ h₂
  have hz := ((pauliCorrection_iff hL (j,j) (j,j) _ _).mp h₁).2.1
  have hz' := ((pauliCorrection_iff hL (j,j) (j,j) _ _).mp h₂).2.1
  rw [P.records_compl hL S] at hz
  have he := hz.trans hz'.symm
  rw [← CharTwo.add_eq_zero, ← map_add, P.z_compl, winding_loops] at he
  exact one_ne_zero (congrArg Prod.fst he)

/-- Activating the entire pattern is an undetected logical fault. -/
theorem logical (P : Pattern L T j) (hL : 2 ≤ L) :
    records hL (assignedRounds (P.history univ)) 1 =
      records hL (assignedRounds (emptyAssignment L T)) 1 ∧
    CircuitLogicalFailure hL (P.history univ) (emptyAssignment L T) := by
  have he : P.history (∅ : Finset (Fin L)) = emptyAssignment L T := by
    funext i
    simp [history, emptyAssignment]
  refine ⟨by simpa only [compl_univ, he] using P.records_compl hL univ, ?_⟩
  intro stable
  have hz := ((pauliCorrection_iff hL (j,j) (j,j) _ _).mp stable).2.1
  have full : (evolved (assignedRounds (P.history univ)) 1).z = loops (j,j) (1,0) := by
    change Sector.z.component _ = _
    rw [assigned_evolved, sum_history]
    exact P.sum_z
  have clean : (evolved (assignedRounds (emptyAssignment L T)) 1).z = 0 := by
    change Sector.z.component _ = _
    rw [assigned_evolved]
    simp [emptyAssignment, fromLabel]
  rw [full, clean, winding_loops, map_zero] at hz
  exact one_ne_zero (congrArg Prod.fst hz)

end Pattern

/-- Final data idle at column `i` of row `j`. -/
def rowLoc (hT : 1 ≤ T) (j i : Fin L) : ChargedLocation L T :=
  ⟨(⟨T - 1, by omega⟩, .finalIdle (.inl (i,j))), by
    change T - 1 + 1 = T
    omega⟩

private theorem rowLoc_inj (hT : 1 ≤ T) (j : Fin L) : Function.Injective (rowLoc hT j) := by
  intro a b h
  have he : Slot.finalIdle (.inl (a,j)) = Slot.finalIdle (.inl (b,j)) :=
    congrArg (fun i : ChargedLocation L T => i.val.2) h
  exact (Prod.mk.inj (Sum.inl.inj (Slot.finalIdle.inj he))).1

private def rowFault (j i : Fin L) := Fault.finalIdle (.inl (i,j)) (Pauli.Z ())

private theorem row_columns (hL : 2 ≤ L) (j : Fin L) (t k : ℕ) (a : Anc L) :
    ∑ i, detectorColumn hL t (rowFault j i) k a = 0 := by
  have flip (i : Fin L) : (rowFault j i).insert.flip = 0 := quiet_flip
  have x (i : Fin L) : (rowFault j i).insert.output.x = 0 := by
    change Sector.x.component (Fault.finalIdle _ _).insert.output = _
    rw [finalIdle_component]
    simp [Sector.component]
  simp only [detectorColumn, Insertions.nextDetector, Pi.add_apply, flip, Pi.zero_apply,
    ite_self, zero_add, add_zero]
  by_cases ht : k = t + 1
  · simp only [ht, ite_true, syndrome_checks]
    cases a with
    | inl v =>
      change ∑ i, boundary (rowFault j i).insert.output.z v = 0
      have z (i : Fin L) : (rowFault j i).insert.output.z = column j i :=
        finalIdle_component .z _ _
      simp_rw [z]
      rw [← Finset.sum_apply, ← map_sum, sum_column, boundary_loops]
      rfl
    | inr u =>
      change ∑ i, plaquetteBoundary (rowFault j i).insert.output.x u = 0
      simp [x, plaquetteBoundary, dualChain]
  · simp [ht]

/-- One Z per edge of a horizontal loop in the final data idle. -/
def idlePattern (hT : 1 ≤ T) (j : Fin L) : Pattern L T j where
  loc := rowLoc hT j
  inj := rowLoc_inj hT j
  fault := rowFault j
  slot _ := rfl
  z _ := finalIdle_component .z _ _
  silent hL k a := row_columns hL j (T - 1) k a

end Toric.Extraction.Leakage
