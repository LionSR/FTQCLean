/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.Surface.Seam.ParallelFault

/-!
# Bounded reverse incidence of physical open-seam surgery detectors

A target reads at most four data sites. Each of these sites and the target
belongs to a single gate or wait in each tick. A detector can see only the
injection round and its successor. This counts physical locations admitting
any Pauli label, with independent read and classical-report slots.
-/

open Finset Matrix
open LatticeSurgery.Seam.Noise (DataBits)

namespace LatticeSurgery.Seam.Parallel

variable {m T : ℕ}

abbrev Clock := Unit ⊕ (Tick ⊕ Bool)

def clock : Slot m → Clock
  | .inl _ => .inl ()
  | .inr (.inl ⟨d,_⟩) => .inr (.inl d)
  | .inr (.inr (.inl _)) => .inr (.inr false)
  | .inr (.inr (.inr _)) => .inr (.inr true)

/-- A data site has no classical report. Mapping that unused argument to
its read-layer wait gives a harmless overestimate of the candidate set. -/
private noncomputable def address : Clock → Site m → Slot m
  | .inl _, w => .inl w
  | .inr (.inl d), w => .inr (.inl ⟨d,(stage m d).locationAt w⟩)
  | .inr (.inr false), w => .inr (.inr (.inl w))
  | .inr (.inr true), .inl j => .inr (.inr (.inr j))
  | .inr (.inr true), .inr q => .inr (.inr (.inl (.inr q)))

private theorem address_eq (l : Slot m) (w : Site m) (hit : w ∈ touch l) :
    address (clock l) w = l := by
  rcases l with v|(⟨d,b|v⟩|v|r)
  · exact congrArg Sum.inl (mem_singleton.mp hit)
  · simp only [address,clock,(stage m d).locationAt_eq (.inl b) w hit]
  · simp only [address,clock,(stage m d).locationAt_eq (.inr v) w hit]
  · obtain rfl := mem_singleton.mp hit
    rfl
  · obtain rfl := mem_singleton.mp hit
    rfl

def neighborhood (j : Check m) : Finset (Site m) :=
  insert (.inl j) ((F2.support ((surfaceMergeHZ m).row j)).image Sum.inr)

theorem neighborhood_card (j : Check m) : #(neighborhood j) ≤ 5 := by
  have rows := surfaceMerge_rowWeightLe_Z m j
  exact (card_insert_le ..).trans (Nat.add_le_add_right (card_image_le.trans rows) 1)

noncomputable def incident (A : Finset (Site m)) : Finset (Slot m) := by
  classical
  exact ((univ : Finset Clock) ×ˢ A).image (fun z => address z.1 z.2)

theorem incident_of_touch (A : Finset (Site m)) (l : Slot m) (w : Site m)
    (hw : w ∈ A) (hit : w ∈ touch l) : l ∈ incident A := by
  classical
  exact mem_image.mpr ⟨(clock l,w),mem_product.mpr ⟨mem_univ _,hw⟩,address_eq l w hit⟩

theorem incident_card (A : Finset (Site m)) : #(incident A) ≤ 15 * #A := by
  classical
  apply card_image_le.trans
  rw [card_product,card_univ,show Fintype.card Clock = 15 by decide]

noncomputable abbrev candidates (j : Check m) := incident (neighborhood j)

theorem candidates_card (j : Check m) : #(candidates j) ≤ 75 := by
  exact (incident_card _).trans (Nat.mul_le_mul_left _ (neighborhood_card j))

private theorem silent (l : Slot m) (e : Label l) (j : Check m) (away : l ∉ candidates j) :
    current l e j = 0 ∧ later l e j = 0 := by
  classical
  have off (w : Site m) (near : w ∈ neighborhood j) : w ∉ touch l := by
    intro hit
    apply away
    exact incident_of_touch _ _ _ near hit
  have anc := off (.inl j) (mem_insert_self ..)
  have data (q : Data m) (h : surfaceMergeHZ m j q = 1) : dataX l e q = 0 := by
    apply x_off _ _ _ (off (.inr q) _)
    apply mem_insert_of_mem
    have nz : surfaceMergeHZ m j q ≠ 0 := by rw [h]; decide
    exact mem_image.mpr ⟨q,F2.mem_support.mpr nz,rfl⟩
  have total := delta_local ticks (dataX l e) j data
  rw [delta_all] at total
  exact ⟨by simp [current,report_off l e j anc,x_off l e _ anc,delta_local _ _ j data],total⟩

/-- Actual displacement before, at, and after a single injection. The
first raw seam word includes a freely measured gauge. The final slice has
no following perfect read. -/
def raw (t : Fin (T + 1)) (l : Slot m) (e : Label l) : Time.Tape m T := fun i =>
  if i < t then 0 else if i = t then current l e else later l e

theorem detector_local (i t : Fin (T + 1)) (j : Check m) (l : Slot m) (e : Label l)
    (hit : Time.Detector.differences (raw t l e) (i, j) ≠ 0) :
    t ∈ ({i,i - 1} : Finset _) ∧ l ∈ candidates j := by
  classical
  constructor
  · by_contra miss
    simp only [mem_insert,mem_singleton,not_or] at miss
    apply hit
    induction i using Fin.cases with
    | zero =>
      have ht := lt_of_le_of_ne (Fin.zero_le t) (Ne.symm miss.1)
      cases j <;> simp [Time.Detector.differences,raw,ht]
    | succ a =>
      have ne : t ≠ a.castSucc := by
        intro eq
        apply miss.2
        rw [eq,← Fin.coeSucc_eq_succ,add_sub_cancel_right]
      have same : a.castSucc < t ↔ a.succ < t := by
        have ns := mt Fin.ext miss.1
        change t.val ≠ a.val + 1 at ns
        change a.val < t.val ↔ a.val + 1 < t.val
        omega
      by_cases lt : a.succ < t <;>
        simp [Time.Detector.differences,raw,same,lt,Ne.symm ne,Ne.symm miss.1,F2.add_self]
  · by_contra miss
    obtain ⟨cur,fut⟩ := silent l e j miss
    have zero (v : Fin (T + 1)) : raw t l e v j = 0 := by
      unfold raw
      split_ifs <;> first | rfl | exact cur | exact fut
    apply hit
    induction i using Fin.cases with
    | zero => rcases j with j|r <;> simp [Time.Detector.differences,zero]
    | succ a => simp [Time.Detector.differences,zero]

/-- Uniform reverse degree of one detector in the physical location/record
incidence relation. Quantifying Pauli labels before counting charges both
outputs of a CNOT only once. -/
theorem reverse_incidence (i : Fin (T + 1)) (j : Check m) :
    letI := Classical.propDecidable
    #(univ.filter fun z : Fin (T + 1) × Slot m => ∃ e : Label z.2,
      Time.Detector.differences (raw z.1 z.2 e) (i, j) ≠ 0) ≤ 150 := by
  classical
  apply (card_le_card (t := ({i,i - 1} : Finset _) ×ˢ candidates j) ?_).trans
  · rw [card_product]
    have two : #({i,i - 1} : Finset _) ≤ 2 := (card_insert_le ..).trans (by simp)
    exact Nat.mul_le_mul two (candidates_card j)
  · intro z hz
    obtain ⟨e,hit⟩ := (mem_filter.mp hz).2
    exact mem_product.mpr (detector_local _ _ _ _ _ hit)

end LatticeSurgery.Seam.Parallel
