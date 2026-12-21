/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.SurfaceCodeRelayThreshold

/-!
# Sparse comparison marks for two native scans on the merged patch

One pair of Pauli components at a data site can be represented by a
single data-entry mark. A flipped Z-check record uses a readout mark.
These effective marks will only be used to compare the circuit to the
existing surgery decoder. They do not add any physical operations.
-/

open Finset Matrix ZFrame SurfaceComputation
open LatticeSurgery.Seam.Persistent (shift)
open Toric.Extraction (bitSign sign_add)

namespace LatticeSurgery.Seam.Parallel.Merged

open Bell (Mask pa pa_apply pa_right)
open Noise (DataBits)

variable {m : ℕ}

def entry (q : Data m) : Slot m := .inl (.inr q)

def bit (j : Check m) : Slot m := .inr (.inr (.inr j))

def active (a : Mask (Data m)) := F2.support a.1 ∪ F2.support a.2

def put (a : Mask (Data m)) (q : Data m) : Mark m :=
  ⟨entry q, (⟨fun _ => a.1 q, fun _ => a.2 q, 0⟩ : Pauli Unit)⟩

def tell (b : Word m) (j : Check m) : Mark m := ⟨bit j, b j⟩

noncomputable def inputs (a : Mask (Data m)) := (active a).toList.map (put a)

noncomputable def reports (b : Word m) := (F2.support b).toList.map (tell b)

noncomputable def marks (a : Mask (Data m)) (b : Word m) := inputs a ++ reports b

theorem site {a : Mask (Data m)} {b : Word m} {l : Mark m} (h : l ∈ marks a b) :
    (∃ q ∈ active a, l.1 = entry q) ∨ (∃ j ∈ F2.support b, l.1 = bit j) := by
  rcases List.mem_append.mp h with h|h
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h
    exact .inl ⟨q, mem_toList.mp hq, rfl⟩
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp h
    exact .inr ⟨j, mem_toList.mp hj, rfl⟩

def point (q : Data m) (x : F2) : Bits m := Pi.single (.inr q) x

def blank (v : DataBits m) : Bits m := Sum.elim 0 v

theorem at_prep (a : Mask (Data m)) (l : List (Data m)) :
    (atClock (.inl ()) (l.map (put a))).x = (l.map fun q => point q (a.1 q)).sum ∧
    (atClock (.inl ()) (l.map (put a))).z = (l.map fun q => point q (a.2 q)).sum := by
  induction l with
  | nil => exact ⟨rfl, rfl⟩
  | cons q l ih =>
    have e : atClock (.inl ()) ((q :: l).map (put a)) =
        atClock (.inl ()) (l.map (put a)) * inserted (entry q) (put a q).2 := by
      simp [atClock, put, entry, clock]
    rw [e, GenPauli.mul_x, GenPauli.mul_z, ih.1, ih.2]
    simp only [List.map_cons, List.sum_cons]
    constructor <;> rw [add_comm] <;> rfl

theorem sum_point (v : DataBits m) (s : Finset (Data m)) (h : F2.support v ⊆ s) :
    (∑ q ∈ s, point q (v q)) = blank v := by
  funext w
  rw [Finset.sum_apply]
  rcases w with _|q
  · simp [point, blank]
  · by_cases hq : q ∈ s
    · simp [point, blank, Pi.single_apply, hq]
    · have hz : v q = 0 := Classical.byContradiction fun e => hq (h (F2.mem_support.mpr e))
      simp [point, blank, Pi.single_apply, hq, hz]

noncomputable def stamp (a : Mask (Data m)) := atClock (.inl ()) (inputs a)

theorem bits (a : Mask (Data m)) : (stamp a).x = blank a.1 ∧ (stamp a).z = blank a.2 := by
  have e := at_prep a (active a).toList
  rw [Finset.sum_map_toList, Finset.sum_map_toList, sum_point a.1 (active a) subset_union_left,
    sum_point a.2 (active a) subset_union_right] at e
  exact e

theorem flips_inputs (a : Mask (Data m)) : flips (inputs a) = 0 := by
  unfold flips inputs
  induction (active a).toList <;> simp_all [put, entry, reportFlip]

theorem flips_reports (b : Word m) : flips (reports b) = b := by
  unfold flips reports
  rw [List.map_map, Finset.sum_map_toList]
  funext j
  rw [Finset.sum_apply]
  by_cases h : j ∈ F2.support b
  · simp [tell, bit, reportFlip, Pi.single_apply, h]
  · have hz := not_not.mp (mt F2.mem_support.mpr h)
    simp [tell, bit, reportFlip, Pi.single_apply, h, hz]

theorem flips_marks (a : Mask (Data m)) (b : Word m) : flips (marks a b) = b := by
  change flips (inputs a ++ reports b) = b
  rw [show flips (inputs a ++ reports b) = flips (inputs a) + flips (reports b) by
    simp only [flips, List.map_append, List.sum_append], flips_inputs, flips_reports, zero_add]

end LatticeSurgery.Seam.Parallel.Merged
