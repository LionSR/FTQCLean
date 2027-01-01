/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Trellis.BandDecoder.Cutoff
import FTQCLean.FT.Surface.Trellis.DecisionLimits.Deadline

/-!
# Comparing the full detector graph to its first window

Inject the short graph in the long graph. Restriction cannot add
weight. Extending by zero outside the image cannot add weight
either. Terminal coordinates are matched for bookkeeping and
carry no first-slice signature or detector syndrome.
-/

open Finset Matrix ZFrame SurfaceComputation
open LatticeSurgery.Seam.Persistent (shift)
open Toric.Extraction (sign_add)

namespace LatticeSurgery.Seam.Parallel.Merged.Deadline

open Memory.Extraction
open Noise (DataBits basis)

variable {m T : ℕ}

namespace Short

open Time.Detector (pack H L problem differences)
open Window

variable {r : ℕ} (hr : r ≤ T)

def insertSlot : Time.Detector.Slot m r ↪ Time.Detector.Slot m T where
  toFun
    | .inl (.inl (i, q)) => .inl (.inl (index hr i, q))
    | .inl (.inr (i, c)) => .inl (.inr (index hr i, c))
    | .inr q => .inr q
  inj' := by
    rintro ((⟨i, q⟩|⟨i, c⟩)|q) ((⟨j, v⟩|⟨j, d⟩)|v) h <;>
      simp_all [index, Fin.ext_iff]

def crop (x : Time.Detector.Slot m T → F2) := x ∘ insertSlot hr

noncomputable def expand (x : Time.Detector.Slot m r → F2) :=
  Function.extend (insertSlot hr) x 0

theorem undo (x : Time.Detector.Slot m r → F2) : crop hr (expand hr x) = x :=
  funext fun i => (insertSlot hr).injective.extend_apply _ _ i

theorem crop_cost (x : Time.Detector.Slot m T → F2) :
    hammingNorm (crop hr x) ≤ hammingNorm x := by
  rw [← F2.card_support, ← F2.card_support, ← card_map (f := insertSlot hr)]
  apply card_le_card
  intro v h
  obtain ⟨w, hw, rfl⟩ := mem_map.mp h
  have a := F2.mem_support.mp hw
  exact F2.mem_support.mpr a

theorem expand_cost (x : Time.Detector.Slot m r → F2) :
    hammingNorm (expand hr x) ≤ hammingNorm x := by
  classical
  rw [← F2.card_support, ← F2.card_support,
    ← card_map (s := F2.support x) (f := insertSlot hr)]
  apply card_le_card
  intro v h
  have a := F2.mem_support.mp h
  by_cases e : ∃ w, insertSlot hr w = v
  · obtain ⟨w, rfl⟩ := e
    exact mem_map.mpr ⟨w, F2.mem_support.mpr (fun t => a ((congrFun (undo hr x) w).trans t)), rfl⟩
  exact (a (Function.extend_apply' _ _ _ e)).elim

theorem packed (h : Time.History m T) :
    crop hr (pack h) = pack (shorten hr h) := by
  funext v
  rcases v with (⟨i, q⟩|⟨i, c⟩)|q <;> rfl

end Short

end LatticeSurgery.Seam.Parallel.Merged.Deadline
