/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Trellis.BandDecoder.PrefixRows
import FTQCLean.FT.Surface.Window.Decoder.Logical

/-!
# The first band solve attains the short optimum

An arbitrary short solution can be padded with zeroes without
increasing its weight. Conversely, cropping the first candidate
gives a feasible short solution no heavier than the candidate.
There is no requirement on later decisions or on tie breaking.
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

noncomputable def first (r : ℕ) (y : Time.Detector.Point m T → F2) :=
  (band m T).candidate 0 r ((band m T).decode r y) y

theorem first_min (f : Time.Detector.Slot m T → F2) :
    Optimal (problem m r) (trim hr (H m T *ᵥ f)) (crop hr (first r (H m T *ᵥ f))) := by
  let y := H m T *ᵥ f
  have opt := (problem m T).isMinWeight_minWeightDecoder
  have ext : (band m T).Extendible 0 y ((band m T).decode r y) :=
    ⟨_, ⟨opt.1 f, opt.2 f⟩, fun _ h => (Nat.not_lt_zero _ h).elim⟩
  have best : (band m T).Best 0 (r + 1) y (first r y) := by
    simpa only [zero_add, first] using (band m T).advance ext r
  refine ⟨(fits_iff hr _ y).mp best.1, ?_⟩
  intro x hx
  have fit : (band m T).Fits (r + 1) y (expand hr x) :=
    (fits_iff hr _ y).mpr (by rw [undo]; exact hx)
  exact (crop_cost hr _).trans ((best.2 _ (fun _ h => (Nat.not_lt_zero _ h).elim) fit).trans
    (expand_cost hr x))

theorem same_signal (r : ℕ) (y : Time.Detector.Point m T → F2) :
    (L m T *ᵥ (band m T).decode r y) () = (L m T *ᵥ first r y) () := by
  apply sum_congr rfl
  intro v _
  by_cases hv : (band m T).time v < 1
  · rw [(band m T).agrees_candidate r 0 y v hv]
    rfl
  simp [later v hv]

end Short

end LatticeSurgery.Seam.Parallel.Merged.Deadline
