/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Trellis.BandDecoder.Crop

/-!
# Exact checks and logical signature after restriction

The short problem has precisely the detector rows visible at the
first solve. It also has the complete parity signature. This uses
the truncated history identity on the actual seam matrices.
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

def trim (y : Time.Detector.Point m T → F2) : Time.Detector.Point m r → F2 :=
  fun j => y (index hr j.1, j.2)

theorem initial (o : Time.Tape m T) :
    trim hr (differences o) = differences (take hr o) := by
  funext ⟨i, c⟩
  cases i using Fin.cases with
  | zero =>
    simp only [trim, differences, show index hr 0 = 0 from rfl, Fin.cases_zero]
    rfl
  | succ j =>
    simp only [trim, differences, show index hr j.succ = (j.castLE hr).succ from rfl,
      Fin.cases_succ]
    rfl

theorem checks_eq (x : Time.Detector.Slot m T → F2) :
    trim hr (H m T *ᵥ x) = H m r *ᵥ crop hr x := by
  let h := Time.Detector.history x
  have a : pack h = x := Time.Detector.pack_history x
  rw [← a, packed, ← Time.Detector.differences_tape h 0, initial, front,
    Time.Detector.differences_tape]

theorem parity_eq (x : Time.Detector.Slot m T → F2) :
    (L m T *ᵥ x) () = (L m r *ᵥ crop hr x) () := by
  let h := Time.Detector.history x
  have a : pack h = x := Time.Detector.pack_history x
  rw [← a, packed, Time.Detector.logical_signature, Time.Detector.logical_signature]
  rfl

theorem fits_iff (x : Time.Detector.Slot m T → F2) (y : Time.Detector.Point m T → F2) :
    (band m T).Fits (r + 1) y x ↔ H m r *ᵥ crop hr x = trim hr y := by
  rw [← checks_eq]
  constructor
  · intro h
    exact funext fun j => h (index hr j.1, j.2) j.1.isLt
  rintro h ⟨i,c⟩ hi
  exact congrFun h (⟨i.val, hi⟩, c)

end Short

end LatticeSurgery.Seam.Parallel.Merged.Deadline
