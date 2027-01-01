/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Trellis.BandDecoder.Solve

/-!
# A certified decision for the original band decoder

The actual emitted slice fixes the logical signature. Every
short minimizer gives the correct bit on a safe shortened fault
history. Thus the implementation needs neither a second decoder
nor a test for a good history.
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

theorem cancels (h : Time.History m T)
    (ok : ¬ Frontier.AtRisk (shorten hr h)) :
    (L m T *ᵥ pack h) () + (L m T *ᵥ (band m T).decode r (H m T *ᵥ pack h)) () = 0 := by
  have opt := first_min hr (pack h)
  rw [checks_eq, packed] at opt
  obtain ⟨D, good, e⟩ := opt.realize
  let y := H m T *ᵥ pack h
  have a : L m r *ᵥ (pack (shorten hr h) + crop hr (first r y)) = 0 := by
    rw [← e]
    exact not_not.mp fun ne => ok ⟨D, good, ne⟩
  have q := congrFun a ()
  rw [Matrix.mulVec_add, Pi.add_apply, Pi.zero_apply] at q
  rw [same_signal, parity_eq hr, parity_eq hr, packed]
  exact q

theorem band_sign {f : Ledger m T} {b : F2} {o : Reports m T}
    (ok : ¬ Frontier.AtRisk (shorten hr (errors f))) (h : born f b o ≠ 0) :
    decideBit r o = b := by
  obtain ⟨s, e, rfl⟩ := signal h
  change Time.bit (stream o 0 ∘ Sum.inr) +
    (L m T *ᵥ (band m T).decode r (differences (stream o))) () = _
  rw [e, Time.Detector.first_parity, Time.Detector.differences_tape,
    add_assoc, cancels hr _ ok, add_zero]

end Short

end LatticeSurgery.Seam.Parallel.Merged.Deadline
