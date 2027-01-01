/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Trellis.BandDecoder.Law

/-!
# Changing the input complements the band answer

Label exchange toggles the same seam coordinate at every time.
All detector differences are identical even for a single slice.
Only the initial parity changes. The argument applies to every
raw record, including records of weight zero.
-/

open Finset Matrix ZFrame SurfaceComputation
open LatticeSurgery.Seam.Persistent (shift)
open Toric.Extraction (sign_add)

namespace LatticeSurgery.Seam.Parallel.Merged.Deadline

open Memory.Extraction
open Noise (DataBits basis)

variable {m T : ℕ}

namespace Short

open Time.Detector (differences)

theorem exchange_stream (o : Reports m T) (i : Fin (T + 1)) :
    stream (twin 0 T 0 o) i = stream o i + unitRow 0 := by
  change (relabel 0 0 o i).1 = _
  simp [relabel, late, stream]

theorem unchanged (o : Reports m T) :
    differences (stream (twin 0 T 0 o)) = differences (stream o) := by
  funext ⟨i,c⟩
  cases i using Fin.cases with
  | zero =>
    cases c <;> simp [differences, exchange_stream, unitRow, atRow, Pi.single_apply]
  | succ j =>
    simp only [differences, Fin.cases_succ, exchange_stream, Pi.add_apply]
    rw [add_add_add_comm, CharTwo.add_self_eq_zero, add_zero]

theorem toggles (r : ℕ) (o : Reports m T) :
    decideBit r (twin 0 T 0 o) = decideBit r o + 1 := by
  let u (v : Reports m T) :=
    (Time.Detector.L m T *ᵥ (band m T).decode r (differences (stream v))) ()
  have e : u (twin 0 T 0 o) = u o := by unfold u; rw [unchanged]
  change Time.bit (stream (twin 0 T 0 o) 0 ∘ Sum.inr) + u (twin 0 T 0 o) =
    Time.bit (stream o 0 ∘ Sum.inr) + u o + 1
  rw [exchange_stream, e, add_right_comm _ (u o)]
  simp [Time.bit, unitRow, atRow, Pi.single_apply, sum_add_distrib]

end Short

end LatticeSurgery.Seam.Parallel.Merged.Deadline
