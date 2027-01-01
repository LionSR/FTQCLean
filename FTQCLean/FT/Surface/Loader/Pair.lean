/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Loader.Content
import FTQCLean.FT.Surface.Loader.SameHistory
import FTQCLean.FT.Surface.Loader.Omitted
import FTQCLean.FT.Surface.Loader.Stationary
import FTQCLean.FT.Surface.Rolling.Lookahead.Mandatory

/-!
# Two physical histories with the same transient report faults

In the first draw the mandatory faults occur and the rolling
fit crosses the square. In the second they are all absent.
The phase masks agree even when their weight is large.
-/

open Finset Matrix SurfaceComputation
open SurfaceGrowth

namespace LatticeSurgery.Seam.Parallel.Initialization.Rolling.Row

open SurfaceComputation.Window FrameDem

open Wiring

variable {m b n : ℕ} (S : Finset (Site m))

theorem first_content (size : n + 2 * (b + 2) = m + 1) (h : Cross S b n) :
    Content (square m) b (draw S b n) (xL m m) := by
  intro s r hs
  have e : r = word b n (reported (square m) S) :=
    observed (square m) (plan m b n) S h.1 hs
  have a : final ((square m).R.xHistory (draw S b n)) = path m b 0 + tail m b n :=
    Wiring.output (square m) (plan m b n) S h.1
  rw [e,a]
  exact displaced size h.2

theorem second_content (size : n + 2 * (b + 2) = m + 1) :
    Content (square m) b (draw (S \ pins m b n) b n) 0 := by
  intro s r hs
  have e : r = plain b n (reported (square m) S) :=
    plain_record (square m) (plan m b n) S hs
  have a : final ((square m).R.xHistory (draw (S \ pins m b n) b n)) = 0 :=
    final_clear (square m) (plan m b n) S
  rw [e,a,add_zero,stationary size]

theorem same_phase (b n : ℕ) :
    phaseMask (square m) b (draw (S \ pins m b n) b n) =
      phaseMask (square m) b (draw S b n) :=
  congrArg (remainder (square m).z b) (same_z (square m) (plan m b n) S)

end LatticeSurgery.Seam.Parallel.Initialization.Rolling.Row
