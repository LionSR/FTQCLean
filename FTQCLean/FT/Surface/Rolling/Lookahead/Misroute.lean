/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Rolling.Lookahead.Course

/-!
# Final recovery leaves a logical X with zero syndrome

This identifies the actual output of the older bounded buffer.
The last data errors close the path made by the accumulated
corrections. A noiseless syndrome check at the output therefore
cannot detect the logical error.
-/

open Finset Matrix SurfaceComputation
open SurfaceGrowth

namespace LatticeSurgery.Seam.Parallel.Initialization.Rolling.Row

open SurfaceComputation.Window FrameDem

variable {m b n : ℕ}

def tail (m b n : ℕ) := right m (b + 2 + n)

theorem displaced {f : Hit m} (size : n + 2 * (b + 2) = m + 1)
    (hits : Full m b n f) :
    (square m).x.state true
      ((square m).x.buffered true b (word b n f) + (path m b 0 + tail m b n)) =
        (square m).x.state true (xL m m) := by
  have e : (square m).x.buffered true b (word b n f) =
      final (emitted (square m).x.H (word b n f) b) := by
    rw [Checks.buffered_eq]
    simp only [Checks.gauge, ↓reduceIte, add_zero]
    rfl
  have a : path m b n + tail m b n = xL m m := by
    rw [tail, right, path, add_left_comm, F2.vec_add_self, add_zero]
  rw [e, ← add_assoc, add_comm _ (path m b 0), map_add, travel size hits, ← map_add, a]

end LatticeSurgery.Seam.Parallel.Initialization.Rolling.Row
