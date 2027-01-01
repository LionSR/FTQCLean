/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Rolling.Lookahead.Pattern
import FTQCLean.FT.Surface.Rolling.Lookahead.Read

/-!
# The actual logical bit on the traversing event

Sum the destructive measurement over every private preparation
record, with its original Born weight. The conclusion is for the
delivered classical bit after minimum-weight readout recovery.
-/

open Finset Matrix SurfaceComputation
open SurfaceGrowth

namespace LatticeSurgery.Seam.Parallel.Initialization.Rolling.Row

open SurfaceComputation.Window FrameDem

variable {m b n : ℕ} (S : Finset (Site m)) (e : PatchWord m)

noncomputable def output (b n : ℕ) (a : F2) :=
  ∑ r, Read.measure e ((square m).vector false b (draw S b n) r) a

theorem prob (b n : ℕ) : IsProbDist (output S e b n) := by
  constructor
  · exact fun _ => sum_nonneg fun _ _ => Read.nonneg _ _ _
  unfold output
  rw [sum_comm]
  simp_rw [Read.total, Patch.vector_weight]
  exact Patch.total _ false _

theorem wrong (size : n + 2 * (b + 2) = m + 1)
    (h : Cross S b n) (good : ¬ Readout.Fails e) (a : F2) :
    output S e b n a = if 1 = a then 1 else 0 := by
  have support (r) :
      Read.Class 1 ((square m).vector false b (draw S b n) r) := by
    obtain ⟨z,c,w⟩ := native S size h r
    rw [w]
    exact Read.flipped z c
  unfold output
  simp_rw [fun r => Read.sure e _ (support r) good a, Patch.vector_weight]
  by_cases eq : (1 : F2) = a
  · simp only [ite_eq_left eq]
    exact Patch.total _ false _
  simp [eq]

end LatticeSurgery.Seam.Parallel.Initialization.Rolling.Row
