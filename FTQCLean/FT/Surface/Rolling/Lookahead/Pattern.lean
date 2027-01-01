/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Rolling.Lookahead.Misroute
import FTQCLean.FT.Surface.Rolling.Decoder.History
import FTQCLean.FT.Surface.Rolling.Decoder.Branches

/-!
# A fixed mark assignment on the native preparation circuit

On the specified event, every unnormalized branch has the
logical X support, up to an unrestricted Z mask. This includes
the actual projection tape and the final physical correction
faults. There is no conditioning on the private tape.
-/

open Finset Matrix SurfaceComputation
open HGP.OpenPatch (Qubit)
open SurfaceGrowth

namespace LatticeSurgery.Seam.Parallel.Initialization.Rolling.Row

open SurfaceComputation.Window FrameDem

variable {m b n : ℕ}

abbrev Site (m : ℕ) := (square m).Location

noncomputable def plan (m b n : ℕ) : Wiring.PatternOf (Qubit m m) (RZ m m) where
  entry := path m b 0
  exit := tail m b n
  spot := Selected b (m + 1) n (target m b)

variable (S : Finset (Site m))

noncomputable def draw (b n : ℕ) := Wiring.physical (square m) (plan m b n) S

def Cross (b n : ℕ) : Prop :=
  Wiring.Ends (square m) (plan m b n) S ∧ Full m b n (Wiring.reported (square m) S)

theorem native (size : n + 2 * (b + 2) = m + 1) (h : Cross S b n)
    (r : Tape (Qubit m m) (RX m m) (RZ m m)) :
    ∃ (z : Qubit m m → F2) (c : ℂ), (square m).vector false b (draw S b n) r =
      c • (Bell.pa (xL m m,z) *ᵥ (square m).goal false) := by
  refine one_component (square m) b (draw S b n) r (xL m m) ?_
  intro s hs
  have e : (fun i => (r i).1) = word b n (Wiring.reported (square m) S) :=
    Wiring.observed (square m) (plan m b n) S h.1 (r := fun i => (r i).1) hs
  have a : final ((square m).R.xHistory (draw S b n)) = path m b 0 + tail m b n :=
    Wiring.output (square m) (plan m b n) S h.1
  rw [e, a]
  exact displaced size h.2

end LatticeSurgery.Seam.Parallel.Initialization.Rolling.Row
