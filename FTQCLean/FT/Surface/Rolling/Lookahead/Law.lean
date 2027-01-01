/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Rolling.Decoder.Average
import FTQCLean.FT.Surface.Rolling.Lookahead.Output
import FTQCLean.FT.Surface.Rolling.Lookahead.Chance

/-!
# A lower bound on the preparation's output statistical distance

The independent support covers every reserved preparation
occurrence. A second independent field of binary flips covers
each destructive data readout. There is no postselection.
The multiplication in this bound comes from independence of
the two disjoint physical fields, not from any conditional
assumption on an inherited syndrome.
-/

open Finset Matrix SurfaceComputation
open SurfaceGrowth

namespace LatticeSurgery.Seam.Parallel.Initialization.Rolling.Row

open SurfaceComputation.Window FrameDem

variable {m b : ℕ} {p : ℝ}

def stages (m b : ℕ) := m + 1 - 2 * (b + 2)

theorem size_of (wide : 2 * (b + 2) ≤ m + 1) :
    stages m b + 2 * (b + 2) = m + 1 := Nat.sub_add_cancel wide

noncomputable def after (b : ℕ) (p : ℝ) (S : Finset (Site m)) :=
  mix p (fun L : Finset (SurfaceQubit m) => output S (F2.indicator L) b (stages m b))

noncomputable def law (m b : ℕ) (p : ℝ) := mix p (after (m := m) b p)

theorem after_prob (hp : 0 ≤ p) (hu : p ≤ 1) (S : Finset (Site m)) :
    IsProbDist (after b p S) := mix_prob _ hp hu fun _ => prob _ _ _ _

theorem law_prob (hp : 0 ≤ p) (hu : p ≤ 1) (m b : ℕ) :
    IsProbDist (law m b p) := mix_prob _ hp hu (after_prob hp hu)

theorem given_crossing (hp : 0 ≤ p) (hu : p ≤ 1) (wide : 2 * (b + 2) ≤ m + 1)
    (S : Finset (Site m)) (h : Cross S b (stages m b)) :
    Read.reliability m p ≤ after b p S 1 := by
  rw [← mul_one (Read.reliability m p)]
  refine mix_le _ hp hu (fun L => (prob _ _ _ _).nonneg 1) Read.Pass ?_
  intro L good
  exact le_of_eq (by rw [wrong S _ (size_of wide) h good, ite_eq_left rfl])

theorem lower (hp : 0 ≤ p) (hu : p ≤ 1) (wide : 2 * (b + 2) ≤ m + 1) :
    crossing p b (m + 1) (stages m b) * Read.reliability m p ≤
      statDist (law m b p) (Read.ideal m) := by
  rw [bit_tv (law_prob hp hu m b), ← exact_chance p (size_of wide)]
  exact mix_le _ hp hu (fun S => (after_prob hp hu S).nonneg 1) _
    (given_crossing hp hu wide)

end LatticeSurgery.Seam.Parallel.Initialization.Rolling.Row
