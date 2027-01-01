/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Readout.Latin.Powers

/-!
# A sharp 20-layer budget at 1,048,576 sites and a dyadic trade
-/

open PauliReadout

example : Direct 1048576 1048384 786432 7077696 20 :=
  (Latin.six_frontier (by decide : 3 ≤ 3) (by decide : 3 + 2 ≤ 5)).1

example : leastDepth 1048576 1048384 786432 = 20 :=
  (Latin.six_frontier (by decide : 3 ≤ 3) (by decide : 3 + 2 ≤ 5)).2.1

example {A G T : ℕ} (h : Direct 1048576 1048384 A G T) (ht : T ≤ 20) :
    700658 ≤ A ∧ 6391504 ≤ G := by
  have hh := (Latin.six_frontier (by decide : 3 ≤ 3) (by decide : 3 + 2 ≤ 5)).2.2.2 A G T h ht
  change 786432 ≤ A + 85774 ∧ 7077888 ≤ G + 192 + 600418 + 85774 at hh
  omega

example : leastDepth 16777216 16776832 12582912 = 23 ∧
    leastDepth 16777216 16776832 6291456 = 30 :=
  ⟨(Latin.six_frontier (by decide : 3 ≤ 3) (by decide : 3 + 2 ≤ 6)).2.1,
    (Latin.six_frontier (by decide : 3 ≤ 4) (by decide : 4 + 2 ≤ 6)).2.1⟩

example : Direct 16777216 16776832 12582912 113245824 23 ∧
    Direct 16777216 16776832 6291456 106954368 30 :=
  ⟨(Latin.six_frontier (by decide : 3 ≤ 3) (by decide : 3 + 2 ≤ 6)).1,
    (Latin.six_frontier (by decide : 3 ≤ 4) (by decide : 4 + 2 ≤ 6)).1⟩
