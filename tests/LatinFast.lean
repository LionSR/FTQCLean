/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Readout.Latin.Price

/-!
# Cost at the absolute speed limit and between dyadic widths
-/

open PauliReadout

example : Direct 1048576 1048384 946176 7237440 19 :=
  (Latin.six_trade (by decide : 5 ≤ 5) (by decide : 6 ≤ 6)
    (by decide : 2 ^ 2 < 6) (by decide) (by decide)).plan

example : leastDepth 1048576 1048384 946176 = 19 :=
  (Latin.six_trade (by decide : 5 ≤ 5) (by decide : 6 ≤ 6)
    (by decide : 2 ^ 2 < 6) (by decide) (by decide)).at_width
      (StabCode.allowance_six (by decide)).le (by decide) (by decide)

example : Direct 16777216 16776832 15138816 115801728 22 :=
  (Latin.six_fast (by decide : 6 ≤ 6)).plan

example {A G T : ℕ} (h : Relaxed 16777216 16776832 A G T) : 22 ≤ T :=
  (Latin.six_fast (by decide : 6 ≤ 6)).earliest A G T h

example : leastDepth 16777216 16776832 15138816 = 22 :=
  (Latin.six_fast (by decide : 6 ≤ 6)).optimum 15138816 (by decide)

example {A G T : ℕ} (h : Direct 16777216 16776832 A G T) (ht : T ≤ 22) :
    14147853 ≤ A ∧ 110052555 ≤ G := by
  have hh := (Latin.six_fast (by decide : 6 ≤ 6)).lower A G T h ht
  change 301989888 ≤ 20 * A + 19032840 ∧ 2315255808 ≤ 20 * (G + 384) + 114197040 at hh
  omega

example : Direct 16777216 16776832 9830400 110493312 25 ∧
    leastDepth 16777216 16776832 9830400 = 25 := by
  have h := Latin.six_trade (by decide : 5 ≤ 6) (by decide : 6 ≤ 10)
    (by decide : 2 ^ 3 < 10) (by decide) (by decide)
  exact ⟨h.plan, h.at_width (StabCode.allowance_six (by decide)).le (by decide) (by decide)⟩
