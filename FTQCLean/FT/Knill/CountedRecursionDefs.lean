/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Knill.FlaggedDecoding

/-!
# Definitions of the recursion with singleton Bell halves

The definition that the statement of `KnillConcat.kbS_ceiling` uses, kept apart from the proofs
in `FTQCLean.FT.Knill.CountedRecursion` so that a reader can check the statement in
`comparator/FTQCComparator/KnillCountedThreshold/Challenge.lean` against this file (and the rate
`KnillConcat.topE` of a top decoding in `FTQCLean.FT.Knill.FlaggedDecoding`) alone.

## Main definitions

* `KnillConcat.kbS`: the rates of the recursive scheme with singleton Bell halves.
-/

namespace KnillConcat

/-- **The rates of the recursive scheme with singleton Bell halves**: as `KnillConcat.kb`, but a
whole Bell pair of level `m + 1` is damaged at the rate `d X_m ^ 2` with `X_m = (kbS m).1` the
failure rate of **one** level-`m` gadget (two failed gadgets, one in each singleton half), not
`d ((1 + c) X_m) ^ 2`. -/
def kbS (c d r : ℝ) : ℕ → ℝ × ℝ
  | 0 => (r, r)
  | m + 1 =>
    ((topE m (if m = 0 then r else (1 + c) * (kbS c d r m).1)
        (if m = 0 then r else (1 + c) * (kbS c d r m).2)).1 + d * (kbS c d r m).1 ^ 2,
      (topE m (if m = 0 then r else (1 + c) * (kbS c d r m).1)
        (if m = 0 then r else (1 + c) * (kbS c d r m).2)).2 + d * (kbS c d r m).1 ^ 2)

end KnillConcat
