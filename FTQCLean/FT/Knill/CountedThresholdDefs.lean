/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Basic.Real.Basic

/-!
# Definitions of the counted threshold of Knill's `C4/C6` scheme

The two numbers that the statement of `KnillConcat.Top.knill_scheme_threshold_counted` uses,
kept apart from the proofs in `FTQCLean.FT.Knill.CountedThreshold` so that a reader can check the
statement in `comparator/FTQCComparator/KnillCountedThreshold/Challenge.lean` against this file
(and the model of `FTQCLean.FT.Knill.Universal`) alone.

## Main definitions

* `KnillConcat.Top.θK`: the threshold parameter of counts `c`, `d`, `r`.
* `KnillConcat.Top.DK`: the scale of the failure bound.
-/

namespace KnillConcat

namespace Top

/-- **The threshold parameter of counts `c`, `d`, `r`**:
`θ = (1 + 3 A) (3 A ^ 2 + d) (4 r + d r ^ 2)`, `A = 1 + c`. -/
noncomputable def θK (c d r : ℝ) : ℝ :=
  (1 + 3 * (1 + c)) * (3 * (1 + c) ^ 2 + d) * (4 * r + d * r ^ 2)

/-- **The scale of the failure bound**: `D = (1 + 3 A) (3 A ^ 2 + d)`. -/
noncomputable def DK (c d : ℝ) : ℝ := (1 + 3 * (1 + c)) * (3 * (1 + c) ^ 2 + d)

end Top

end KnillConcat
