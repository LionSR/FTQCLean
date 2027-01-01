/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Counting.Peierls

/-!
# Definitions of complementary-gap postselection

The definitions that the statements of `Decoder.prob_gapAccepted_fail_le` and
`Decoder.prob_not_gapAccepts_le` use, kept apart from the proofs in
`FTQCLean.FT.Threshold.Postselection.PostselectionGap` so that a reader can check the statements in
`comparator/FTQCComparator/Postselection/Challenge.lean` against this file (and `DistProblem`,
`Decoder` in `FTQCLean.FT.Counting.Peierls`) alone.

## Main definitions

* `DistProblem.anchor`: the faults that flip some observable.
* `DistProblem.GapAccepts`: the complementary-gap test with margin `g`.
-/

open Finset Matrix

namespace DistProblem

variable {Con Obs ι : Type*} [Fintype Con] [Fintype Obs] [Fintype ι] [DecidableEq ι]
variable (P : DistProblem Con Obs ι)

/-- The faults that flip some observable. A logical cluster meets it, so the clusters of the
Peierls count can be rooted there: for the observable of one region (a partial gap), the bounds
do not depend on the size of the whole system. -/
noncomputable def anchor : Finset ι := by
  classical
  exact univ.filter fun i => ∃ o, P.L o i ≠ 0

/-- The decoder output `c` passes the complementary-gap test with margin `g`: every correction
with the same syndrome in another logical class is heavier by at least `g`. -/
def GapAccepts (g : ℕ) (c : ι → F2) : Prop :=
  ∀ c' : ι → F2, P.H *ᵥ c' = P.H *ᵥ c → P.L *ᵥ c' ≠ P.L *ᵥ c → hammingNorm c + g ≤ hammingNorm c'

end DistProblem
