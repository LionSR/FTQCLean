/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.FowlerCircuit.SmallOperatingPoints
import FTQCLean.FT.Surface.FowlerCircuit.SubdivisionSize

/-!
# Output laws using smaller matching graphs

These finite-size bounds strengthen the previous unit-weight results
for the reset circuits. The small integer decoders also exceed the
earlier large-integer cutoffs. See `SubdivisionSize` for the graph
cardinality comparisons.
-/

open ComposableFT

namespace FowlerCircuit

variable {b : CheckBasis} {m T : ℕ} {p : ℝ}

/-- **Ordinary blossom**, eight steps, common error probability at
most `0.0009` (previously `5/11616`). -/
theorem unit_eightStep_tvDist_firstPassage (hp : 0 ≤ p) (hP : p ≤ 9 / 10000) (hm : 1 ≤ m) :
    tvDist (memoryLaw p p (blossomDecoder b m T)) (pointDistOn (some 0)) ≤
      10 * (T + 2) * (m + 1) / (11 / 10) ^ (m + 1) := by
  simpa using unit_firstPassage (T := T) (unit_eightStep_rate b) hp hp
    (by simpa using hP) (by simpa using hP) hm

/-- **Ordinary blossom**, six steps, common error probability at
most `0.00124` (previously `15/25168`). -/
theorem unit_sixStep_tvDist_firstPassage (hp : 0 ≤ p) (hP : p ≤ 124 / 100000) (hm : 1 ≤ m) :
    tvDist (memoryLaw p 0 (blossomDecoder b m T)) (pointDistOn (some 0)) ≤
      10 * (T + 2) * (m + 1) / (109 / 100) ^ (m + 1) := by
  simpa using unit_firstPassage (T := T) (unit_sixStep_rate b) hp le_rfl
    (by simpa using hP) (by norm_num) hm

/-- **Costs 3 and 4**, eight steps. The cost comparison is
`smaller_eightStep`. -/
theorem short_eightStep_tvDist (hp : 0 ≤ p) (hP : p ≤ 1068 / 1000000) (hm : 1 ≤ m) :
    tvDist (memoryLaw p p (shortBlossomDecoder b m T)) (pointDistOn (some 0)) ≤
      10 * (T + 2) * (m + 1) / (103 / 100) ^ (m + 1) := by
  simpa using short_firstPassage (T := T) (short_eightStep_rate b) hp hp
    (by simpa using hP) (by simpa using hP) hm

/-- **Costs 3 and 4**, six steps. The cost comparison is
`smaller_sixStep`. -/
theorem short_sixStep_tvDist (hp : 0 ≤ p) (hP : p ≤ 137 / 100000) (hm : 1 ≤ m) :
    tvDist (memoryLaw p 0 (shortBlossomDecoder b m T)) (pointDistOn (some 0)) ≤
      10 * (T + 2) * (m + 1) / (103 / 100) ^ (m + 1) := by
  simpa using short_firstPassage (T := T) (short_sixStep_rate b) hp le_rfl
    (by simpa using hP) (by norm_num) hm

/-- **Ion-trap model with costs 4 and 5.** This decoder allows a
higher gate rate than the old region decoder at the ion-trap point
and uses at most one twelfth of the subdivided edges at the same
distance and duration (`smaller_region`). -/
theorem short_ionTrap_tvDist (hp : 0 ≤ p) (hP : p ≤ 229 / 100000) (hm : 1 ≤ m) :
    tvDist (repeatedLaw ⟨p,p / 1000,p / 100,0,p / 100⟩ ∅
        (repeatedShortBlossomDecoder b m T)) (pointDistOn (some 0)) ≤
      10 * (T + 2) * (m + 1) / (21 / 20) ^ (m + 1) := by
  let e : OpRates := ⟨p,p / 1000,p / 100,0,p / 100⟩
  have he : e.IsValid := by constructor <;> simp only [e] <;> linarith
  simpa using repeatedShort_firstPassage (T := T) (short_ionTrap_rate b) he
    (by constructor <;> (try simp only [e]) <;> push_cast <;> linarith) hm

end FowlerCircuit
