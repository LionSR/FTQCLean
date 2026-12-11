/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.BB126.Data

/-!
# The search for the `[[126, 12, 10]]` coprime bivariate bicycle code: chunk 180

The kernel runs the search `SyndromeSearch.searchG` from chunks of the states at the leaves of the
splittings in `FTQCLean.Stabilizer.BB126.Data`, about 228000 nodes.
-/

namespace BB126

set_option maxHeartbeats 0 in
-- The kernel runs the search from a chunk of the states.
theorem chunk1_76 : ∀ x ∈ (frontier1.drop 304).take (310 - 304),
    SyndromeSearch.searchG 3 synMask bad (searchList.drop x.1) x.2.1 x.2.2 = true := by
  decide +kernel

end BB126
