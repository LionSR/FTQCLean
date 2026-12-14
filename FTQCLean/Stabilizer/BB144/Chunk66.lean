/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.BB144.Data

/-!
# The search for the `[[144, 12, 12]]` bivariate bicycle code: chunk 66

The kernel runs the search `SyndromeSearch.searchG` from chunks of the states at the leaves of the
splittings in `FTQCLean.Stabilizer.BB144.Data`, about 236000 nodes.
-/

namespace BB144

set_option maxHeartbeats 0 in
-- The kernel runs the search from a chunk of the states.
theorem chunk1_159 : ∀ x ∈ (frontier1.drop 1122).take (1129 - 1122),
    SyndromeSearch.searchG 3 synMask bad (searchList.drop x.1) x.2.1 x.2.2 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
-- The kernel runs the search from a chunk of the states.
theorem chunk1_160 : ∀ x ∈ (frontier1.drop 1129).take (1133 - 1129),
    SyndromeSearch.searchG 3 synMask bad (searchList.drop x.1) x.2.1 x.2.2 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
-- The kernel runs the search from a chunk of the states.
theorem chunk1_161 : ∀ x ∈ (frontier1.drop 1133).take (1148 - 1133),
    SyndromeSearch.searchG 3 synMask bad (searchList.drop x.1) x.2.1 x.2.2 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
-- The kernel runs the search from a chunk of the states.
theorem chunk1_162 : ∀ x ∈ (frontier1.drop 1148).take (1154 - 1148),
    SyndromeSearch.searchG 3 synMask bad (searchList.drop x.1) x.2.1 x.2.2 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
-- The kernel runs the search from a chunk of the states.
theorem chunk1_163 : ∀ x ∈ (frontier1.drop 1154).take (1157 - 1154),
    SyndromeSearch.searchG 3 synMask bad (searchList.drop x.1) x.2.1 x.2.2 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
-- The kernel runs the search from a chunk of the states.
theorem chunk1_164 : ∀ x ∈ (frontier1.drop 1157).take (1162 - 1157),
    SyndromeSearch.searchG 3 synMask bad (searchList.drop x.1) x.2.1 x.2.2 = true := by
  decide +kernel

end BB144
