/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.BB144.Data

/-!
# The search for the `[[144, 12, 12]]` bivariate bicycle code: chunk 34

The kernel runs the search `SyndromeSearch.searchG` from chunks of the states at the leaves of the
splittings in `FTQCLean.Stabilizer.BB144.Data`, about 240000 nodes.
-/

namespace BB144

set_option maxHeartbeats 0 in
-- The kernel runs the search from a chunk of the states.
theorem chunk0_200 : ∀ x ∈ (frontier0.drop 1411).take (1415 - 1411),
    SyndromeSearch.searchG 3 synMask bad (searchList.drop x.1) x.2.1 x.2.2 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
-- The kernel runs the search from a chunk of the states.
theorem chunk0_201 : ∀ x ∈ (frontier0.drop 1415).take (1421 - 1415),
    SyndromeSearch.searchG 3 synMask bad (searchList.drop x.1) x.2.1 x.2.2 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
-- The kernel runs the search from a chunk of the states.
theorem chunk0_202 : ∀ x ∈ (frontier0.drop 1421).take (1427 - 1421),
    SyndromeSearch.searchG 3 synMask bad (searchList.drop x.1) x.2.1 x.2.2 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
-- The kernel runs the search from a chunk of the states.
theorem chunk0_203 : ∀ x ∈ (frontier0.drop 1427).take (1436 - 1427),
    SyndromeSearch.searchG 3 synMask bad (searchList.drop x.1) x.2.1 x.2.2 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
-- The kernel runs the search from a chunk of the states.
theorem chunk0_204 : ∀ x ∈ (frontier0.drop 1436).take (1442 - 1436),
    SyndromeSearch.searchG 3 synMask bad (searchList.drop x.1) x.2.1 x.2.2 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
-- The kernel runs the search from a chunk of the states.
theorem chunk0_205 : ∀ x ∈ (frontier0.drop 1442).take (1452 - 1442),
    SyndromeSearch.searchG 3 synMask bad (searchList.drop x.1) x.2.1 x.2.2 = true := by
  decide +kernel

end BB144
