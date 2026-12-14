/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.BB144.Data

/-!
# The search for the `[[144, 12, 12]]` bivariate bicycle code: chunk 14

The kernel runs the search `SyndromeSearch.searchG` from chunks of the states at the leaves of the
splittings in `FTQCLean.Stabilizer.BB144.Data`, about 221000 nodes.
-/

namespace BB144

set_option maxHeartbeats 0 in
-- The kernel runs the search from a chunk of the states.
theorem chunk0_82 : ∀ x ∈ (frontier0.drop 652).take (657 - 652),
    SyndromeSearch.searchG 3 synMask bad (searchList.drop x.1) x.2.1 x.2.2 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
-- The kernel runs the search from a chunk of the states.
theorem chunk0_83 : ∀ x ∈ (frontier0.drop 657).take (662 - 657),
    SyndromeSearch.searchG 3 synMask bad (searchList.drop x.1) x.2.1 x.2.2 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
-- The kernel runs the search from a chunk of the states.
theorem chunk0_84 : ∀ x ∈ (frontier0.drop 662).take (667 - 662),
    SyndromeSearch.searchG 3 synMask bad (searchList.drop x.1) x.2.1 x.2.2 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
-- The kernel runs the search from a chunk of the states.
theorem chunk0_85 : ∀ x ∈ (frontier0.drop 667).take (672 - 667),
    SyndromeSearch.searchG 3 synMask bad (searchList.drop x.1) x.2.1 x.2.2 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
-- The kernel runs the search from a chunk of the states.
theorem chunk0_86 : ∀ x ∈ (frontier0.drop 672).take (675 - 672),
    SyndromeSearch.searchG 3 synMask bad (searchList.drop x.1) x.2.1 x.2.2 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
-- The kernel runs the search from a chunk of the states.
theorem chunk0_87 : ∀ x ∈ (frontier0.drop 675).take (684 - 675),
    SyndromeSearch.searchG 3 synMask bad (searchList.drop x.1) x.2.1 x.2.2 = true := by
  decide +kernel

end BB144
