/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.BB108.Data

/-!
# The search for the `[[108, 8, 10]]` bivariate bicycle code: chunk 0

The kernel runs the search `SyndromeSearch.searchG` from chunks of the states at the leaves of the
splittings in `FTQCLean.Stabilizer.BB108.Data`, about 240000 nodes.
-/

namespace BB108

set_option maxHeartbeats 0 in
-- The kernel runs the search from a chunk of the states.
theorem chunk0_0 : ∀ x ∈ (frontier0.drop 0).take (8 - 0),
    SyndromeSearch.searchG 3 synMask bad (searchList.drop x.1) x.2.1 x.2.2 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
-- The kernel runs the search from a chunk of the states.
theorem chunk0_1 : ∀ x ∈ (frontier0.drop 8).take (14 - 8),
    SyndromeSearch.searchG 3 synMask bad (searchList.drop x.1) x.2.1 x.2.2 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
-- The kernel runs the search from a chunk of the states.
theorem chunk0_2 : ∀ x ∈ (frontier0.drop 14).take (17 - 14),
    SyndromeSearch.searchG 3 synMask bad (searchList.drop x.1) x.2.1 x.2.2 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
-- The kernel runs the search from a chunk of the states.
theorem chunk0_3 : ∀ x ∈ (frontier0.drop 17).take (20 - 17),
    SyndromeSearch.searchG 3 synMask bad (searchList.drop x.1) x.2.1 x.2.2 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
-- The kernel runs the search from a chunk of the states.
theorem chunk0_4 : ∀ x ∈ (frontier0.drop 20).take (31 - 20),
    SyndromeSearch.searchG 3 synMask bad (searchList.drop x.1) x.2.1 x.2.2 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
-- The kernel runs the search from a chunk of the states.
theorem chunk0_5 : ∀ x ∈ (frontier0.drop 31).take (35 - 31),
    SyndromeSearch.searchG 3 synMask bad (searchList.drop x.1) x.2.1 x.2.2 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
-- The kernel runs the search from a chunk of the states.
theorem chunk0_6 : ∀ x ∈ (frontier0.drop 35).take (41 - 35),
    SyndromeSearch.searchG 3 synMask bad (searchList.drop x.1) x.2.1 x.2.2 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
-- The kernel runs the search from a chunk of the states.
theorem chunk0_7 : ∀ x ∈ (frontier0.drop 41).take (45 - 41),
    SyndromeSearch.searchG 3 synMask bad (searchList.drop x.1) x.2.1 x.2.2 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
-- The kernel runs the search from a chunk of the states.
theorem chunk0_8 : ∀ x ∈ (frontier0.drop 45).take (53 - 45),
    SyndromeSearch.searchG 3 synMask bad (searchList.drop x.1) x.2.1 x.2.2 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
-- The kernel runs the search from a chunk of the states.
theorem chunk0_9 : ∀ x ∈ (frontier0.drop 53).take (57 - 53),
    SyndromeSearch.searchG 3 synMask bad (searchList.drop x.1) x.2.1 x.2.2 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
-- The kernel runs the search from a chunk of the states.
theorem chunk0_10 : ∀ x ∈ (frontier0.drop 57).take (65 - 57),
    SyndromeSearch.searchG 3 synMask bad (searchList.drop x.1) x.2.1 x.2.2 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
-- The kernel runs the search from a chunk of the states.
theorem chunk0_11 : ∀ x ∈ (frontier0.drop 65).take (73 - 65),
    SyndromeSearch.searchG 3 synMask bad (searchList.drop x.1) x.2.1 x.2.2 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
-- The kernel runs the search from a chunk of the states.
theorem chunk0_12 : ∀ x ∈ (frontier0.drop 73).take (76 - 73),
    SyndromeSearch.searchG 3 synMask bad (searchList.drop x.1) x.2.1 x.2.2 = true := by
  decide +kernel

end BB108
