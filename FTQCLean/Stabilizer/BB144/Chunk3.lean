/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.BB144.Data

/-!
# The search for the `[[144, 12, 12]]` bivariate bicycle code: chunk 3

The kernel runs the search `SyndromeSearch.searchG` from chunks of the states at the leaves of the
splittings in `FTQCLean.Stabilizer.BB144.Data`, about 240000 nodes.
-/

namespace BB144

set_option maxHeartbeats 0 in
-- The kernel runs the search from a chunk of the states.
theorem chunk0_18 : ∀ x ∈ (frontier0.drop 161).take (192 - 161),
    SyndromeSearch.searchG 3 synMask bad (searchList.drop x.1) x.2.1 x.2.2 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
-- The kernel runs the search from a chunk of the states.
theorem chunk0_19 : ∀ x ∈ (frontier0.drop 192).take (206 - 192),
    SyndromeSearch.searchG 3 synMask bad (searchList.drop x.1) x.2.1 x.2.2 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
-- The kernel runs the search from a chunk of the states.
theorem chunk0_20 : ∀ x ∈ (frontier0.drop 206).take (218 - 206),
    SyndromeSearch.searchG 3 synMask bad (searchList.drop x.1) x.2.1 x.2.2 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
-- The kernel runs the search from a chunk of the states.
theorem chunk0_21 : ∀ x ∈ (frontier0.drop 218).take (224 - 218),
    SyndromeSearch.searchG 3 synMask bad (searchList.drop x.1) x.2.1 x.2.2 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
-- The kernel runs the search from a chunk of the states.
theorem chunk0_22 : ∀ x ∈ (frontier0.drop 224).take (228 - 224),
    SyndromeSearch.searchG 3 synMask bad (searchList.drop x.1) x.2.1 x.2.2 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
-- The kernel runs the search from a chunk of the states.
theorem chunk0_23 : ∀ x ∈ (frontier0.drop 228).take (239 - 228),
    SyndromeSearch.searchG 3 synMask bad (searchList.drop x.1) x.2.1 x.2.2 = true := by
  decide +kernel

end BB144
