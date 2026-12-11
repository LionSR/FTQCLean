/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.BB90.Data

/-!
# The search for the `[[90, 8, 10]]` bivariate bicycle code: chunk 4

The kernel runs the search `SyndromeSearch.searchG` from chunks of the states at the leaves of the
splittings in `FTQCLean.Stabilizer.BB90.Data`, about 298000 nodes.
-/

namespace BB90

set_option maxHeartbeats 0 in
-- The kernel runs the search from a chunk of the states.
theorem chunk0_61 : ∀ x ∈ (frontier0.drop 391).take (399 - 391),
    SyndromeSearch.searchG 3 synMask bad (searchList.drop x.1) x.2.1 x.2.2 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
-- The kernel runs the search from a chunk of the states.
theorem chunk0_62 : ∀ x ∈ (frontier0.drop 399).take (409 - 399),
    SyndromeSearch.searchG 3 synMask bad (searchList.drop x.1) x.2.1 x.2.2 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
-- The kernel runs the search from a chunk of the states.
theorem chunk0_63 : ∀ x ∈ (frontier0.drop 409).take (417 - 409),
    SyndromeSearch.searchG 3 synMask bad (searchList.drop x.1) x.2.1 x.2.2 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
-- The kernel runs the search from a chunk of the states.
theorem chunk0_64 : ∀ x ∈ (frontier0.drop 417).take (426 - 417),
    SyndromeSearch.searchG 3 synMask bad (searchList.drop x.1) x.2.1 x.2.2 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
-- The kernel runs the search from a chunk of the states.
theorem chunk0_65 : ∀ x ∈ (frontier0.drop 426).take (432 - 426),
    SyndromeSearch.searchG 3 synMask bad (searchList.drop x.1) x.2.1 x.2.2 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
-- The kernel runs the search from a chunk of the states.
theorem chunk0_66 : ∀ x ∈ (frontier0.drop 432).take (442 - 432),
    SyndromeSearch.searchG 3 synMask bad (searchList.drop x.1) x.2.1 x.2.2 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
-- The kernel runs the search from a chunk of the states.
theorem chunk0_67 : ∀ x ∈ (frontier0.drop 442).take (454 - 442),
    SyndromeSearch.searchG 3 synMask bad (searchList.drop x.1) x.2.1 x.2.2 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
-- The kernel runs the search from a chunk of the states.
theorem chunk0_68 : ∀ x ∈ (frontier0.drop 454).take (461 - 454),
    SyndromeSearch.searchG 3 synMask bad (searchList.drop x.1) x.2.1 x.2.2 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
-- The kernel runs the search from a chunk of the states.
theorem chunk0_69 : ∀ x ∈ (frontier0.drop 461).take (464 - 461),
    SyndromeSearch.searchG 3 synMask bad (searchList.drop x.1) x.2.1 x.2.2 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
-- The kernel runs the search from a chunk of the states.
theorem chunk0_70 : ∀ x ∈ (frontier0.drop 464).take (470 - 464),
    SyndromeSearch.searchG 3 synMask bad (searchList.drop x.1) x.2.1 x.2.2 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
-- The kernel runs the search from a chunk of the states.
theorem chunk0_71 : ∀ x ∈ (frontier0.drop 470).take (475 - 470),
    SyndromeSearch.searchG 3 synMask bad (searchList.drop x.1) x.2.1 x.2.2 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
-- The kernel runs the search from a chunk of the states.
theorem chunk0_72 : ∀ x ∈ (frontier0.drop 475).take (481 - 475),
    SyndromeSearch.searchG 3 synMask bad (searchList.drop x.1) x.2.1 x.2.2 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
-- The kernel runs the search from a chunk of the states.
theorem chunk0_73 : ∀ x ∈ (frontier0.drop 481).take (489 - 481),
    SyndromeSearch.searchG 3 synMask bad (searchList.drop x.1) x.2.1 x.2.2 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
-- The kernel runs the search from a chunk of the states.
theorem chunk0_74 : ∀ x ∈ (frontier0.drop 489).take (495 - 489),
    SyndromeSearch.searchG 3 synMask bad (searchList.drop x.1) x.2.1 x.2.2 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
-- The kernel runs the search from a chunk of the states.
theorem chunk0_75 : ∀ x ∈ (frontier0.drop 495).take (500 - 495),
    SyndromeSearch.searchG 3 synMask bad (searchList.drop x.1) x.2.1 x.2.2 = true := by
  decide +kernel

end BB90
