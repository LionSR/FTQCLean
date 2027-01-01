/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.GroupAlgebra.BivariateBicycle.Data90

/-!
# The search for the `[[90, 8, 10]]` bivariate bicycle code: chunk 0

The open nodes `0` to `48` of `BB90.frontier` (47138 nodes of the search),
in parts of a few thousand nodes: the kernel checks a small part faster.
-/

namespace BB90

/-- The open nodes `0` to `3` (4374 nodes). -/
theorem search0 : ∀ x ∈ (frontier.drop 0).take (4 - 0),
    ClusterSearch.grow col nbr (2 ^ 45 - 1) 3 x.1 x.2.1 x.2.2 = true := by
  decide +kernel

/-- The open nodes `4` to `7` (4192 nodes). -/
theorem search1 : ∀ x ∈ (frontier.drop 4).take (8 - 4),
    ClusterSearch.grow col nbr (2 ^ 45 - 1) 3 x.1 x.2.1 x.2.2 = true := by
  decide +kernel

/-- The open nodes `8` to `11` (4353 nodes). -/
theorem search2 : ∀ x ∈ (frontier.drop 8).take (12 - 8),
    ClusterSearch.grow col nbr (2 ^ 45 - 1) 3 x.1 x.2.1 x.2.2 = true := by
  decide +kernel

/-- The open nodes `12` to `16` (4949 nodes). -/
theorem search3 : ∀ x ∈ (frontier.drop 12).take (17 - 12),
    ClusterSearch.grow col nbr (2 ^ 45 - 1) 3 x.1 x.2.1 x.2.2 = true := by
  decide +kernel

/-- The open nodes `17` to `21` (4547 nodes). -/
theorem search4 : ∀ x ∈ (frontier.drop 17).take (22 - 17),
    ClusterSearch.grow col nbr (2 ^ 45 - 1) 3 x.1 x.2.1 x.2.2 = true := by
  decide +kernel

/-- The open nodes `22` to `26` (4464 nodes). -/
theorem search5 : ∀ x ∈ (frontier.drop 22).take (27 - 22),
    ClusterSearch.grow col nbr (2 ^ 45 - 1) 3 x.1 x.2.1 x.2.2 = true := by
  decide +kernel

/-- The open nodes `27` to `31` (4629 nodes). -/
theorem search6 : ∀ x ∈ (frontier.drop 27).take (32 - 27),
    ClusterSearch.grow col nbr (2 ^ 45 - 1) 3 x.1 x.2.1 x.2.2 = true := by
  decide +kernel

/-- The open nodes `32` to `35` (3416 nodes). -/
theorem search7 : ∀ x ∈ (frontier.drop 32).take (36 - 32),
    ClusterSearch.grow col nbr (2 ^ 45 - 1) 3 x.1 x.2.1 x.2.2 = true := by
  decide +kernel

/-- The open nodes `36` to `39` (4625 nodes). -/
theorem search8 : ∀ x ∈ (frontier.drop 36).take (40 - 36),
    ClusterSearch.grow col nbr (2 ^ 45 - 1) 3 x.1 x.2.1 x.2.2 = true := by
  decide +kernel

/-- The open nodes `40` to `45` (4972 nodes). -/
theorem search9 : ∀ x ∈ (frontier.drop 40).take (46 - 40),
    ClusterSearch.grow col nbr (2 ^ 45 - 1) 3 x.1 x.2.1 x.2.2 = true := by
  decide +kernel

/-- The open nodes `46` to `48` (2617 nodes). -/
theorem search10 : ∀ x ∈ (frontier.drop 46).take (49 - 46),
    ClusterSearch.grow col nbr (2 ^ 45 - 1) 3 x.1 x.2.1 x.2.2 = true := by
  decide +kernel

end BB90
