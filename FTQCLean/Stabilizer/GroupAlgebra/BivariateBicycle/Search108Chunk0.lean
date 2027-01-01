/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.GroupAlgebra.BivariateBicycle.Data108

/-!
# The search for the `[[108, 8, 10]]` bivariate bicycle code: chunk 0

The open nodes `0` to `48` of `BB108.frontier` (40884 nodes of the search),
in parts of a few thousand nodes: the kernel checks a small part faster.
-/

namespace BB108

/-- The open nodes `0` to `4` (4415 nodes). -/
theorem search0 : ∀ x ∈ (frontier.drop 0).take (5 - 0),
    ClusterSearch.grow col nbr (2 ^ 54 - 1) 3 x.1 x.2.1 x.2.2 = true := by
  decide +kernel

/-- The open nodes `5` to `9` (4239 nodes). -/
theorem search1 : ∀ x ∈ (frontier.drop 5).take (10 - 5),
    ClusterSearch.grow col nbr (2 ^ 54 - 1) 3 x.1 x.2.1 x.2.2 = true := by
  decide +kernel

/-- The open nodes `10` to `15` (4901 nodes). -/
theorem search2 : ∀ x ∈ (frontier.drop 10).take (16 - 10),
    ClusterSearch.grow col nbr (2 ^ 54 - 1) 3 x.1 x.2.1 x.2.2 = true := by
  decide +kernel

/-- The open nodes `16` to `21` (4533 nodes). -/
theorem search3 : ∀ x ∈ (frontier.drop 16).take (22 - 16),
    ClusterSearch.grow col nbr (2 ^ 54 - 1) 3 x.1 x.2.1 x.2.2 = true := by
  decide +kernel

/-- The open nodes `22` to `27` (4855 nodes). -/
theorem search4 : ∀ x ∈ (frontier.drop 22).take (28 - 22),
    ClusterSearch.grow col nbr (2 ^ 54 - 1) 3 x.1 x.2.1 x.2.2 = true := by
  decide +kernel

/-- The open nodes `28` to `32` (4105 nodes). -/
theorem search5 : ∀ x ∈ (frontier.drop 28).take (33 - 28),
    ClusterSearch.grow col nbr (2 ^ 54 - 1) 3 x.1 x.2.1 x.2.2 = true := by
  decide +kernel

/-- The open nodes `33` to `37` (4446 nodes). -/
theorem search6 : ∀ x ∈ (frontier.drop 33).take (38 - 33),
    ClusterSearch.grow col nbr (2 ^ 54 - 1) 3 x.1 x.2.1 x.2.2 = true := by
  decide +kernel

/-- The open nodes `38` to `43` (4585 nodes). -/
theorem search7 : ∀ x ∈ (frontier.drop 38).take (44 - 38),
    ClusterSearch.grow col nbr (2 ^ 54 - 1) 3 x.1 x.2.1 x.2.2 = true := by
  decide +kernel

/-- The open nodes `44` to `48` (4805 nodes). -/
theorem search8 : ∀ x ∈ (frontier.drop 44).take (49 - 44),
    ClusterSearch.grow col nbr (2 ^ 54 - 1) 3 x.1 x.2.1 x.2.2 = true := by
  decide +kernel

end BB108
