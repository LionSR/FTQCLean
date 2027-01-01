/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.GroupAlgebra.BivariateBicycle.Data144

/-!
# The search for the `[[144, 12, 12]]` bivariate bicycle code: chunk 0

The open nodes `0` to `32` of `BB144.frontier` (57991 nodes of the search),
in parts of a few thousand nodes: the kernel checks a small part faster.
-/

namespace BB144

/-- The open nodes `0` to `0` (3628 nodes). -/
theorem search0 : ∀ x ∈ (frontier.drop 0).take (1 - 0),
    ClusterSearch.grow col nbr (2 ^ 72 - 1) 3 x.1 x.2.1 x.2.2 = true := by
  decide +kernel

/-- The open nodes `1` to `3` (4766 nodes). -/
theorem search1 : ∀ x ∈ (frontier.drop 1).take (4 - 1),
    ClusterSearch.grow col nbr (2 ^ 72 - 1) 3 x.1 x.2.1 x.2.2 = true := by
  decide +kernel

/-- The open nodes `4` to `4` (3319 nodes). -/
theorem search2 : ∀ x ∈ (frontier.drop 4).take (5 - 4),
    ClusterSearch.grow col nbr (2 ^ 72 - 1) 3 x.1 x.2.1 x.2.2 = true := by
  decide +kernel

/-- The open nodes `5` to `5` (3679 nodes). -/
theorem search3 : ∀ x ∈ (frontier.drop 5).take (6 - 5),
    ClusterSearch.grow col nbr (2 ^ 72 - 1) 3 x.1 x.2.1 x.2.2 = true := by
  decide +kernel

/-- The open nodes `6` to `8` (4569 nodes). -/
theorem search4 : ∀ x ∈ (frontier.drop 6).take (9 - 6),
    ClusterSearch.grow col nbr (2 ^ 72 - 1) 3 x.1 x.2.1 x.2.2 = true := by
  decide +kernel

/-- The open nodes `9` to `11` (4362 nodes). -/
theorem search5 : ∀ x ∈ (frontier.drop 9).take (12 - 9),
    ClusterSearch.grow col nbr (2 ^ 72 - 1) 3 x.1 x.2.1 x.2.2 = true := by
  decide +kernel

/-- The open nodes `12` to `14` (4372 nodes). -/
theorem search6 : ∀ x ∈ (frontier.drop 12).take (15 - 12),
    ClusterSearch.grow col nbr (2 ^ 72 - 1) 3 x.1 x.2.1 x.2.2 = true := by
  decide +kernel

/-- The open nodes `15` to `17` (4634 nodes). -/
theorem search7 : ∀ x ∈ (frontier.drop 15).take (18 - 15),
    ClusterSearch.grow col nbr (2 ^ 72 - 1) 3 x.1 x.2.1 x.2.2 = true := by
  decide +kernel

/-- The open nodes `18` to `20` (4566 nodes). -/
theorem search8 : ∀ x ∈ (frontier.drop 18).take (21 - 18),
    ClusterSearch.grow col nbr (2 ^ 72 - 1) 3 x.1 x.2.1 x.2.2 = true := by
  decide +kernel

/-- The open nodes `21` to `23` (4868 nodes). -/
theorem search9 : ∀ x ∈ (frontier.drop 21).take (24 - 21),
    ClusterSearch.grow col nbr (2 ^ 72 - 1) 3 x.1 x.2.1 x.2.2 = true := by
  decide +kernel

/-- The open nodes `24` to `24` (2096 nodes). -/
theorem search10 : ∀ x ∈ (frontier.drop 24).take (25 - 24),
    ClusterSearch.grow col nbr (2 ^ 72 - 1) 3 x.1 x.2.1 x.2.2 = true := by
  decide +kernel

/-- The open nodes `25` to `26` (4543 nodes). -/
theorem search11 : ∀ x ∈ (frontier.drop 25).take (27 - 25),
    ClusterSearch.grow col nbr (2 ^ 72 - 1) 3 x.1 x.2.1 x.2.2 = true := by
  decide +kernel

/-- The open nodes `27` to `29` (4261 nodes). -/
theorem search12 : ∀ x ∈ (frontier.drop 27).take (30 - 27),
    ClusterSearch.grow col nbr (2 ^ 72 - 1) 3 x.1 x.2.1 x.2.2 = true := by
  decide +kernel

/-- The open nodes `30` to `32` (4328 nodes). -/
theorem search13 : ∀ x ∈ (frontier.drop 30).take (33 - 30),
    ClusterSearch.grow col nbr (2 ^ 72 - 1) 3 x.1 x.2.1 x.2.2 = true := by
  decide +kernel

end BB144
