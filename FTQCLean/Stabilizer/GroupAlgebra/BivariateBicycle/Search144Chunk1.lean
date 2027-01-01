/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.GroupAlgebra.BivariateBicycle.Data144

/-!
# The search for the `[[144, 12, 12]]` bivariate bicycle code: chunk 1

The open nodes `33` to `64` of `BB144.frontier` (55815 nodes of the search),
in parts of a few thousand nodes: the kernel checks a small part faster.
-/

namespace BB144

/-- The open nodes `33` to `35` (4247 nodes). -/
theorem search14 : ∀ x ∈ (frontier.drop 33).take (36 - 33),
    ClusterSearch.grow col nbr (2 ^ 72 - 1) 3 x.1 x.2.1 x.2.2 = true := by
  decide +kernel

/-- The open nodes `36` to `38` (4171 nodes). -/
theorem search15 : ∀ x ∈ (frontier.drop 36).take (39 - 36),
    ClusterSearch.grow col nbr (2 ^ 72 - 1) 3 x.1 x.2.1 x.2.2 = true := by
  decide +kernel

/-- The open nodes `39` to `42` (4992 nodes). -/
theorem search16 : ∀ x ∈ (frontier.drop 39).take (43 - 39),
    ClusterSearch.grow col nbr (2 ^ 72 - 1) 3 x.1 x.2.1 x.2.2 = true := by
  decide +kernel

/-- The open nodes `43` to `45` (4745 nodes). -/
theorem search17 : ∀ x ∈ (frontier.drop 43).take (46 - 43),
    ClusterSearch.grow col nbr (2 ^ 72 - 1) 3 x.1 x.2.1 x.2.2 = true := by
  decide +kernel

/-- The open nodes `46` to `47` (4891 nodes). -/
theorem search18 : ∀ x ∈ (frontier.drop 46).take (48 - 46),
    ClusterSearch.grow col nbr (2 ^ 72 - 1) 3 x.1 x.2.1 x.2.2 = true := by
  decide +kernel

/-- The open nodes `48` to `49` (3923 nodes). -/
theorem search19 : ∀ x ∈ (frontier.drop 48).take (50 - 48),
    ClusterSearch.grow col nbr (2 ^ 72 - 1) 3 x.1 x.2.1 x.2.2 = true := by
  decide +kernel

/-- The open nodes `50` to `51` (4553 nodes). -/
theorem search20 : ∀ x ∈ (frontier.drop 50).take (52 - 50),
    ClusterSearch.grow col nbr (2 ^ 72 - 1) 3 x.1 x.2.1 x.2.2 = true := by
  decide +kernel

/-- The open nodes `52` to `53` (3411 nodes). -/
theorem search21 : ∀ x ∈ (frontier.drop 52).take (54 - 52),
    ClusterSearch.grow col nbr (2 ^ 72 - 1) 3 x.1 x.2.1 x.2.2 = true := by
  decide +kernel

/-- The open nodes `54` to `55` (4793 nodes). -/
theorem search22 : ∀ x ∈ (frontier.drop 54).take (56 - 54),
    ClusterSearch.grow col nbr (2 ^ 72 - 1) 3 x.1 x.2.1 x.2.2 = true := by
  decide +kernel

/-- The open nodes `56` to `57` (3243 nodes). -/
theorem search23 : ∀ x ∈ (frontier.drop 56).take (58 - 56),
    ClusterSearch.grow col nbr (2 ^ 72 - 1) 3 x.1 x.2.1 x.2.2 = true := by
  decide +kernel

/-- The open nodes `58` to `59` (3730 nodes). -/
theorem search24 : ∀ x ∈ (frontier.drop 58).take (60 - 58),
    ClusterSearch.grow col nbr (2 ^ 72 - 1) 3 x.1 x.2.1 x.2.2 = true := by
  decide +kernel

/-- The open nodes `60` to `62` (4431 nodes). -/
theorem search25 : ∀ x ∈ (frontier.drop 60).take (63 - 60),
    ClusterSearch.grow col nbr (2 ^ 72 - 1) 3 x.1 x.2.1 x.2.2 = true := by
  decide +kernel

/-- The open nodes `63` to `64` (4685 nodes). -/
theorem search26 : ∀ x ∈ (frontier.drop 63).take (65 - 63),
    ClusterSearch.grow col nbr (2 ^ 72 - 1) 3 x.1 x.2.1 x.2.2 = true := by
  decide +kernel

end BB144
