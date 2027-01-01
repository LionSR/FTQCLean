/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.GroupAlgebra.BivariateBicycle.Data144

/-!
# The search for the `[[144, 12, 12]]` bivariate bicycle code: chunk 2

The open nodes `65` to `101` of `BB144.frontier` (57144 nodes of the search),
in parts of a few thousand nodes: the kernel checks a small part faster.
-/

namespace BB144

/-- The open nodes `65` to `67` (4826 nodes). -/
theorem search27 : ∀ x ∈ (frontier.drop 65).take (68 - 65),
    ClusterSearch.grow col nbr (2 ^ 72 - 1) 3 x.1 x.2.1 x.2.2 = true := by
  decide +kernel

/-- The open nodes `68` to `68` (1859 nodes). -/
theorem search28 : ∀ x ∈ (frontier.drop 68).take (69 - 68),
    ClusterSearch.grow col nbr (2 ^ 72 - 1) 3 x.1 x.2.1 x.2.2 = true := by
  decide +kernel

/-- The open nodes `69` to `70` (4350 nodes). -/
theorem search29 : ∀ x ∈ (frontier.drop 69).take (71 - 69),
    ClusterSearch.grow col nbr (2 ^ 72 - 1) 3 x.1 x.2.1 x.2.2 = true := by
  decide +kernel

/-- The open nodes `71` to `73` (4440 nodes). -/
theorem search30 : ∀ x ∈ (frontier.drop 71).take (74 - 71),
    ClusterSearch.grow col nbr (2 ^ 72 - 1) 3 x.1 x.2.1 x.2.2 = true := by
  decide +kernel

/-- The open nodes `74` to `75` (4039 nodes). -/
theorem search31 : ∀ x ∈ (frontier.drop 74).take (76 - 74),
    ClusterSearch.grow col nbr (2 ^ 72 - 1) 3 x.1 x.2.1 x.2.2 = true := by
  decide +kernel

/-- The open nodes `76` to `78` (3679 nodes). -/
theorem search32 : ∀ x ∈ (frontier.drop 76).take (79 - 76),
    ClusterSearch.grow col nbr (2 ^ 72 - 1) 3 x.1 x.2.1 x.2.2 = true := by
  decide +kernel

/-- The open nodes `79` to `81` (4811 nodes). -/
theorem search33 : ∀ x ∈ (frontier.drop 79).take (82 - 79),
    ClusterSearch.grow col nbr (2 ^ 72 - 1) 3 x.1 x.2.1 x.2.2 = true := by
  decide +kernel

/-- The open nodes `82` to `82` (3476 nodes). -/
theorem search34 : ∀ x ∈ (frontier.drop 82).take (83 - 82),
    ClusterSearch.grow col nbr (2 ^ 72 - 1) 3 x.1 x.2.1 x.2.2 = true := by
  decide +kernel

/-- The open nodes `83` to `84` (3996 nodes). -/
theorem search35 : ∀ x ∈ (frontier.drop 83).take (85 - 83),
    ClusterSearch.grow col nbr (2 ^ 72 - 1) 3 x.1 x.2.1 x.2.2 = true := by
  decide +kernel

/-- The open nodes `85` to `88` (4707 nodes). -/
theorem search36 : ∀ x ∈ (frontier.drop 85).take (89 - 85),
    ClusterSearch.grow col nbr (2 ^ 72 - 1) 3 x.1 x.2.1 x.2.2 = true := by
  decide +kernel

/-- The open nodes `89` to `91` (4000 nodes). -/
theorem search37 : ∀ x ∈ (frontier.drop 89).take (92 - 89),
    ClusterSearch.grow col nbr (2 ^ 72 - 1) 3 x.1 x.2.1 x.2.2 = true := by
  decide +kernel

/-- The open nodes `92` to `95` (4190 nodes). -/
theorem search38 : ∀ x ∈ (frontier.drop 92).take (96 - 92),
    ClusterSearch.grow col nbr (2 ^ 72 - 1) 3 x.1 x.2.1 x.2.2 = true := by
  decide +kernel

/-- The open nodes `96` to `98` (4525 nodes). -/
theorem search39 : ∀ x ∈ (frontier.drop 96).take (99 - 96),
    ClusterSearch.grow col nbr (2 ^ 72 - 1) 3 x.1 x.2.1 x.2.2 = true := by
  decide +kernel

/-- The open nodes `99` to `101` (4246 nodes). -/
theorem search40 : ∀ x ∈ (frontier.drop 99).take (102 - 99),
    ClusterSearch.grow col nbr (2 ^ 72 - 1) 3 x.1 x.2.1 x.2.2 = true := by
  decide +kernel

end BB144
