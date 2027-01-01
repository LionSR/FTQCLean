/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.GroupAlgebra.BivariateBicycle.Data144

/-!
# The search for the `[[144, 12, 12]]` bivariate bicycle code: chunk 3

The open nodes `102` to `137` of `BB144.frontier` (57127 nodes of the search),
in parts of a few thousand nodes: the kernel checks a small part faster.
-/

namespace BB144

/-- The open nodes `102` to `104` (4994 nodes). -/
theorem search41 : ∀ x ∈ (frontier.drop 102).take (105 - 102),
    ClusterSearch.grow col nbr (2 ^ 72 - 1) 3 x.1 x.2.1 x.2.2 = true := by
  decide +kernel

/-- The open nodes `105` to `107` (4505 nodes). -/
theorem search42 : ∀ x ∈ (frontier.drop 105).take (108 - 105),
    ClusterSearch.grow col nbr (2 ^ 72 - 1) 3 x.1 x.2.1 x.2.2 = true := by
  decide +kernel

/-- The open nodes `108` to `110` (4091 nodes). -/
theorem search43 : ∀ x ∈ (frontier.drop 108).take (111 - 108),
    ClusterSearch.grow col nbr (2 ^ 72 - 1) 3 x.1 x.2.1 x.2.2 = true := by
  decide +kernel

/-- The open nodes `111` to `113` (4011 nodes). -/
theorem search44 : ∀ x ∈ (frontier.drop 111).take (114 - 111),
    ClusterSearch.grow col nbr (2 ^ 72 - 1) 3 x.1 x.2.1 x.2.2 = true := by
  decide +kernel

/-- The open nodes `114` to `115` (2626 nodes). -/
theorem search45 : ∀ x ∈ (frontier.drop 114).take (116 - 114),
    ClusterSearch.grow col nbr (2 ^ 72 - 1) 3 x.1 x.2.1 x.2.2 = true := by
  decide +kernel

/-- The open nodes `116` to `117` (4132 nodes). -/
theorem search46 : ∀ x ∈ (frontier.drop 116).take (118 - 116),
    ClusterSearch.grow col nbr (2 ^ 72 - 1) 3 x.1 x.2.1 x.2.2 = true := by
  decide +kernel

/-- The open nodes `118` to `119` (4047 nodes). -/
theorem search47 : ∀ x ∈ (frontier.drop 118).take (120 - 118),
    ClusterSearch.grow col nbr (2 ^ 72 - 1) 3 x.1 x.2.1 x.2.2 = true := by
  decide +kernel

/-- The open nodes `120` to `121` (3221 nodes). -/
theorem search48 : ∀ x ∈ (frontier.drop 120).take (122 - 120),
    ClusterSearch.grow col nbr (2 ^ 72 - 1) 3 x.1 x.2.1 x.2.2 = true := by
  decide +kernel

/-- The open nodes `122` to `124` (4955 nodes). -/
theorem search49 : ∀ x ∈ (frontier.drop 122).take (125 - 122),
    ClusterSearch.grow col nbr (2 ^ 72 - 1) 3 x.1 x.2.1 x.2.2 = true := by
  decide +kernel

/-- The open nodes `125` to `126` (3231 nodes). -/
theorem search50 : ∀ x ∈ (frontier.drop 125).take (127 - 125),
    ClusterSearch.grow col nbr (2 ^ 72 - 1) 3 x.1 x.2.1 x.2.2 = true := by
  decide +kernel

/-- The open nodes `127` to `128` (3981 nodes). -/
theorem search51 : ∀ x ∈ (frontier.drop 127).take (129 - 127),
    ClusterSearch.grow col nbr (2 ^ 72 - 1) 3 x.1 x.2.1 x.2.2 = true := by
  decide +kernel

/-- The open nodes `129` to `131` (4544 nodes). -/
theorem search52 : ∀ x ∈ (frontier.drop 129).take (132 - 129),
    ClusterSearch.grow col nbr (2 ^ 72 - 1) 3 x.1 x.2.1 x.2.2 = true := by
  decide +kernel

/-- The open nodes `132` to `134` (4975 nodes). -/
theorem search53 : ∀ x ∈ (frontier.drop 132).take (135 - 132),
    ClusterSearch.grow col nbr (2 ^ 72 - 1) 3 x.1 x.2.1 x.2.2 = true := by
  decide +kernel

/-- The open nodes `135` to `137` (3814 nodes). -/
theorem search54 : ∀ x ∈ (frontier.drop 135).take (138 - 135),
    ClusterSearch.grow col nbr (2 ^ 72 - 1) 3 x.1 x.2.1 x.2.2 = true := by
  decide +kernel

end BB144
