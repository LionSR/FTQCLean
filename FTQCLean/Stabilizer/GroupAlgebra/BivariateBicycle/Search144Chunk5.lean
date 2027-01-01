/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.GroupAlgebra.BivariateBicycle.Data144

/-!
# The search for the `[[144, 12, 12]]` bivariate bicycle code: chunk 5

The open nodes `173` to `210` of `BB144.frontier` (56796 nodes of the search),
in parts of a few thousand nodes: the kernel checks a small part faster.
-/

namespace BB144

/-- The open nodes `173` to `174` (3813 nodes). -/
theorem search69 : ∀ x ∈ (frontier.drop 173).take (175 - 173),
    ClusterSearch.grow col nbr (2 ^ 72 - 1) 3 x.1 x.2.1 x.2.2 = true := by
  decide +kernel

/-- The open nodes `175` to `177` (4239 nodes). -/
theorem search70 : ∀ x ∈ (frontier.drop 175).take (178 - 175),
    ClusterSearch.grow col nbr (2 ^ 72 - 1) 3 x.1 x.2.1 x.2.2 = true := by
  decide +kernel

/-- The open nodes `178` to `180` (4629 nodes). -/
theorem search71 : ∀ x ∈ (frontier.drop 178).take (181 - 178),
    ClusterSearch.grow col nbr (2 ^ 72 - 1) 3 x.1 x.2.1 x.2.2 = true := by
  decide +kernel

/-- The open nodes `181` to `183` (3990 nodes). -/
theorem search72 : ∀ x ∈ (frontier.drop 181).take (184 - 181),
    ClusterSearch.grow col nbr (2 ^ 72 - 1) 3 x.1 x.2.1 x.2.2 = true := by
  decide +kernel

/-- The open nodes `184` to `186` (4242 nodes). -/
theorem search73 : ∀ x ∈ (frontier.drop 184).take (187 - 184),
    ClusterSearch.grow col nbr (2 ^ 72 - 1) 3 x.1 x.2.1 x.2.2 = true := by
  decide +kernel

/-- The open nodes `187` to `190` (4979 nodes). -/
theorem search74 : ∀ x ∈ (frontier.drop 187).take (191 - 187),
    ClusterSearch.grow col nbr (2 ^ 72 - 1) 3 x.1 x.2.1 x.2.2 = true := by
  decide +kernel

/-- The open nodes `191` to `192` (2971 nodes). -/
theorem search75 : ∀ x ∈ (frontier.drop 191).take (193 - 191),
    ClusterSearch.grow col nbr (2 ^ 72 - 1) 3 x.1 x.2.1 x.2.2 = true := by
  decide +kernel

/-- The open nodes `193` to `194` (3757 nodes). -/
theorem search76 : ∀ x ∈ (frontier.drop 193).take (195 - 193),
    ClusterSearch.grow col nbr (2 ^ 72 - 1) 3 x.1 x.2.1 x.2.2 = true := by
  decide +kernel

/-- The open nodes `195` to `197` (4882 nodes). -/
theorem search77 : ∀ x ∈ (frontier.drop 195).take (198 - 195),
    ClusterSearch.grow col nbr (2 ^ 72 - 1) 3 x.1 x.2.1 x.2.2 = true := by
  decide +kernel

/-- The open nodes `198` to `199` (3730 nodes). -/
theorem search78 : ∀ x ∈ (frontier.drop 198).take (200 - 198),
    ClusterSearch.grow col nbr (2 ^ 72 - 1) 3 x.1 x.2.1 x.2.2 = true := by
  decide +kernel

/-- The open nodes `200` to `202` (4192 nodes). -/
theorem search79 : ∀ x ∈ (frontier.drop 200).take (203 - 200),
    ClusterSearch.grow col nbr (2 ^ 72 - 1) 3 x.1 x.2.1 x.2.2 = true := by
  decide +kernel

/-- The open nodes `203` to `205` (3192 nodes). -/
theorem search80 : ∀ x ∈ (frontier.drop 203).take (206 - 203),
    ClusterSearch.grow col nbr (2 ^ 72 - 1) 3 x.1 x.2.1 x.2.2 = true := by
  decide +kernel

/-- The open nodes `206` to `207` (4594 nodes). -/
theorem search81 : ∀ x ∈ (frontier.drop 206).take (208 - 206),
    ClusterSearch.grow col nbr (2 ^ 72 - 1) 3 x.1 x.2.1 x.2.2 = true := by
  decide +kernel

/-- The open nodes `208` to `210` (3586 nodes). -/
theorem search82 : ∀ x ∈ (frontier.drop 208).take (211 - 208),
    ClusterSearch.grow col nbr (2 ^ 72 - 1) 3 x.1 x.2.1 x.2.2 = true := by
  decide +kernel

end BB144
