/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.GroupAlgebra.BivariateBicycle.Data144

/-!
# The search for the `[[144, 12, 12]]` bivariate bicycle code: chunk 6

The open nodes `211` to `239` of `BB144.frontier` (51760 nodes of the search),
in parts of a few thousand nodes: the kernel checks a small part faster.
-/

namespace BB144

/-- The open nodes `211` to `212` (3994 nodes). -/
theorem search83 : ∀ x ∈ (frontier.drop 211).take (213 - 211),
    ClusterSearch.grow col nbr (2 ^ 72 - 1) 3 x.1 x.2.1 x.2.2 = true := by
  decide +kernel

/-- The open nodes `213` to `215` (3890 nodes). -/
theorem search84 : ∀ x ∈ (frontier.drop 213).take (216 - 213),
    ClusterSearch.grow col nbr (2 ^ 72 - 1) 3 x.1 x.2.1 x.2.2 = true := by
  decide +kernel

/-- The open nodes `216` to `217` (3946 nodes). -/
theorem search85 : ∀ x ∈ (frontier.drop 216).take (218 - 216),
    ClusterSearch.grow col nbr (2 ^ 72 - 1) 3 x.1 x.2.1 x.2.2 = true := by
  decide +kernel

/-- The open nodes `218` to `219` (3370 nodes). -/
theorem search86 : ∀ x ∈ (frontier.drop 218).take (220 - 218),
    ClusterSearch.grow col nbr (2 ^ 72 - 1) 3 x.1 x.2.1 x.2.2 = true := by
  decide +kernel

/-- The open nodes `220` to `221` (4414 nodes). -/
theorem search87 : ∀ x ∈ (frontier.drop 220).take (222 - 220),
    ClusterSearch.grow col nbr (2 ^ 72 - 1) 3 x.1 x.2.1 x.2.2 = true := by
  decide +kernel

/-- The open nodes `222` to `223` (3726 nodes). -/
theorem search88 : ∀ x ∈ (frontier.drop 222).take (224 - 222),
    ClusterSearch.grow col nbr (2 ^ 72 - 1) 3 x.1 x.2.1 x.2.2 = true := by
  decide +kernel

/-- The open nodes `224` to `226` (4525 nodes). -/
theorem search89 : ∀ x ∈ (frontier.drop 224).take (227 - 224),
    ClusterSearch.grow col nbr (2 ^ 72 - 1) 3 x.1 x.2.1 x.2.2 = true := by
  decide +kernel

/-- The open nodes `227` to `228` (2838 nodes). -/
theorem search90 : ∀ x ∈ (frontier.drop 227).take (229 - 227),
    ClusterSearch.grow col nbr (2 ^ 72 - 1) 3 x.1 x.2.1 x.2.2 = true := by
  decide +kernel

/-- The open nodes `229` to `230` (4341 nodes). -/
theorem search91 : ∀ x ∈ (frontier.drop 229).take (231 - 229),
    ClusterSearch.grow col nbr (2 ^ 72 - 1) 3 x.1 x.2.1 x.2.2 = true := by
  decide +kernel

/-- The open nodes `231` to `233` (4054 nodes). -/
theorem search92 : ∀ x ∈ (frontier.drop 231).take (234 - 231),
    ClusterSearch.grow col nbr (2 ^ 72 - 1) 3 x.1 x.2.1 x.2.2 = true := by
  decide +kernel

/-- The open nodes `234` to `235` (4889 nodes). -/
theorem search93 : ∀ x ∈ (frontier.drop 234).take (236 - 234),
    ClusterSearch.grow col nbr (2 ^ 72 - 1) 3 x.1 x.2.1 x.2.2 = true := by
  decide +kernel

/-- The open nodes `236` to `237` (3230 nodes). -/
theorem search94 : ∀ x ∈ (frontier.drop 236).take (238 - 236),
    ClusterSearch.grow col nbr (2 ^ 72 - 1) 3 x.1 x.2.1 x.2.2 = true := by
  decide +kernel

/-- The open nodes `238` to `239` (4543 nodes). -/
theorem search95 : ∀ x ∈ (frontier.drop 238).take (240 - 238),
    ClusterSearch.grow col nbr (2 ^ 72 - 1) 3 x.1 x.2.1 x.2.2 = true := by
  decide +kernel

end BB144
