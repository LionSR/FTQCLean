/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.GroupAlgebra.BivariateBicycle.Data144

/-!
# The search for the `[[144, 12, 12]]` bivariate bicycle code: chunk 4

The open nodes `138` to `172` of `BB144.frontier` (56748 nodes of the search),
in parts of a few thousand nodes: the kernel checks a small part faster.
-/

namespace BB144

/-- The open nodes `138` to `140` (4585 nodes). -/
theorem search55 : ∀ x ∈ (frontier.drop 138).take (141 - 138),
    ClusterSearch.grow col nbr (2 ^ 72 - 1) 3 x.1 x.2.1 x.2.2 = true := by
  decide +kernel

/-- The open nodes `141` to `142` (2850 nodes). -/
theorem search56 : ∀ x ∈ (frontier.drop 141).take (143 - 141),
    ClusterSearch.grow col nbr (2 ^ 72 - 1) 3 x.1 x.2.1 x.2.2 = true := by
  decide +kernel

/-- The open nodes `143` to `145` (4593 nodes). -/
theorem search57 : ∀ x ∈ (frontier.drop 143).take (146 - 143),
    ClusterSearch.grow col nbr (2 ^ 72 - 1) 3 x.1 x.2.1 x.2.2 = true := by
  decide +kernel

/-- The open nodes `146` to `148` (4640 nodes). -/
theorem search58 : ∀ x ∈ (frontier.drop 146).take (149 - 146),
    ClusterSearch.grow col nbr (2 ^ 72 - 1) 3 x.1 x.2.1 x.2.2 = true := by
  decide +kernel

/-- The open nodes `149` to `151` (4881 nodes). -/
theorem search59 : ∀ x ∈ (frontier.drop 149).take (152 - 149),
    ClusterSearch.grow col nbr (2 ^ 72 - 1) 3 x.1 x.2.1 x.2.2 = true := by
  decide +kernel

/-- The open nodes `152` to `152` (3244 nodes). -/
theorem search60 : ∀ x ∈ (frontier.drop 152).take (153 - 152),
    ClusterSearch.grow col nbr (2 ^ 72 - 1) 3 x.1 x.2.1 x.2.2 = true := by
  decide +kernel

/-- The open nodes `153` to `154` (3961 nodes). -/
theorem search61 : ∀ x ∈ (frontier.drop 153).take (155 - 153),
    ClusterSearch.grow col nbr (2 ^ 72 - 1) 3 x.1 x.2.1 x.2.2 = true := by
  decide +kernel

/-- The open nodes `155` to `157` (4209 nodes). -/
theorem search62 : ∀ x ∈ (frontier.drop 155).take (158 - 155),
    ClusterSearch.grow col nbr (2 ^ 72 - 1) 3 x.1 x.2.1 x.2.2 = true := by
  decide +kernel

/-- The open nodes `158` to `159` (3156 nodes). -/
theorem search63 : ∀ x ∈ (frontier.drop 158).take (160 - 158),
    ClusterSearch.grow col nbr (2 ^ 72 - 1) 3 x.1 x.2.1 x.2.2 = true := by
  decide +kernel

/-- The open nodes `160` to `162` (4232 nodes). -/
theorem search64 : ∀ x ∈ (frontier.drop 160).take (163 - 160),
    ClusterSearch.grow col nbr (2 ^ 72 - 1) 3 x.1 x.2.1 x.2.2 = true := by
  decide +kernel

/-- The open nodes `163` to `165` (4276 nodes). -/
theorem search65 : ∀ x ∈ (frontier.drop 163).take (166 - 163),
    ClusterSearch.grow col nbr (2 ^ 72 - 1) 3 x.1 x.2.1 x.2.2 = true := by
  decide +kernel

/-- The open nodes `166` to `167` (4407 nodes). -/
theorem search66 : ∀ x ∈ (frontier.drop 166).take (168 - 166),
    ClusterSearch.grow col nbr (2 ^ 72 - 1) 3 x.1 x.2.1 x.2.2 = true := by
  decide +kernel

/-- The open nodes `168` to `170` (4432 nodes). -/
theorem search67 : ∀ x ∈ (frontier.drop 168).take (171 - 168),
    ClusterSearch.grow col nbr (2 ^ 72 - 1) 3 x.1 x.2.1 x.2.2 = true := by
  decide +kernel

/-- The open nodes `171` to `172` (3282 nodes). -/
theorem search68 : ∀ x ∈ (frontier.drop 171).take (173 - 171),
    ClusterSearch.grow col nbr (2 ^ 72 - 1) 3 x.1 x.2.1 x.2.2 = true := by
  decide +kernel

end BB144
