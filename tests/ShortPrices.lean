/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Readout.Bounds.ShortPrices
import FTQCLean.FT.Readout.Clocks.Padding

/-!
# Three short schedules for one million logical qubits

The data and fanout windows are common within each design.
The first design leaves eight encoded qubits unused. The
other two hit the requested payload exactly.
-/

open PauliReadout PauliReadout.Shared

namespace ShortPriceTests

theorem mixed_design : Paced.Fits 1000000 2 297 5129 5292 46465 := by
  have a : Paced.Fits 775359 2 297 2646 5292 34155 :=
    full (b := 98) (z := 3) (by decide) (by decide) (by decide)
  have b : Paced.Fits 75357 2 297 828 0 4113 :=
    (full (b := 92) (z := 1) (h := 2) (by decide) (by decide) (by decide)).pad le_rfl (by decide)
  have c : Paced.Fits 68913 2 297 792 0 3933 :=
    (full (b := 88) (z := 1) (h := 2) (by decide) (by decide) (by decide)).pad le_rfl (by decide)
  have d : Paced.Fits 80379 2 297 855 0 4248 :=
    (full (b := 95) (z := 1) (h := 2) (by decide) (by decide) (by decide)).pad le_rfl (by decide)
  exact (((a.add b (by decide)).add c (by decide)).add d (by decide)).spare (by decide)

theorem mixed : Direct 1005129 1000000 10421 3051594 299 :=
  mixed_design.direct (by decide) le_rfl le_rfl

theorem few_sites : Direct 1003315 1000000 13260 3056871 251 := by
  have a : Paced.Fits 998827 2 249 3198 9594 52197 :=
    (selection (b := 82) (z := 4) (l := 149) (h := 2)
      (by decide) (by decide) (by decide) (by decide) (by decide)).pad le_rfl (by decide)
  have b : Paced.Fits 1173 2 249 117 351 1359 :=
    (selection (b := 3) (z := 4) (l := 129) (h := 2)
      (by decide) (by decide) (by decide) (by decide) (by decide)).pad le_rfl (by decide)
  exact (a.add b (by decide)).direct (by decide) le_rfl le_rfl

theorem single_design : Paced.Fits 1000000 0 300 10476 0 51804 := by
  have a : Paced.Fits 85563 0 300 882 0 4383 :=
    (full (b := 98) (z := 1) (h := 0) (by decide) (by decide) (by decide)).pad le_rfl (by decide)
  have b : Paced.Fits 87327 0 300 891 0 4428 :=
    full (b := 99) (z := 1) (by decide) (by decide) (by decide)
  have c : Paced.Fits 57043 0 300 765 0 3546 :=
    (selection (b := 85) (z := 1) (l := 8) (h := 0)
      (by decide) (by decide) (by decide) (by decide) (by decide)).pad le_rfl (by decide)
  exact a.repeat_add (b.add c (by decide)) (by decide) 10

theorem single : Direct 1010476 1000000 10476 3062280 300 :=
  single_design.direct (by decide) le_rfl le_rfl

/-- Hold both registers fixed at the earlier example's budgets.
The certified gate upper bound decreases by 31,162. -/
theorem fixed : Direct 1031248 1000000 31248 3083052 300 :=
  single_design.direct (by decide) (by decide) le_rfl

theorem interval :
    3041604 ≤ deadlineGates 1005129 1000000 10421 299 ∧
      deadlineGates 1005129 1000000 10421 299 ≤ 3051594 := by
  obtain ⟨hd, hu⟩ := deadlineGates_spec mixed
  obtain ⟨_, _, he, hl⟩ := hd.short_lower
  exact ⟨by omega, hu⟩

theorem width {n A G : ℕ} (hd : Direct n 1000000 A G 299) : 9934 ≤ A := by
  have := hd.short_lower.1
  omega

end ShortPriceTests
