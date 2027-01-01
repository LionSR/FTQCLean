/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Readout.Bounds.StepSavings

/-!
# Peak and total costs at a million data sites

Exact peak loads at 700 and 16,384 checks. Also check the first
improvement beyond the flat range of the peak-constrained price
and the stronger odd-layer lower bound at just 64 checks.
-/

open PauliReadout Finset F2.WeightFloor
open Symp.Checks (Layout Tile cube_tile step_layout)
open Symp.Checks.Corners

namespace PowerPricingTests

private theorem fast (n k : ℕ) :
    n.choose k = n.descFactorial k / k.factorial := by
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.mul_div_cancel_left _ (Nat.factorial_pos _)]

private theorem odd {r A D w G s : ℕ} (ha : r ≤ A)
    (hc : Caps 1048576 (1048576 - r) D w)
    (hl : G + saving r s ≤ Symp.Checks.unitCost s * (1048576 - r) + s) :
    G ≤ leastGates 1048576 (1048576 - r) A ∧
    leastGates 1048576 (1048576 - r) A ≤ leastDegree 1048576 (1048576 - r) * 1048576 ∧
    leastDegree 1048576 (1048576 - r) ≤ D := by
  obtain ⟨he, hg, _⟩ := hc.coord (A := A) (by omega)
  obtain ⟨S, M, hm, hd, hk, _, hw⟩ := no_deadline_iff.mp he
  have hr := S.rank_add_numLogical
  rw [Fintype.card_fin] at hr
  have hh := hm.isGeneratedBy.step_charge hd (show S.rank ≤ r by omega) s
  have ht := Nat.mul_le_mul_left (Symp.Checks.unitCost s) hk
  exact ⟨by omega, hg, hc.degree.2⟩

/-- The rounded charge at threshold five improves 7,501,336. -/
theorem odd64 {A : ℕ} (ha : 64 ≤ A) : 7663088 ≤ leastGates 1048576 1048512 A := by
  have hh : 54 * 1048576 ≤ (64 : ℕ).choose 6 := by rw [fast]; decide +kernel
  have hc := Caps.of_budget (Symp.Checks.Packet.site_budget (n := 1048576) (r := 64)
    (u := 3) (by decide) (by decide) (by decide) hh)
  apply (odd (s := 5) (G := 7663088) ha hc ?_).1
  simp only [saving, sum_range_succ, sum_range_zero, fast]
  decide +kernel

/-- Dropping the peak to five still permits 1,047,876 logical qubits. -/
theorem five {A : ℕ} (ha : 700 ≤ A) :
    leastDegree 1048576 1047876 = 5 ∧
    4993330 ≤ leastGates 1048576 1047876 A ∧ leastGates 1048576 1047876 A ≤ 5242880 := by
  have hh : 54 * 1048576 ≤ (699 : ℕ).choose 3 := by rw [fast]; decide +kernel
  have hl := step_layout (s := 3) (n := 1048576) (r := 700) (w := 5242880)
    (q := 699) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) hh
  have hc := (of_layout hl ha).caps
  have hv := odd (s := 3) (G := 4993330) ha hc (by
    simp only [saving, sum_range_succ, sum_range_zero, fast]
    decide +kernel)
  norm_num [Symp.Checks.peakCost, Symp.Checks.unitCost] at hv
  omega

/-- At a peak of four, the total gate optimum is bracketed to
within 3.3 percent. The lower bound assumes no restriction on
the number of extra controls. -/
theorem four {A : ℕ} (ha : 16384 ≤ A) :
    leastDegree 1048576 1032192 = 4 ∧
    3482771 ≤ cappedGates 1048576 1032192 A 4 ∧ cappedGates 1048576 1032192 A 4 ≤ 3595136 := by
  have hh : 9 * 14 * 1048576 ≤ (16256 : ℕ).choose 2 := by rw [fast]; decide +kernel
  have ht : Layout 32 16384 4 (28087 + 14) 128 :=
    (Layout.tail (by decide : 20 ≤ 32) (by decide : 2 * 32 ≤ 16384)).mono le_rfl
      (by decide) le_rfl
  have hv := cube_tile.fill (Fintype.card_fin _) (m := 74896) (n := 1048576)
    (q := 16256) (w := 28087) (by rw [Fintype.card_fin]; decide) (by decide) ht
    (by decide) (by decide) (by decide) hh
  have hc := of_layout hv ha
  obtain ⟨⟨w, hw⟩, hu⟩ := hc.caps.degree
  obtain ⟨⟨_, _, hm⟩, hg⟩ := hc.least
  have hl := hm.price (Price.flat (by decide : 4 ≤ 16))
  exact ⟨hu.antisymm (hw.at_least_four (by decide)), by norm_num at hl; omega, hg⟩

/-- The first strictly cheaper tile past the plateau. -/
theorem seventeen :
    ∃ g : Fin 729 → Symp (Fin 24057) F2, Tile g 2 17 82377 := by
  obtain ⟨t, ht, g, hg⟩ := plane (a := 5) (b := 6) (c := 6) (D := 17)
    (by decide) (by decide) (by decide) rfl
  rw [show planeSize 17 = 729 by decide +kernel] at ht
  have he : t = 23328 := by omega
  subst t
  exact ⟨g, hg⟩

end PowerPricingTests
