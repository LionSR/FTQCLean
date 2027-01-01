/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Readout.Clocks.FiniteClocks
import FTQCLean.FT.Readout.Bounds.TightSites

/-!
# The complete width, gate and depth region at maximum length

New result for direct pipelined Pauli readout. For each rank `r ≥ 16`
take the largest possible distance-three block and maximum payload.
Every budget triple is decided by three sharp integer inequalities.
The competitors may use arbitrary stabilizer codes of that length,
dependent checks and unlimited space. A feasible triple is realized
by a plan with a doubling tree and no sign-correction gates.
-/

open StabCode

namespace PauliReadout

variable {n r w T A G : ℕ}

/-- After five layers of slack the ordinary construction always
works. The condition is needed at only one deadline. -/
theorem ClockScale.later (hs : ClockScale n r w) (hp : PackedWeight n r w) :
    LaterClocks n r w (firstClock r + 5) := by
  obtain ⟨D, h, he, p⟩ := TightRow.of_clock hp hs
    (Nat.le_add_right (firstClock r) 5) le_rfl
  let c := copiesNeeded w (firstClock r + 5)
  have hr := hs.rank
  have hd : r + 1 ≤ D := by
    have := p.early
    have := degree_bounds r
    unfold firstClock at he
    omega
  have hj : Nat.clog 2 c ≤ h + 1 := Nat.clog_le_of_le_pow p.upper
  have hw := hs.square
  have hx := hs.clashes hp
  have ht := (growth_suffices hp (by omega) (Nat.le_add_right _ 5)).1
  have hc : 16 * r ≤ c := p.size.1
  refine ⟨by omega, ht, copies_pos _ _, by rw [one_mul]; exact le_trans (by omega) hc,
    by omega, ?_, ?_⟩
  · have hh := p.cost (by omega : r + 2 ≤ D + 1)
    have := p.upper
    have := p.many
    have := Nat.le_self_pow (by decide : 2 ≠ 0) r
    rw [mul_one]
    omega
  change r + Nat.clog 2 c + 2 * 1 ≤ _
  omega

theorem ClockScale.direct (hs : ClockScale n r w) (hp : PackedWeight n r w)
    (ht : firstClock r ≤ T) :
    Direct n (n - r) (rowPrice r w T).1 (rowPrice r w T).2 T := by
  rcases le_total (firstClock r + 5) T with hh | hh
  · exact (hs.later hp).direct hp hh
  obtain ⟨D, h, he, p⟩ := TightRow.of_clock hp hs ht hh
  exact ((p.window hp hs).direct hp).mono le_rfl le_rfl le_rfl he.ge

/-- **All clocks at saturation.** The two prices are simultaneously
attained at every deadline starting with the first possible one. -/
theorem exact_clock (hp : PackedWeight n r w) (hr : 16 ≤ r) (ht : firstClock r ≤ T) :
    Direct n (n - r) (rowPrice r w T).1 (rowPrice r w T).2 T := by
  rcases lt_or_ge r 64 with hu | hu
  · exact (finite_clocks hp hr hu).direct hp ht
  exact (ClockScale.of_rank hp hu).direct hp ht

/-- **Complete feasibility theorem.** The first layer count is
`r + d - 2 - ⌈log₂ d⌉` with `d` the largest even integer at most `r`.
The two remaining tests charge the independently cheapest control
group for each check and exactly one gate per extra copy. -/
theorem exact_budgets (hp : PackedWeight n r w) (hr : 16 ≤ r) :
    Direct n (n - r) A G T ↔
      firstClock r ≤ T ∧ (rowPrice r w T).1 ≤ A ∧ (rowPrice r w T).2 ≤ G :=
  ⟨fun hx => ⟨hx.firstClock_le hp (by omega), hx.rowPrice_le hp⟩, fun ⟨ht, ha, hg⟩ =>
    (exact_clock hp hr ht).mono le_rfl ha hg le_rfl⟩

/-- Exact individual minima at every feasible deadline. -/
theorem exact_prices (hp : PackedWeight n r w) (hr : 16 ≤ r) (ht : firstClock r ≤ T) :
    leastControls n (n - r) T = (rowPrice r w T).1 ∧
      leastGatesAt n (n - r) T = (rowPrice r w T).2 :=
  packed_minima hp (requires_needed _ _) (exact_clock hp hr ht)

/-- Extra width beyond the first price cannot reduce depth. -/
theorem exact_fastest (hp : PackedWeight n r w) (hr : 16 ≤ r)
    (ha : (rowPrice r w (firstClock r)).1 ≤ A) :
    leastDepth n (n - r) A = firstClock r := by
  have hu := (exact_clock hp hr le_rfl).mono le_rfl ha le_rfl le_rfl
  obtain ⟨⟨_, hg⟩, hh⟩ := leastDepth_spec hu
  exact hh.antisymm (hg.firstClock_le hp (by omega))

end PauliReadout
