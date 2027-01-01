/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Readout.Clocks.PackedClock
import FTQCLean.FT.Readout.Clocks.SevenPeak
import FTQCLean.FT.Readout.Bounds.PipelineCost

/-!
# An executable exact price under a readout deadline

Decide the sufficient conditions for coincidence of the independent
row converse with a sign-free construction. A returned quote solves
the two-budget feasibility problem. An absent quote makes no claim.
-/

open StabCode

namespace PauliReadout

variable {n r w c b T A G : ℕ}

theorem requires_needed (w T : ℕ) : Requires w (copiesNeeded w T) T := by
  by_cases hu : copiesNeeded w T ≤ 1
  · exact .inl hu
  right
  by_contra! hh
  have hw := hh (T - 1)
  rw [Nat.sub_eq_zero_of_le (show T ≤ T - 1 + 1 by omega), zero_mul, add_zero] at hw
  have := (copies_le_iff (a := copiesNeeded w T - 1) hw).mpr ⟨by omega, hh⟩
  omega

theorem needed_sufficient (ht : Nat.clog 2 w < T) :
    w ≤ throughput (copiesNeeded w T) T := by
  have hw : w ≤ 2 ^ (T - 1) := (Nat.clog_le_iff_le_pow (by decide)).mp (by omega)
  exact ((copies_le_iff hw).mp le_rfl).2 (Nat.clog 2 _)

/-- The two integer prices before checking the scheduling
condition. These are always lower bounds at a packed length. -/
def rowPrice (r w T : ℕ) :=
  let c := copiesNeeded w T
  (r * c, r * (w + (c - 1)))

theorem Direct.rowPrice_le (hx : Direct n (n - r) A G T) (h : PackedWeight n r w) :
    (rowPrice r w T).1 ≤ A ∧ (rowPrice r w T).2 ≤ G :=
  hx.packed_price h (requires_needed w T)

instance (n r w : ℕ) : Decidable (PackedWeight n r w) :=
  decidable_of_iff (5 ≤ n ∧ (2 ^ r = 3 * n + 1 ∨ 2 ^ r = 3 * n + 8) ∧
    w = (3 * n + 1) / 4)
    ⟨fun h => ⟨h.1, h.2.1, h.2.2⟩, fun h => ⟨h.length, h.size, h.weight⟩⟩

instance (n r w c b T : ℕ) : Decidable (SwitchRoom n r w c b T) :=
  decidable_of_iff (0 < c ∧ r ≤ b * c ∧ 2 * n + 2 * r ^ 2 ≤ 3 * w ∧
    (r + 2 * b) * c + 2 * r ^ 2 ≤ w ∧ r + Nat.clog 2 c + 2 * b ≤ T)
    ⟨fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩,
      fun h => ⟨h.positive, h.pairs, h.clashes, h.space, h.time⟩⟩

/-- Exact controls and gate count for the maximum payload, when
the numerical checks succeed. All loops for computing the prices
are bounded by the bit length of the weight. -/
def packedQuote (n T : ℕ) : Option (ℕ × ℕ) :=
  let r := singleRank n
  let w := (3 * n + 1) / 4
  let c := copiesNeeded w T
  if PackedWeight n r w ∧
      ((Nat.clog 2 w < T ∧ SwitchRoom n r w c (r ⌈/⌉ c) T) ∨ EarlyTest n r w c T) then
    some (rowPrice r w T)
  else none

/-- Returned prices decide the entire feasible region for the
two budgets, including the case of exact equality. -/
theorem packedQuote_spec {a g : ℕ} (h : packedQuote n T = some (a, g)) :
    Direct n (n - singleRank n) A G T ↔ a ≤ A ∧ g ≤ G := by
  unfold packedQuote at h
  dsimp only at h
  split at h
  · rename_i hh
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    rcases hh with ⟨hp, ⟨ht, hs⟩ | ht⟩
    · exact packed_iff hp hs (needed_sufficient ht) (requires_needed _ _)
    exact ⟨fun hx => hx.rowPrice_le hp, fun h =>
      (ht.direct hp).mono le_rfl h.1 h.2 le_rfl⟩
  contradiction

end PauliReadout
