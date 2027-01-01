/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.TripartiteLatin.Panels.Unequal
import FTQCLean.Stabilizer.CheckCost.TripartiteLatin.Panels.UnequalFit
import FTQCLean.Stabilizer.CheckCost.TripartiteLatin.Panels.Trim

/-!
# A sixteenth-root error in the effective width

The unequal main panel and at most six small panels suffice.
When the effective board width grows as the square root of the
payload, this gives a thirty-second-root rounding cost.
-/

namespace Symp.Checks.TripartiteLatin

variable {k b x l w a h q d n : ℕ}

namespace UnequalFit

variable (p : UnequalFit k b x l w a h q d n)
include p

private theorem main :
    ∃ u, Component (2 * a + 1) x u 1 (4 * q) (2 * x + 2 * a + 1) ∧ u + d = w := by
  have hl := p.width
  have hc := Component.unequal (by omega) (by omega) p.capacity
  have he : l - h + (l + h) = x := by have := p.even; omega
  rw [he] at hc
  refine ⟨_, hc, ?_⟩
  have hx : 2 * ((l - h) * (l + h) + x * a) + x + 2 * h ^ 2 =
      x * (l + 2 * a + 1) := by
    nlinarith only [congrArg (· * (l + h)) (Nat.sub_add_cancel (show h ≤ l by omega)),
      congrArg (· * l) p.even]
  have := p.large
  have := p.margin
  have := p.small
  have := p.lists
  have := p.remaining
  have := p.count
  omega

private theorem correction :
    3 * (d / 2).sqrt ≤ 10 * b.sqrt.sqrt.sqrt.sqrt + 14 := by
  have hw : 4 ≤ b.sqrt.sqrt.sqrt := Nat.le_sqrt.mpr p.scale.2.1
  have hp : 2 ≤ b.sqrt.sqrt.sqrt.sqrt := Nat.le_sqrt.mpr hw
  have hd : d / 2 ≤ 42 + 10 * b.sqrt.sqrt.sqrt := by
    have := p.shift
    have := p.remaining
    omega
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (Nat.zero_le _)
  have hh : b.sqrt.sqrt.sqrt < (b.sqrt.sqrt.sqrt.sqrt + 1) ^ 2 :=
    Nat.lt_succ_sqrt' b.sqrt.sqrt.sqrt
  nlinarith only [hp, Nat.mul_le_mul_right b.sqrt.sqrt.sqrt.sqrt hp, hh, hd, Nat.sqrt_le' (d / 2)]

private theorem symbols {u : ℕ} (hu : u ≤ 6 * (d / 2).sqrt + 17 + 6 * (d % 2) + 6 * n) :
    2 * a + 1 + u + 2 * x ≤ 6 * b.sqrt := by
  obtain ⟨hb, hs, hp, _⟩ := p.scale
  have := p.toRange.balanced_root p.balanced
  have := Nat.sqrt_le_self b.sqrt.sqrt.sqrt
  have := Nat.sqrt_le_self b.sqrt.sqrt
  have := p.correction
  have := p.squares
  have := p.price
  have := p.small
  omega

theorem assemble :
    ∃ H J U P, Component H x w J U P ∧ k + 2 * w = b ^ 2 + J + U ∧
      H + 2 * x ≤ 6 * b.sqrt ∧ J ≤ 7 ∧
      3 * P ≤ x + 9 * J + (7 * area k b).sqrt + 60 * b.sqrt.sqrt.sqrt.sqrt + 172 := by
  obtain ⟨u, m, hm⟩ := p.main
  obtain ⟨v, c, hv⟩ := Component.trim p.reserve n
  have hc := m.add c
  rw [hm, add_zero] at hc
  have := p.payload
  have := p.price
  have := p.correction
  have := p.squares
  exact ⟨_, _, _, _, hc, by omega, p.symbols hv, by omega, by omega⟩

end UnequalFit

/-- The same layout interface as the equal panel with a smaller
explicit price. -/
theorem Range.assemble_unequal (p : Range k b) (hq : quota k b ≤ 6 * b)
    (ht : 4096 ≤ (7 * area k b).sqrt) :
    ∃ x w H J U P, Component H x w J U P ∧ b + x = 3 * w ∧ k + 2 * w = b ^ 2 + J + U ∧
      H + 2 * x ≤ 6 * b.sqrt ∧ J ≤ 7 ∧
      3 * P ≤ x + 9 * J + (7 * area k b).sqrt + 60 * b.sqrt.sqrt.sqrt.sqrt + 172 := by
  obtain ⟨_, _, _, _, _, r⟩ := UnequalRound.choose p hq ht
  obtain ⟨_, _, _, f⟩ := r.fit
  obtain ⟨_, _, _, _, c, hc⟩ := f.assemble
  exact ⟨_, _, _, _, _, _, c, r.lists, hc⟩

end Symp.Checks.TripartiteLatin
