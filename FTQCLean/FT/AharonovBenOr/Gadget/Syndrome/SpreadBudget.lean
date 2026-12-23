/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Std

/-!
# Spread budgets in the published Aharonov–Ben-Or Lemma 9

SIAM J. Comput. 38(4), pp. 1237 and 1265. The paper's Definition 17
multiplies the already-counted bad input wires by the spread again.
The two arithmetic hypotheses are kept distinct. This module is not
a physical code-spread theorem.
-/

namespace FTQCLean.AharonovBenOr

/-- Before adding fault number `i+1` there are `i` earlier faults.
If each fault contributes at most `spread` additional disturbed wires
and the starting deviation is at most `q/2` wires, the additive accounting
leaves room for that fault under the published lemma's budget. -/
theorem additive_spread_room {q k spread i : Nat}
    (hbudget : 2 * (k * spread) ≤ q) (hi : i < k) :
    q / 2 + i * spread + spread ≤ q := by
  have hk : k * spread ≤ q / 2 := by omega
  have h := Nat.mul_le_mul_right spread (Nat.succ_le_of_lt hi)
  rw [Nat.succ_mul] at h
  omega

/-- With the literal spread premise of the publication, a sufficient
budget instead counts the incoming deviation in units multiplied by
`spread`. This is strictly stronger in general. -/
theorem literal_spread_room {q f k spread i : Nat}
    (hbudget : (f + k) * spread ≤ q) (hi : i < k) :
    (f + i) * spread + spread ≤ q := by
  calc
    (f + i) * spread + spread = (f + (i + 1)) * spread := by
      rw [← Nat.succ_mul]; rfl
    _ ≤ (f + k) * spread :=
      Nat.mul_le_mul_right spread (Nat.add_le_add_left (Nat.succ_le_of_lt hi) f)
    _ ≤ q := hbudget

/-- Nondegenerate parameters where the published Lemma 9 hypothesis
does not entail the literal Definition 17 premise before the first fault. -/
theorem published_budget_not_sufficient :
    ∃ (q k spread i : Nat), 0 < k ∧ 1 < spread ∧ 2 * (k * spread) ≤ q ∧
      i < k ∧ q < (q / 2 + i) * spread + spread :=
  ⟨4, 1, 2, 0, by decide⟩

end FTQCLean.AharonovBenOr
