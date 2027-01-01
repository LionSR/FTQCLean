/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.TripartiteLatin.Premium.UnequalRound
import FTQCLean.Stabilizer.CheckCost.TripartiteLatin.Construction.Fit

/-!
# Capacity of the shorter outer part

Moving `2h` vertices from the first class to the second one
decreases two of the available rectangles. The rounded third
class has enough margin even at the largest balanced payload.
-/

namespace Symp.Checks.TripartiteLatin

/-- After the two roundings, `d` slots remain on each list.
The correction also uses `n` squares of order two. -/
structure UnequalFit (k b x l w a h q d n : ℕ) : Prop extends UnequalRound k b x l w a h where
  capacity : q ≤ (l - h) * min (l + h) a
  count : x * (l + 2 * a + 1) + d = w + 6 * q + 2 * h ^ 2
  payload : k + 2 * w = b ^ 2 + 4 * q + (3 + 3 * (d % 2) + 5 * n)
  reserve : 29 ≤ d
  remaining : d ≤ 60 + 4 * h
  squares : n ≤ 3

namespace UnequalRound

variable {k b x l w a h q g : ℕ} (p : UnequalRound k b x l w a h)
include p

theorem width : 2 + h ≤ l := by
  have := p.margin
  have := p.size
  have := p.even
  have := p.small
  omega

private theorem capacity (hp : k + 2 * w = b ^ 2 + 4 * q + g) :
    q ≤ (l - h) * min (l + h) a := by
  have hk : 42 * q ≤ area k b + 7 * x := by
    obtain ⟨ht, hf, _⟩ := p.eqns
    have := p.balanced
    have := p.lists
    omega
  have hs := p.size
  have ha := p.margin
  have hb := p.small
  have hl : 2 * (l - h) + 2 * h = x := by have := p.even; omega
  rcases min_choice (l + h) a with he | he <;> rw [he]
  · have ht : 7 * area k b < (8 * x + 1) ^ 2 :=
      (Nat.lt_succ_sqrt' _).trans_le (Nat.pow_le_pow_left (Nat.add_le_add_right p.wide 1) 2)
    have he : 4 * ((l - h) * (l + h)) + 4 * h ^ 2 = x ^ 2 := by
      nlinarith only [congrArg (· ^ 2) hl, congrArg ((l - h) * ·) p.even,
        congrArg ((l - h) * ·) hl]
    nlinarith only [hk, hs, ht, he, Nat.mul_le_mul_right x hs,
      Nat.pow_le_pow_left (show 15 * h ≤ x by omega) 2]
  nlinarith only [hk, hs, p.close, congrArg (· * a) hl, Nat.mul_le_mul_left x ha,
    Nat.mul_le_mul_left h hb, Nat.mul_le_mul_left h hs, Nat.zero_le (h ^ 2), Nat.zero_le h]

private theorem space (hp : k + 2 * w = b ^ 2 + 4 * q + g)
    (hg : 3 ≤ g) (hu : g ≤ 21) :
    ∃ d, x * (l + 2 * a + 1) + d = w + 6 * q + 2 * h ^ 2 ∧
      29 ≤ d ∧ d ≤ 60 + 4 * h := by
  let z := x * (l + 2 * a + 1)
  have he : 6 * z = 3 * x ^ 2 + 12 * x * a + 6 * x := by
    unfold z
    nlinarith only [congrArg (x * ·) p.even]
  obtain ⟨ht, hf, _⟩ := p.eqns
  have := p.room
  have := p.close
  have := p.lists
  refine ⟨w + 6 * q + 2 * h ^ 2 - z, ?_⟩
  change z + _ = _ ∧ _
  omega

theorem fit : ∃ q d n, UnequalFit k b x l w a h q d n := by
  have := p.size
  obtain ⟨q, n, hp, hn⟩ := p.toRange.residue p.lists (by omega)
  obtain ⟨d, he, hd, hu⟩ := p.space hp (by omega) (by omega)
  have hm : d % 2 = w % 2 := by
    rw [p.even, mul_assoc] at he
    omega
  exact ⟨q, d, n, p, p.capacity hp, he, by rwa [hm], hd, hu, hn⟩

end UnequalRound

end Symp.Checks.TripartiteLatin
