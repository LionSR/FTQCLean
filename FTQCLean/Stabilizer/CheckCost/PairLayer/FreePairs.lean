/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.PairLayer.LayerAlternative
import FTQCLean.Stabilizer.CheckCost.Priority.Fill

/-!
# A linear number of protected pairs at no extra rank

A new finite result for every even length in the top third of
each dyadic interval from 18 bits onward. In this regime the
optimal single-error rank already permits at least `n/600`
protected pairs, including every labeling. At powers of two
no code of that rank can protect as many as `n/9` such pairs.
The constants are explicit sufficient and necessary bounds.
-/

open Finset

namespace StabCode

variable {n s m b : ℕ}

/-- Select the largest usable odd degree. -/
theorem free_degree (hs : 18 ≤ s) : ∃ m, Odd m ∧ 9 ≤ m ∧ 2 * m ≤ s ∧ s ≤ 2 * m + 3 := by
  exact ⟨2 * ((s - 2) / 4) + 1, ⟨_, rfl⟩, by omega, by omega, by omega⟩

theorem circleFill_pairs (hm : 9 ≤ m) (hs : s ≤ 2 * m + 3) :
    2 ^ s ≤ 600 * (circleFill m).choose 2 := by
  have hw := Nat.pow_le_pow_right (by decide : 0 < 2) hs
  rw [pow_add, mul_comm 2 m, pow_mul, show 2 ^ 3 = 8 by rfl] at hw
  obtain ⟨ha, _, hb⟩ := circleFill_bounds hm
  have hc := Nat.pow_le_pow_left hb 2
  rw [Nat.choose_two_right, Nat.mul_sub, mul_one]
  have ht : 8 * (6 * (circleFill m + 1)) ^ 2 ≤
      300 * (circleFill m * circleFill m - circleFill m - 1) := by
    have hl := Nat.mul_le_mul_left (circleFill m) ha
    have hh : 1 ≤ circleFill m * circleFill m - circleFill m := by omega
    rw [Nat.mul_sub, Nat.mul_sub]
    apply Nat.le_sub_of_add_le
    apply Nat.le_sub_of_add_le
    nlinarith
  omega

/-- Exact optimum as long as the chosen circle covers the
requested pair count. No restriction on the converse graph. -/
theorem layerRank_free_circle (hm : Odd m) (hl : 9 ≤ m) (hs : 2 * m ≤ s)
    (hn : n ≤ 2 ^ s) (he : 2 ∣ n) (hf : 2 ^ (s + 1) ≤ 3 * n)
    (hb : b ≤ (circleFill m).choose 2) : layerRank n 1 b = s + 2 := by
  rw [pow_succ] at hf
  have hp : 512 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide : 0 < 2) hl
  have hu : 2 ^ m ≤ 2 ^ s := Nat.pow_le_pow_right (by decide) (by omega)
  have hw : (2 ^ m + 1) / 3 + 6 ≤ n := by omega
  have ha := (circleFill_bounds hl).2.1
  have hh := layerRank_fill hm hl (by omega : 6 ≤ s) he hn hw hb
  have ht := layerRank_single_price (by omega : 9 ≤ n)
    (hb.trans (Nat.choose_le_choose 2 (by omega)))
  by_contra h
  have hv : layerRank n 1 b ≤ s + 1 := by omega
  have := Nat.pow_le_pow_right (by decide : 0 < 2) hv
  rw [pow_succ 2 s] at this
  omega

/-- A linear pair count for the cost of correcting singles. -/
theorem layerRank_free (hs : 18 ≤ s) (hn : n ≤ 2 ^ s) (he : 2 ∣ n)
    (hf : 2 ^ (s + 1) ≤ 3 * n) (hb : 600 * b ≤ n) : layerRank n 1 b = s + 2 := by
  obtain ⟨m, hm, hl, ha, hu⟩ := free_degree hs
  have := circleFill_pairs hl hu
  exact layerRank_free_circle hm hl ha hn he hf (by omega)

theorem leastRank_top_third (hs : 18 ≤ s) (hn : n ≤ 2 ^ s) (he : 2 ∣ n)
    (hf : 2 ^ (s + 1) ≤ 3 * n) : leastRank n 3 = s + 2 := by
  rw [← layerRank_zero n 1]
  exact layerRank_free hs hn he hf (by omega)

/-- Matching linear order at powers of two, with explicit
constants on both sides of the optimum. -/
theorem layerRank_dyadic (hs : 18 ≤ s) :
    (600 * b ≤ 2 ^ s → layerRank (2 ^ s) 1 b = s + 2) ∧
    (b ≤ (2 ^ s).choose 2 → layerRank (2 ^ s) 1 b ≤ s + 2 → 9 * b < 2 ^ s) := by
  have hl : 32 ≤ 2 ^ s := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 5 ≤ s)
  refine ⟨layerRank_free hs le_rfl (dvd_pow_self _ (by omega)) (by rw [pow_succ]; omega), ?_⟩
  intro hb hr
  have hx : 2 ^ (s + 2) = 2 ^ s * 4 := by rw [pow_add]; rfl
  have := layerRank_needed (by omega : 9 ≤ 2 ^ s) hb (by omega) hr
  omega

end StabCode
