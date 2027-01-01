/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.DistanceFour.TripleBoxes
import FTQCLean.Binary.Tricolor.Tables

/-!
# Distance four at one and a half checks per address bit

An explicit family from the six-bit matching of size sixteen.
For every `t ≥ 3` and every multiple of eight up to `16ᵗ`, use
at most `6t+2` independent checks. A separate lifting lemma takes
any binary tri-colored matching to a code with eight more checks
and up to eight times as many sites.
-/

open F2.Tricolor

namespace StabCode

variable {n m r t : ℕ}

/-- A general-purpose matching-to-stabilizer reduction.
Every multiple of eight up to the stated capacity works. -/
theorem four_matching (h : Size m r) (hn : n ≤ 8 * m) (hd : 8 ∣ n) :
    ∃ S : StabCode (Fin n), S.rank ≤ r + 8 ∧ S.DistGE 4 := by
  obtain ⟨S, hs, ht⟩ := four_boxes (a := 1) (b := 1) (c := m)
    two two (two.prod h) (by omega : n ≤ _) hd
  exact ⟨S, by omega, ht⟩

/-- Two sixteen-symbol factors and a final arbitrary even factor. -/
theorem four_slab (h : Size (2 * m) r) (hn : n ≤ 256 * (2 * m)) (hd : 8 ∣ n) :
    ∃ S : StabCode (Fin n), S.rank ≤ r + 14 ∧ S.DistGE 4 := by
  obtain ⟨S, hs, ht⟩ := four_boxes (a := 8) (b := 8) sixteen sixteen h hn hd
  exact ⟨S, by omega, ht⟩

/-- The power family. Taking `n = 2^(4t)` uses at most
`(3/2) log₂ n + 2` independent checks. -/
theorem four_sixteen (ht : 3 ≤ t) (hn : n ≤ 16 ^ t) (hd : 8 ∣ n) :
    ∃ S : StabCode (Fin n), S.rank ≤ 6 * t + 2 ∧ S.DistGE 4 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
  have he : Size (2 * (8 * 16 ^ k)) (6 * (k + 1)) := by
    rw [← mul_assoc, show 2 * 8 = 16 by decide, ← pow_succ']
    exact sixteen.power _
  rw [pow_add] at hn
  obtain ⟨S, hs, hv⟩ := four_slab he (n := n) (by norm_num [← mul_assoc] at hn ⊢; exact hn) hd
  exact ⟨S, by omega, hv⟩

/-- Interpolate the powers using up to three additional two-bit
factors. The integer bound is uniform in the address length. -/
theorem four_grid (ht : 9 ≤ t) (hn : n ≤ 2 ^ t) (hd : 8 ∣ n) :
    ∃ S : StabCode (Fin n), 2 * S.rank ≤ 3 * t + 7 ∧ S.DistGE 4 := by
  let k := t - 8
  have he := (sixteen.power (k / 4)).prod (two.power (k % 4))
  have hm : Size (2 ^ k) (6 * (k / 4) + 2 * (k % 4)) := by
    convert he using 1
    rw [show (16 : ℕ) = 2 ^ 4 from rfl, ← pow_mul, ← pow_add, Nat.div_add_mod]
  have hh : n ≤ 256 * 2 ^ k := by
    rw [show (256 : ℕ) = 2 ^ 8 by decide, ← pow_add, show 8 + k = t by unfold k; omega]
    exact hn
  have hk : 2 ^ k = 2 * 2 ^ (k - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (by unfold k; omega)]
  rw [hk] at hm hh
  obtain ⟨S, hs, hv⟩ := four_slab hm hh hd
  exact ⟨S, by unfold k at hs; omega, hv⟩

end StabCode
