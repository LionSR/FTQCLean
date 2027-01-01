/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.Redundancy.SingleExact

/-!
# Exact physical size for a one-error-correcting payload

A new inverse formula. Given `k > 0` logical qubits, put
`r = ⌈log₂(3k+13)⌉`. The exact minimum length is `k+r` or `k+r+1`.
A single evaluation of the numerical hole test decides between them.
No search over lengths or check matrices is required.
-/

namespace StabCode

variable {k n r : ℕ}

/-- Two consecutive candidates for the number of check rows. -/
def singleBase (k : ℕ) := Nat.clog 2 (3 * k + 13)

/-- The optimal length at the specified payload. -/
def singleSize (k : ℕ) :=
  if k = 0 then 0 else
    let r := singleBase k
    if SingleFits (k + r) r then k + r else k + r + 1

theorem singleBase_ge (k : ℕ) : 4 ≤ singleBase k := by
  have h : 3 * k + 13 ≤ 2 ^ singleBase k := Nat.le_pow_clog (by decide) _
  by_contra! hr
  have : 2 ^ singleBase k ≤ 8 :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (show singleBase k ≤ 3 by omega)
  omega

theorem singleBase_le (hk : 1 ≤ k) (hs : leastRank n 3 + k ≤ n) :
    singleBase k ≤ n - k := by
  have hn : 5 ≤ n := by
    by_contra! hn
    rw [leastRank_three, singleRank, ite_eq_left hn] at hs
    omega
  have ht := singleFits_of_leastRank hn (show leastRank n 3 ≤ n - k by omega)
  have := ht.necessary_rank hn
  exact (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr ((show 3 * k + 13 ≤ 3 * n + 1 by
    omega).trans ht.volume)

private theorem triple_slack (hr : 4 ≤ r) : 3 * r + 2 ≤ 2 ^ r := by
  induction r, hr using Nat.le_induction with
  | base => decide
  | succ r _ ih => rw [pow_succ]; omega

theorem singleBase_next (k : ℕ) : SingleFits (k + singleBase k + 1) (singleBase k + 1) := by
  have h : 3 * k + 13 ≤ 2 ^ singleBase k := Nat.le_pow_clog (by decide) _
  have := triple_slack (singleBase_ge k)
  right
  right
  rw [pow_succ]
  omega

theorem singleSize_bounds (hk : 1 ≤ k) :
    k + singleBase k ≤ singleSize k ∧ singleSize k ≤ k + singleBase k + 1 := by
  rw [singleSize, ite_eq_right (by omega : k ≠ 0)]
  dsimp only
  split <;> omega

/-- A code of the specified size exists, even for zero payload. -/
theorem singleSize_attained (k : ℕ) :
    leastRank (singleSize k) 3 + k ≤ singleSize k := by
  by_cases hk : k = 0
  · subst k
    simp [singleSize, leastRank_three, singleRank]
  have := singleBase_ge k
  rw [singleSize, ite_eq_right hk]
  dsimp only
  split
  · rename_i h
    have hi := (leastRank_three_iff (by omega : 5 ≤ k + singleBase k)).mpr h
    omega
  have hi := (leastRank_three_iff (by omega)).mpr (singleBase_next k)
  omega

/-- Exact optimization over the block size with the logical
payload fixed. -/
theorem singleSize_le_iff : singleSize k ≤ n ↔ leastRank n 3 + k ≤ n := by
  constructor
  · intro hn
    have := leastRank_pad (d := 3) hn
    have := singleSize_attained k
    omega
  intro hn
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [singleSize]
  have hr := singleBase_le hk hn
  obtain ⟨_, hu⟩ := singleSize_bounds hk
  by_cases he : k + singleBase k = n
  · subst n
    have := singleBase_ge k
    have hh := singleFits_of_leastRank (by omega : 5 ≤ k + singleBase k)
      (show leastRank (k + singleBase k) 3 ≤ singleBase k by omega)
    simp [singleSize, hk.ne', hh]
  omega

/-- Closed-form test for a distance-three stabilizer carrying `k`
logical qubits on a given number of sites. -/
theorem singleSize_iff :
    singleSize k ≤ n ↔ ∃ S : StabCode (Fin n), S.numLogical = k ∧ S.DistGE 3 := by
  rw [singleSize_le_iff, leastRank_iff]

theorem DistGE.singleSize_le {S : StabCode (Fin n)} (hd : S.DistGE 3)
    (hk : k ≤ S.numLogical) : singleSize k ≤ n :=
  singleSize_iff.mpr (hd.reduce hk)

end StabCode
