/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.Packets.PivotPerfect
import FTQCLean.Stabilizer.CheckCost.Redundancy.SingleSize

/-!
# Longest block at each one-error check budget

The two saturated families are exactly the longest possible codes
for their rank. At maximum payload, every one of these blocks is
also shortest for its number of logical qubits.
-/

namespace StabCode

variable {n r w : ℕ}

/-- The longest one-error block of rank `r` for `r ≥ 4`. -/
def packedLength (r : ℕ) := (2 ^ r - (if r % 2 = 0 then 1 else 8)) / 3

def packedWeight (r : ℕ) := (3 * packedLength r + 1) / 4

theorem packed_length (hp : PackedWeight n r w) : packedLength r = n := by
  unfold packedLength
  rcases hp.size with he | he
  · have := hp.full_rank he
    rw [ite_eq_left (by omega : r % 2 = 0)]
    omega
  have := hp.seven_rank he
  rw [ite_eq_right (by omega : r % 2 ≠ 0)]
  omega

/-- The formula always gives an admissible instance. -/
theorem packed_parameters (hr : 4 ≤ r) : PackedWeight (packedLength r) r (packedWeight r) := by
  have ht := Symp.Checks.Pivot.count (r / 2)
  have hl : 16 ≤ 2 ^ r := Nat.pow_le_pow_right (by decide : 0 < 2) hr
  refine ⟨?_, ?_, rfl⟩
  · unfold packedLength
    split
    · omega
    have : 32 ≤ 2 ^ r :=
      Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 5 ≤ r)
    omega
  unfold packedLength
  split
  · left
    have he : 2 ^ r = 4 ^ (r / 2) :=
      (congrArg (fun j => (2 : ℕ) ^ j) (show r = 2 * (r / 2) by omega)).trans (pow_mul _ _ _)
    omega
  right
  have he : 2 ^ r = 4 ^ (r / 2) * 2 := by
    conv_lhs => rw [show r = 2 * (r / 2) + 1 by omega, pow_succ, pow_mul]
    rfl
  omega

/-- No longer code, even a degenerate one, fits the rank budget. -/
theorem PackedWeight.longest (h : PackedWeight n r w) {m : ℕ} (hl : leastRank m 3 ≤ r) :
    m ≤ n := by
  by_contra! hm
  have hx := singleFits_of_leastRank (h.length.trans hm.le) hl
  rcases h.size with hh | hh
  · have := hx.volume
    omega
  rcases hx with he | he | he <;> omega

theorem packedLength_longest (hr : 4 ≤ r) :
    leastRank (packedLength r) 3 = r ∧ ∀ m, leastRank m 3 ≤ r → m ≤ packedLength r :=
  ⟨(packed_parameters hr).rank, fun _ => (packed_parameters hr).longest⟩

/-- No shorter code supplies the payload, even if the rank is
also allowed to change. -/
theorem PackedWeight.shortest (h : PackedWeight n r w) : singleSize (n - r) = n := by
  have hh := h.rank_le
  have hl := h.length
  refine (singleSize_le_iff.mpr (by rw [h.rank]; omega)).antisymm ?_
  by_contra! hm
  have hv := singleSize_le_iff.mp (show singleSize (n - r) ≤ n - 1 by omega)
  have hs := h.size
  by_cases hn : 5 ≤ n - 1
  · have ht := (singleFits_of_leastRank hn (le_refl _)).volume
    have hu := Nat.pow_le_pow_right (by decide : 0 < 2)
      (by omega : leastRank (n - 1) 3 + 1 ≤ r)
    rw [pow_succ] at hu
    omega
  have hr := h.rank_ge
  have he : r = 4 := by
    by_contra he
    have : 32 ≤ 2 ^ r :=
      Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 5 ≤ r)
    omega
  rw [leastRank_three, singleRank, ite_eq_left (by omega : n - 1 < 5)] at hv
  omega

end StabCode
