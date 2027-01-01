/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Memory.CheckBudget.Grid

/-!
# Certified whole-run block sizes under local-stochastic Pauli faults

Every check is a proof about the actual reliability predicate.
The block assignment can repeat a block, use separate blocks, or do
both. Only the number of block-rounds matters for these bounds.
-/

open StabCode StabCode.Memory IsLocalStochastic.Count QCode.PowerChecks Finset

namespace MemorySizingTests

variable {J B : Type*} [Fintype J] [DecidableEq J] [Nonempty J] [DecidableEq B]

/-- A trillion block-rounds and 988 logical qubits per block.
The converse includes degenerate codes and full-history decoders. -/
theorem trillion (block : J → B) (hJ : Fintype.card J = 10 ^ 12) :
    IsLeast {n : ℕ | Stores n 988 block (1 / 10 ^ 16) (1 / 2 ^ 40)} 1000 := by
  apply exact_single (m := 10) block <;> norm_num [hJ,Nat.choose_two_right]

/-- A smaller block under stronger individual faults. -/
theorem short (block : J → B) (hJ : Fintype.card J = 1) :
    IsLeast {n : ℕ | Stores n 87 block (1 / 12500) (1 / 2 ^ 15)} 96 := by
  apply exact_single (m := 7) block <;> norm_num [hJ,Nat.choose_two_right]

private theorem choose_fast (n k : ℕ) (hk : 0 < k.factorial) :
    n.choose k = n.descFactorial k / k.factorial := by
  rw [Nat.descFactorial_eq_factorial_mul_choose,Nat.mul_div_cancel_left _ hk]

private theorem four : (1024 : ℕ).choose 4 = 45545029376 := by
  rw [choose_fast _ _ (Nat.factorial_pos _)]
  decide +kernel

private theorem three : 2 ^ 32 < QCode.volume 3 994 := by
  simp only [QCode.volume,sum_range_succ,sum_range_zero,choose_fast _ _ (Nat.factorial_pos _)]
  decide +kernel

/-- 982 logical qubits with an error budget small enough to force
correction of all triples. The check counts differ by at most nine. -/
theorem triples (block : J → B) (hJ : Fintype.card J = 10 ^ 25) :
    Stores 1024 982 block (1 / 10 ^ 12) (1 / 2 ^ 40) ∧
    ∀ n, Stores n 982 block (1 / 10 ^ 12) (1 / 2 ^ 40) → 1015 ≤ n := by
  constructor
  · have h : ∃ S : StabCode (Fin 1024), S.rank ≤ 42 ∧ S.DistGE 7 :=
      power_grid (r := 2) (m := 10) (t := 3) (d := 5) (by decide) (by decide)
        (by decide +kernel) (by decide) (by decide) (by decide)
    refine stores_of_checks (s := 3) h (by decide) (by decide) (by norm_num) (by norm_num) ?_
    apply (mul_le_mul_of_nonneg_left
      (sharp_le_choose (by decide : 4 ≤ 1024) (by norm_num : (0 : ℝ) ≤ 1 / 10 ^ 12)
        (by norm_num)) (Nat.cast_nonneg _)).trans
    norm_num [four,hJ]
  intro n hs
  obtain ⟨hn,hv⟩ := hs.packing (s := 3) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [hJ])
  have h : QCode.volume 3 994 ≤ QCode.volume 3 n :=
    sum_le_sum fun i _ => Nat.mul_le_mul_left _ (Nat.choose_le_choose _ (by omega))
  have h' := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    (three.trans_le (h.trans hv))
  omega

end MemorySizingTests
