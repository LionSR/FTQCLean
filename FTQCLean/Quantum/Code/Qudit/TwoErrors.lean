/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.Qudit.RedundancyBounds
import FTQCLean.Stabilizer.CheckCost.DistanceFour.DistanceFiveSpace
import FTQCLean.Stabilizer.Hilbert.Detection

/-!
# Sharp leading redundancy for two arbitrary qubit errors

New consequence of the norm-one circle construction and the
quantum Hamming bound. The optimization includes *all* subspace
codes with whole logical qubits, and the upper bound uses only
stabilizers. For `s = ⌈log₂ n⌉` and `n ≥ 8192` both optima lie
between `2s+1` and `2s+7`, with sharper parity-dependent bounds.
-/

open Module Finset

namespace QCode.Redundancy

variable {n t : ℕ}

/-- A binary stabilizer budget is also a budget in the unrestricted
Hilbert-space optimization. -/
theorem optimal_le_leastRank (n t : ℕ) : optimal 2 n t ≤ StabCode.leastRank n (2 * t + 1) := by
  obtain ⟨S, hs, hd⟩ := StabCode.leastRank_attained n (2 * t + 1)
  have hk := S.rank_add_numLogical
  rw [Fintype.card_fin] at hk
  have hf : Feasible 2 n S.numLogical t :=
    (S.hasParams_codeSpace hd).of_card_le (Y := fun _ : Fin n => Fin 2)
      (by simp [F2, ZMod.card])
  exact (minimal (by omega) hf).trans (by omega)

/-- The exact two-error ball. -/
theorem volume_two (n : ℕ) : quditVolume 2 2 n = 1 + 3 * n + 9 * n.choose 2 := by
  norm_num [quditVolume, sum_range_succ]

theorem four_sq_le_volume (n : ℕ) : 4 * n ^ 2 ≤ quditVolume 2 2 n := by
  rw [volume_two]
  apply Nat.cast_le (α := ℝ) |>.mp
  push_cast
  rw [Nat.cast_choose_two]
  rcases lt_or_ge n 2 with hn | hn
  · interval_cases n <;> norm_num
  have h : (2 : ℝ) ≤ n := by exact_mod_cast hn
  nlinarith

/-- Packing needs more than twice the rounded-up address length. -/
theorem packing_two (hn : 1 < n) : 2 * Nat.clog 2 n + 1 ≤ packing 2 n 2 := by
  apply (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr
  have hp := Nat.pow_pred_clog_lt_self 2 hn
  have hs := Nat.clog_pos (by decide : 1 < 2) hn
  have ht : 2 ^ Nat.clog 2 n < 2 * n := by
    conv_lhs => rw [← Nat.succ_pred_eq_of_pos hs, pow_succ']
    exact Nat.mul_lt_mul_of_pos_left hp (by decide)
  rw [mul_comm 2 (Nat.clog 2 n), pow_mul]
  exact (Nat.pow_lt_pow_left ht (by decide : 2 ≠ 0)).trans_le
    (by rw [mul_pow]; exact four_sq_le_volume n)

private theorem two_clog (hn : 7 ≤ n) : 2 * Nat.clog 2 n + 1 ≤ n := by
  have h : ∀ s : ℕ, 3 ≤ s → 2 * (s + 1) ≤ 2 ^ s := by
    intro s hs
    induction s, hs using Nat.le_induction with
    | base => decide
    | succ s _ ih => rw [pow_succ]; omega
  rcases lt_or_ge (Nat.clog 2 n) 4 with hs | hs
  · omega
  have hp := Nat.pow_pred_clog_lt_self 2 (show 1 < n by omega)
  rw [Nat.pred_eq_sub_one] at hp
  have := h (Nat.clog 2 n - 1) (by omega)
  omega

theorem two_lower (hn : 7 ≤ n) : 2 * Nat.clog 2 n + 1 ≤ optimal 2 n 2 :=
  le_trans (le_min (two_clog hn) (le_max_of_le_right (packing_two (by omega))))
    (lower (by decide) n 2)

/-- Joint finite bound. Neither degeneracy nor departure from the
stabilizer class can reduce the guaranteed cost by more than six
checks compared with the explicit existence bound. -/
theorem two_band (hn : 8192 ≤ n) :
    2 * Nat.clog 2 n + 1 ≤ optimal 2 n 2 ∧
    optimal 2 n 2 ≤ StabCode.leastRank n 5 ∧
    StabCode.leastRank n 5 ≤ 2 * Nat.clog 2 n + 7 :=
  ⟨two_lower (by omega), optimal_le_leastRank n 2, StabCode.leastRank_five_linear hn⟩

/-- At powers of two, the integer packing cost is `2s+3`. -/
theorem packing_two_dyadic {s : ℕ} (hs : 4 ≤ s) :
    packing 2 (2 ^ s) 2 = 2 * s + 3 := by
  have hn : 16 ≤ 2 ^ s := Nat.pow_le_pow_right (by decide : 0 < 2) hs
  apply le_antisymm
  · apply Nat.clog_le_of_le_pow
    rw [pow_add, mul_comm 2 s, pow_mul, volume_two]
    apply Nat.cast_le (α := ℝ) |>.mp
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_choose_two]
    push_cast
    have hh : (16 : ℝ) ≤ 2 ^ s := by exact_mod_cast hn
    nlinarith
  apply (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr
  rw [pow_add, mul_comm 2 s, pow_mul, volume_two]
  apply Nat.cast_lt (α := ℝ) |>.mp
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_choose_two]
  push_cast
  have hh : (16 : ℝ) ≤ 2 ^ s := by exact_mod_cast hn
  nlinarith

theorem two_dyadic_lower {s : ℕ} (hs : 4 ≤ s) :
    2 * s + 3 ≤ optimal 2 (2 ^ s) 2 := by
  apply le_trans _ (lower (q := 2) (by decide) (2 ^ s) 2)
  apply le_min
  · induction s, hs using Nat.le_induction with
    | base => decide
    | succ s hs ih =>
      rw [pow_succ]
      omega
  apply le_max_of_le_right
  exact (packing_two_dyadic hs).ge

theorem two_dyadic {s : ℕ} (hs : 8 ≤ s) :
    2 * s + 3 ≤ optimal 2 (2 ^ s) 2 ∧
    optimal 2 (2 ^ s) 2 ≤ StabCode.leastRank (2 ^ s) 5 ∧
    StabCode.leastRank (2 ^ s) 5 ≤ 2 * s + 4 + 2 * ((s + 1) % 2) := by
  refine ⟨two_dyadic_lower (by omega), optimal_le_leastRank _ 2, ?_⟩
  have := StabCode.leastRank_five_dyadic hs
  unfold StabCode.circleDegree at this
  omega

end QCode.Redundancy
