/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Memory.BlockSize.PerfectSize

/-!
# An exact storage lifetime with twelve extra qubits

At 1,353 logical qubits and a ceiling of 1,365 physical sites,
the 10,742nd block-round exceeds the budget under adversarial
local-stochastic faults. This optimizes over all stabilizer codes
and all decoders in the memory model.
-/

open StabCode.Memory IsLocalStochastic

namespace MemoryPerfectTests

variable {J B : Type*} [Fintype J] [DecidableEq J] [Nonempty J] [DecidableEq B]

theorem lifetime (block : J → B) :
    (∃ n ≤ 1365, Stores n 1353 block (1 / 10 ^ 8) (1 / 10 ^ 6)) ↔
      Fintype.card J ≤ 10741 := by
  rw [within_iff_perfect (r := 6) (by decide) (by decide) (by decide)
    (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num [Nat.choose_two_right])]
  have h : (Fintype.card J : ℝ) * 930930 ≤ 10 ^ 10 ↔ Fintype.card J ≤ 10741 := by
    norm_cast
    omega
  rw [← h]
  norm_num [Nat.choose_two_right]
  constructor <;> intro hh <;> linarith

/-- Midway through the high-rate branch, the exact price is
strictly less than the union bound over pairs. -/
theorem high_rate : pairPrice 1365 (1 / 1000) = 273 / 400 := by
  norm_num [pairPrice, Nat.choose_two_right, min_def]

end MemoryPerfectTests
