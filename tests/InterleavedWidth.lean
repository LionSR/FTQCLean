/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.Hamming.InterleavedBicycle

/-! Exact optima for several finite budgets. -/

open CSSCode CSSCode.Width

-- The smaller block on the curve is optimal even just before the next jump.
example : IsGreatest (rates 16 16 16 1048575) (38416 / 65536) := by
  have h := greatest_rate (m := 16) (a := 16) (b := 16) (N := 1048575)
    (by decide) (by decide) (by decide +kernel)
  change IsGreatest _ ((↑(38416 : ℕ) : ℝ) / ↑(65536 : ℕ)) at h
  push_cast at h
  exact h

example : InterleavedParameters 16 16 16 65536 38416 := by
  exact attainable (m := 16) (a := 16) (b := 16) (t := 4)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

example : InterleavedParameters 16 16 16 1048576 617400 := by
  exact attainable (m := 16) (a := 16) (b := 16) (t := 5)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

example : InterleavedParameters 16 16 16 16777216 9922500 := by
  exact attainable (m := 16) (a := 16) (b := 16) (t := 6)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

example : InterleavedParameters 16 16 16 268435456 159468750 := by
  exact attainable (m := 16) (a := 16) (b := 16) (t := 7)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

example : InterleavedParameters 16 16 16 4294967296 2562890625 :=
  parity_attains (by decide : 2 ≤ 16) 16 16

example {n k : ℕ} (hn : 0 < n) (h : (k : ℝ) / n = maxInterleavedRate 16 16 16) :
    4294967296 ≤ n :=
  Nat.le_of_dvd hn (length_dvd_of_optimal (by decide) hn h)

-- With 10-site components a distance-eight block can store 512 logical qubits.
example : InterleavedParameters 10 8 8 1000 512 :=
  mixed_attains (by decide) (by decide) 3 0 0 (by decide +kernel) (by decide +kernel)

example : InterleavedParameters 8 8 2 512 294 :=
  mixed_attains (by decide) (by decide) 1 2 0 (by decide +kernel) (by decide +kernel)

-- The first two Hamming layers use 105 physical qubits for 7 logical qubits.
example : Fintype.card (BinaryHamming.YKQubit 2) = 105 ∧
    (BinaryHamming.ykCode 2).toStabCode.numLogical = 7 ∧
    (BinaryHamming.ykCode 2).toStabCode.distance = 9 := by
  rw [BinaryHamming.card_ykCode, BinaryHamming.numLogical_ykCode, BinaryHamming.distance_ykCode]
  exact ⟨by decide, by decide, by norm_num⟩
