/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Readout.PackedQuote
import FTQCLean.FT.MemoryNearPrice
import FTQCLean.FT.Readout.PackedPeak

/-!
# Prices at full payload

Checks include the linear and quadratic branches of the exact
physical risk, a million time steps, and optimization of the
readout using the same length and payload.
-/

open StabCode StabCode.Memory PauliReadout IsLocalStochastic

namespace SingleNearTests

variable {B : Type*} [DecidableEq B] {ε : ℝ}

example (block : Fin 1 → B) (h : 0 ≤ ε) :
    (∃ m ≤ 40, Stores m 33 block (1 / 40) ε) ↔ 39 / 80 ≤ ε := by
  rw [within_near_iff (r := 7) (by decide) (by decide) rfl (by norm_num) (by norm_num) h]
  norm_num [pairPrice, Nat.choose_two_right]

example (block : Fin 1 → B) (h : 0 ≤ ε) :
    (∃ m ≤ 40, Stores m 33 block (1 / 32) ε) ↔ 5 / 8 ≤ ε := by
  rw [within_near_iff (r := 7) (by decide) (by decide) rfl (by norm_num) (by norm_num) h]
  norm_num [pairPrice, Nat.choose_two_right]

example (block : Fin 1000000 → B) (h : 0 ≤ ε) :
    (∃ m ≤ 699048, Stores m 699027 block (1 / 10000000000) ε) ↔
      61083425907 / 25000000000000 ≤ ε := by
  rw [within_near_iff (r := 21) (by decide) (by decide) rfl (by norm_num) (by norm_num) h]
  norm_num [pairPrice, Nat.choose_two_right]

theorem small : PackedWeight 40 7 30 := ⟨by decide, by decide, rfl⟩
theorem seven : PackedWeight 699048 21 524286 := ⟨by decide, by decide, rfl⟩
theorem full : PackedWeight 1398101 22 1048576 := ⟨by decide, by decide, rfl⟩

example : leastGates 40 33 7 = 210 := packed_gates small le_rfl

example : leastGates 699048 699027 699048 = 11010006 :=
  packed_gates seven (by decide)

example : leastWeight 699048 699027 = 524286 ∧ 20 ≤ leastDegree 699048 699027 ∧
    leastDegree 699048 699027 ≤ 21 :=
  packed_peaks seven (by decide) (by decide +kernel)

example : leastWeight 1398101 1398079 = 1048576 ∧ leastDegree 1398101 1398079 = 22 := by
  obtain ⟨hw, hl, hu⟩ := packed_peaks full (d := 22) (by decide) (by decide +kernel)
  exact ⟨hw, hu.antisymm hl⟩

example : Direct 699048 699027 21 11010006 524286 ∧
    leastDepth 699048 699027 21 = 524286 ∧ leastControls 699048 699027 524286 = 21 ∧
    leastGatesAt 699048 699027 524286 = 11010006 :=
  packed_serial seven (by decide) (by decide)

theorem roomSeven : SwitchRoom 699048 21 524286 22342 1 38 := by
  constructor <;> decide +kernel

example {A G : ℕ} : Direct 699048 699027 A G 38 ↔ 469182 ≤ A ∧ 11479167 ≤ G :=
  packed_iff seven roomSeven (by decide +kernel) (.inr ⟨15, by decide⟩)

example : leastDepth 699048 699027 469182 = 38 :=
  packed_time seven roomSeven (by decide +kernel) (.inr ⟨15, by decide⟩) le_rfl (by decide)

theorem roomFull : SwitchRoom 1398101 22 1048576 42741 1 40 := by
  constructor <;> decide +kernel

example {A G : ℕ} : Direct 1398101 1398079 A G 40 ↔ 940302 ≤ A ∧ 24008952 ≤ G :=
  packed_iff full roomFull (by decide +kernel) (.inr ⟨16, by decide⟩)

example : leastDepth 1398101 1398079 940302 = 40 :=
  packed_time full roomFull (by decide +kernel) (.inr ⟨16, by decide⟩) le_rfl (by decide)

example {A G T : ℕ} (h : Direct 1398101 1398079 A G T) : 37 ≤ T :=
  h.packed_delay full (d := 22) (q := 15) (by decide) (by decide +kernel) (by decide)

example : nearLifetime 699048 (1 / 10000000000) (1 / 100) = 4092763 := by
  decide +kernel

example : packedQuote 699048 38 = some (469182, 11479167) := by decide +kernel

example : packedQuote 1398101 40 = some (940302, 24008952) := by decide +kernel

end SingleNearTests
