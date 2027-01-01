/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Readout.Bounds.AllDeadlines
import FTQCLean.FT.Readout.Bounds.PackedQuote
import FTQCLean.FT.Memory.MandatoryAnswer.NearPrice
import FTQCLean.FT.Readout.Bounds.PackedPeak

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

example : leastWeight 699048 699027 = 524286 ∧ leastDegree 699048 699027 = 20 ∧
    Caps 699048 699027 20 524286 :=
  seven_peaks seven (by decide)

example : leastDegree 40 33 = 6 := (seven_peaks small (by decide)).2.1

example : leastDegree 8 3 = 4 :=
  (seven_peaks (n := 8) (r := 5) (w := 6) (by decide +kernel) (by decide)).2.1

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

theorem fastest : CriticalTest 1398101 22 1048576 49152 37 := by decide +kernel

/-- Even unlimited additional width cannot improve this clock. -/
example {A : ℕ} (ha : 1081344 ≤ A) : leastDepth 1398101 1398079 A = 37 :=
  fastest.fastest full (by decide) (by decide +kernel) (by decide +kernel) ha

example : packedQuote 1398101 37 = some (1081344, 24149994) := by decide +kernel
example : packedQuote 699048 35 = some (543270, 11553255) := by decide +kernel

example {A G : ℕ} : Direct 1398101 1398079 A G 37 ↔ 1081344 ≤ A ∧ 24149994 ≤ G :=
  packedQuote_spec (n := 1398101) (T := 37) (a := 1081344) (g := 24149994)
    (by decide +kernel)

example {A G : ℕ} : Direct 699048 699027 A G 35 ↔ 543270 ≤ A ∧ 11553255 ≤ G :=
  packedQuote_spec (n := 699048) (T := 35) (a := 543270) (g := 11553255)
    (by decide +kernel)

theorem fullRange : DeadlineRange 1398101 22 1048576 37 3 := by decide +kernel

/-- Every triple of budgets, including impossible deadlines and
arbitrarily narrow or wide control registers. -/
example {A G T : ℕ} : Direct 1398101 1398079 A G T ↔
    37 ≤ T ∧ (rowPrice 22 1048576 T).1 ≤ A ∧ (rowPrice 22 1048576 T).2 ≤ G :=
  perfect_deadlines (q := 15) fullRange full (by decide) (by decide)

example : PackedWeight.peakCount 21 = 9627 := by decide +kernel
example : PivotTest 699048 21 524286 27307 34 := by decide +kernel
example : packedQuote 699048 34 = some (573447, 11583432) := by decide +kernel

theorem sevenRange : DeadlineRange 699048 21 524286 34 4 := by decide +kernel

example {T : ℕ} (ht : 34 ≤ T) :
    leastControls 699048 699027 T = (rowPrice 21 524286 T).1 ∧
      leastGatesAt 699048 699027 T = (rowPrice 21 524286 T).2 :=
  sevenRange.prices seven ht

example {A G T : ℕ} : Direct 699048 699027 A G T ↔
    34 ≤ T ∧ (rowPrice 21 524286 T).1 ≤ A ∧ (rowPrice 21 524286 T).2 ≤ G :=
  all_deadlines (q := 14) (d := 20) sevenRange seven (by decide) (by decide +kernel) (by decide)

end SingleNearTests
