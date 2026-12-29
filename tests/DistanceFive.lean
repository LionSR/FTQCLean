/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.Qudit.TwoErrorScaling
import FTQCLean.Quantum.Code.Qudit.RedundancyCheck

/-!
# Finite prices for correcting any two qubit errors

Compare packing, the guaranteed stabilizer rank, the previous
split power-check cost, and the projective volume bound. The
packing floor applies even to nonadditive subspace codes.
-/

open QCode QCode.Redundancy QCode.PowerChecks StabCode

namespace DistanceFiveTests

def Prices (n floor rank shared projective : ℕ) : Prop :=
  floor ≤ optimal 2 n 2 ∧ optimal 2 n 2 ≤ leastRank n 5 ∧ leastRank n 5 ≤ rank ∧
    splitCost 2 n 2 = shared ∧ sufficient 2 n 2 = projective ∧
    ∃ S : StabCode (Fin n), S.numLogical = n - rank ∧ S.DistGE 5

theorem test {n floor rank shared projective : ℕ} (hn : rank ≤ n)
    (hv : check 2 n 2 floor projective) (hs : splitCost 2 n 2 = shared)
    (hr : leastRank n 5 ≤ rank) : Prices n floor rank shared projective := by
  have hc := checked Nat.prime_two.isPrimePow hv
  exact ⟨hc.2.2.1, optimal_le_leastRank n 2, hr, hs, hc.2.1, leastRank_iff.mp (by omega)⟩

theorem dyadic {s : ℕ} (hs : 8 ≤ s) :
    leastRank (2 ^ s) 5 ≤ 2 * circleDegree s := leastRank_five_dyadic hs

example : Prices 256 19 22 26 34 :=
  test (by decide) (by decide +kernel) (by decide +kernel) (dyadic (s := 8) (by decide))

example : Prices 512 21 22 32 38 :=
  test (by decide) (by decide +kernel) (by decide +kernel) (dyadic (s := 9) (by decide))

example : Prices 1024 23 26 32 42 :=
  test (by decide) (by decide +kernel) (by decide +kernel) (dyadic (s := 10) (by decide))

example : Prices 2048 25 26 38 46 :=
  test (by decide) (by decide +kernel) (by decide +kernel) (dyadic (s := 11) (by decide))

example : Prices 8192 29 30 44 54 :=
  test (by decide) (by decide +kernel) (by decide +kernel) (dyadic (s := 13) (by decide))

example : Prices 500000 41 42 62 78 :=
  test (by decide) (by decide +kernel) (by decide +kernel)
    (leastRank_five_circle (m := 21) (by decide) (by decide) (by decide))

example : Prices 1000000 43 46 62 82 :=
  test (by decide) (by decide +kernel) (by decide +kernel)
    (leastRank_five_circle (m := 23) (by decide) (by decide) (by decide))

example : Prices 1000001 43 47 63 82 :=
  test (by decide) (by decide +kernel) (by decide +kernel)
    (leastRank_five_circle (m := 23) (by decide) (by decide) (by decide))

example : Prices 1000000000000 82 86 122 162 :=
  test (by decide) (by decide +kernel) (by decide +kernel)
    (leastRank_five_circle (m := 43) (by decide) (by decide) (by decide))

end DistanceFiveTests
