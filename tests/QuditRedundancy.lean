/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.Qudit.RedundancyCheck

/-!
# Whole-register budgets, checked by kernel reduction

The lower endpoints exclude every code, while the upper endpoints
give existential guarantees with a finite-field stabilizer proof.
-/

open QCode QCode.Redundancy

namespace RedundancyTest

private theorem three : IsPrimePow 3 := (by decide : Nat.Prime 3).isPrimePow
private theorem two : IsPrimePow 2 := Nat.prime_two.isPrimePow
private theorem four : IsPrimePow 4 := (isPrimePow_nat_iff _).mpr ⟨2,2,Nat.prime_two,by decide,rfl⟩

example : packing 3 100 3 = 17 ∧ sufficient 3 100 3 = 30 ∧
    17 ≤ optimal 3 100 3 ∧ optimal 3 100 3 ≤ 30 ∧ Feasible 3 100 70 3 :=
  checked (n := 100) (t := 3) (r := 17) (u := 30) three (by decide +kernel)

-- The old volume test at the same parameters needs 31 registers.
example : 3 ^ 30 < quditVolume 3 6 100 ∧ quditVolume 3 6 100 ≤ 3 ^ 31 := by
  rw [show quditVolume 3 6 100 = (count 3 100 6).2 by rw [count_eq]]
  decide +kernel

example : packing 2 1024 16 = 141 ∧ sufficient 2 1024 16 = 253 ∧
    141 ≤ optimal 2 1024 16 ∧ optimal 2 1024 16 ≤ 253 ∧ Feasible 2 1024 771 16 :=
  checked (n := 1024) (t := 16) (r := 141) (u := 253) two (by decide +kernel)

example : packing 4 1024 16 = 90 ∧ sufficient 4 1024 16 = 163 ∧
    90 ≤ optimal 4 1024 16 ∧ optimal 4 1024 16 ≤ 163 ∧ Feasible 4 1024 861 16 :=
  checked (n := 1024) (t := 16) (r := 90) (u := 163) four (by decide +kernel)

example : packing 3 10000 100 = 697 ∧ sufficient 3 10000 100 = 1268 ∧
    697 ≤ optimal 3 10000 100 ∧ optimal 3 10000 100 ≤ 1268 ∧ Feasible 3 10000 8732 100 :=
  checked (n := 10000) (t := 100) (r := 697) (u := 1268) three (by decide +kernel)

end RedundancyTest
