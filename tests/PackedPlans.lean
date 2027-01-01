/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Memory.CheckBudget.PackedPlan

/-!
# Boundary and inversion checks for joint provisioning

Both sides of the rank cutoff, first ticks after a dyadic jump,
one wire or gate too few, and two simultaneous lifetime examples.
-/

open PauliReadout StabCode StabCode.Memory

namespace PackedPlanTests

theorem seven : PackedWeight 699048 21 524286 := by decide +kernel

example : packedLength 21 = 699048 ∧ singleSize 699027 = 699048 :=
  ⟨packed_length seven, seven.shortest⟩

example {m : ℕ} (hm : leastRank m 3 ≤ 21) : m ≤ 699048 := seven.longest hm

example : (firstClock 16, firstClock 17, firstClock 18, firstClock 19) = (26, 27, 29, 30) := by
  decide +kernel

example : (firstClock 63, firstClock 64, firstClock 65, firstClock 66) = (117, 120, 121, 123) := by
  decide +kernel

example {A G T : ℕ} :
    Direct 6148914691236517205 6148914691236517141 A G T ↔
      120 ≤ T ∧ (rowPrice 64 4611686018427387904 T).1 ≤ A ∧
        (rowPrice 64 4611686018427387904 T).2 ≤ G :=
  exact_budgets (packed_parameters (by decide : 4 ≤ 64)) (by decide)

example : rowPrice 64 4611686018427387904 120 =
    (4611686018427387904, 299759591197780213696) := by decide +kernel

example : fastestWith 21 524286 573447 11583432 = some 34 := by decide +kernel
example : fastestWith 21 524286 573446 11583432 = some 35 := by decide +kernel
example : fastestWith 21 524286 573447 11583431 = some 35 := by decide +kernel
example : fastestWith 21 524286 20 11583432 = none := by decide +kernel
example : fastestWith 21 524286 573447 11010005 = none := by decide +kernel
example : fastestWith 21 524286 21 11010006 = some 524286 := by decide +kernel
example : leastDepth 699048 699027 300952 = 51 := by
  exact (leastDepth_eq_layersAt seven (by decide) (by decide : 21 ≤ 300952)).trans
    (by decide +kernel)

example {G T : ℕ} : ¬ Direct 699048 699027 20 G T := by
  rw [fastestWith_spec seven (by decide)]
  simp [fastestWith]

example : rowPrice 21 524286 51 = (296289, 11306274) := by decide +kernel
example : rowPrice 21 524286 72 = (187131, 11197116) := by decide +kernel

variable {J B : Type*} [Fintype J] [DecidableEq J] [Nonempty J] [DecidableEq B]

/-- At most one million data and control wires in total. -/
example (block : J → B) {T : ℕ} :
    StoresDirect 699048 699027 300952 12000000 T block
      ((1 / 10000000000 : ℚ) : ℝ) ((1 / 100 : ℚ) : ℝ) ↔
      51 ≤ T ∧ Fintype.card J ≤ 4092763 := by
  rw [direct_lifetime_iff seven (by decide) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num), show fastestWith 21 524286 300952 12000000 = some 51 by decide +kernel,
    show nearLifetime 699048 (1 / 10000000000) (1 / 100) = 4092763 by decide +kernel]
  simp

/-- Reducing only the gate budget leaves the lifetime unchanged. -/
example (block : J → B) {T : ℕ} :
    StoresDirect 699048 699027 300952 11200000 T block
      ((1 / 10000000000 : ℚ) : ℝ) ((1 / 100 : ℚ) : ℝ) ↔
      72 ≤ T ∧ Fintype.card J ≤ 4092763 := by
  rw [direct_lifetime_iff seven (by decide) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num), show fastestWith 21 524286 300952 11200000 = some 72 by decide +kernel,
    show nearLifetime 699048 (1 / 10000000000) (1 / 100) = 4092763 by decide +kernel]
  simp

end PackedPlanTests
