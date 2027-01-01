/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Codes.Steane.EC

/-!
# The finite checks of the error-correction fragment

The kernel evaluates the bit-mask simulation of the error-correction fragment
(`FTQCLean.Tower.Steane.ecOps`) on every single fault, in six ranges of locations, and checks
the reduced ECRP and ECCP conditions (`FTQCLean.Tower.Steane.branchOK`) for each; it also
checks the propagation of the basis errors of the input block and the fault-free conditions.

## Main statements

* `FTQCLean.Tower.Steane.branchOK_ec`: every single fault passes the checks.
* `FTQCLean.Tower.Steane.ecInputCheck_eq`, `FTQCLean.Tower.Steane.ecSmallCheck_eq`: the
  input and fault-free checks.
-/

namespace FTQCLean.Tower.Steane

open Reflect

/-- The check of the single faults at the positions `lo, …, lo + n - 1`. -/
def ecFaultCheckOn (lo n : ℕ) : Bool :=
  (List.range' lo n).all fun l =>
    (masksAt (ecOps.getD l ⟨.wait, 0, 0⟩)).all fun p =>
      branchOK (run (pairs ecOps (single l p)) (0, 0))

theorem ecFaultCheckOn_0 : ecFaultCheckOn 0 25 = true := by decide +kernel

theorem ecFaultCheckOn_25 : ecFaultCheckOn 25 25 = true := by decide +kernel

theorem ecFaultCheckOn_50 : ecFaultCheckOn 50 25 = true := by decide +kernel

theorem ecFaultCheckOn_75 : ecFaultCheckOn 75 25 = true := by decide +kernel

theorem ecFaultCheckOn_100 : ecFaultCheckOn 100 25 = true := by decide +kernel

theorem ecFaultCheckOn_125 : ecFaultCheckOn 125 25 = true := by decide +kernel

/-- **Every single fault of the error-correction fragment passes the checks.** -/
theorem branchOK_ec (l : ℕ) (hl : l < 150) (p : ℕ × ℕ)
    (hp : p ∈ masksAt (ecOps.getD l ⟨.wait, 0, 0⟩)) :
    branchOK (run (pairs ecOps (single l p)) (0, 0)) = true := by
  have key : ∀ lo n, ecFaultCheckOn lo n = true → lo ≤ l → l < lo + n →
      branchOK (run (pairs ecOps (single l p)) (0, 0)) = true := by
    intro lo n h h1 h2
    simp only [ecFaultCheckOn, List.all_eq_true, List.mem_range'_1] at h
    exact h l ⟨h1, h2⟩ p hp
  rcases (by omega : l < 25 ∨ (25 ≤ l ∧ l < 50) ∨ (50 ≤ l ∧ l < 75) ∨ (75 ≤ l ∧ l < 100) ∨
    (100 ≤ l ∧ l < 125) ∨ 125 ≤ l) with h | h | h | h | h | h
  · exact key 0 25 ecFaultCheckOn_0 (by omega) (by omega)
  · exact key 25 25 ecFaultCheckOn_25 (by omega) (by omega)
  · exact key 50 25 ecFaultCheckOn_50 (by omega) (by omega)
  · exact key 75 25 ecFaultCheckOn_75 (by omega) (by omega)
  · exact key 100 25 ecFaultCheckOn_100 (by omega) (by omega)
  · exact key 125 25 ecFaultCheckOn_125 (by omega) (by omega)

/-- The check of the propagation of a basis error of the input block: the final data error is
the input and the record flips exactly at the position `pos`. -/
def inputOK (r : (ℕ × ℕ) × List Bool) (x0 z0 pos : ℕ) : Bool :=
  match r with
  | ((x, z), bs) => x % 128 == x0 && z % 128 == z0 && bs.length == 150 &&
      (List.range 150).all fun m => bs.reverse.getD m false == (m == pos)

/-- The check of the basis errors of the input block. -/
def ecInputCheck : Bool :=
  (List.range 7).all fun j =>
    inputOK (run (pairs ecOps fun _ => (0, 0)) (2 ^ j, 0)) (2 ^ j) 0 (53 + j) &&
      inputOK (run (pairs ecOps fun _ => (0, 0)) (0, 2 ^ j)) 0 (2 ^ j) (143 + j)

theorem ecInputCheck_eq : ecInputCheck = true := by decide +kernel

/-- The fault-free checks: ECRP for every input syndrome pair, and ECCP for every input error of
weight at most one. -/
def ecSmallCheck : Bool :=
  ecrpOK false 0 0 0 0 0 0 0 &&
    (List.range 7).all fun i => [false, true].all fun a => [false, true].all fun b =>
      inW1V (clsOf (setBit 0 i a ^^^ (ecCorr (clsOf (setBit 0 i a).testBit) 0
          (clsOf (setBit 0 i b).testBit) 0 0).1).testBit)
        (clsOf (setBit 0 i b ^^^ (ecCorr (clsOf (setBit 0 i a).testBit) 0
          (clsOf (setBit 0 i b).testBit) 0 0).2).testBit)

theorem ecSmallCheck_eq : ecSmallCheck = true := by decide +kernel

end FTQCLean.Tower.Steane
