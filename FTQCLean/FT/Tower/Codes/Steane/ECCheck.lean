/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Certificates.Reflect.Skip
import FTQCLean.FT.Tower.Codes.Steane.EC

/-!
# The finite checks of the error-correction fragment

The kernel evaluates the bit-mask simulation of the error-correction fragment
(`FTQCLean.Tower.Steane.ecOps`) on every single fault, from the position of the fault on and with
the record as the bits of one number (`Reflect.runBits`, `Steane.branchOKN_eq`), in ten ranges of
locations, and checks the reduced ECRP and ECCP conditions (`FTQCLean.Tower.Steane.branchOK`)
for each; it also checks the propagation of the basis errors of the input block and the
fault-free conditions.

## Main statements

* `FTQCLean.Tower.Steane.branchOK_ec`: every single fault passes the checks.
* `FTQCLean.Tower.Steane.ecInputCheck_eq`, `FTQCLean.Tower.Steane.ecSmallCheck_eq`: the
  input and fault-free checks.
-/

namespace FTQCLean.Tower.Steane

open Reflect

/-- The class of the block of seven outcomes from the step `start`, read off the bits of `N`. -/
def clsN (N start : ℕ) : ℕ := clsOf fun i => N.testBit (start + i)

theorem clsOf_congr {b b' : ℕ → Bool} (h : ∀ i < 7, b i = b' i) : clsOf b = clsOf b' := by
  simp only [clsOf, h 0 (by norm_num), h 1 (by norm_num), h 2 (by norm_num), h 3 (by norm_num),
    h 4 (by norm_num), h 5 (by norm_num), h 6 (by norm_num)]

theorem clsN_eq (bs : List Bool) (hbs : bs.length = 150) (N start : ℕ) (hs : start + 7 ≤ 150)
    (hN : ∀ j, N.testBit j = bs.reverse.getD j false) : clsN N start = clsAt bs start := by
  refine clsOf_congr fun i hi => ?_
  rw [hN, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_reverse' (j := 149 - (start + i)) (by omega)]

theorem length_run_ecOps (l : ℕ) (m : ℕ × ℕ) :
    (run (pairs ecOps (single l m)) (0, 0)).2.length = 150 := by
  rw [run_eq, List.length_reverse, length_bitsSpec, length_pairs, length_ecOps]

/-- `branchOK` on the flips as the bits of a number. -/
def branchOKN (r : (ℕ × ℕ) × ℕ) : Bool :=
  match r with
  | ((x, z), N) =>
    force (clsN N 53) fun a => force (clsN N 39) fun a0 =>
      force (clsN N 143) fun b => force (clsN N 99) fun b0 =>
        force (clsN N 129) fun b1 =>
          ecrpOK true x z a a0 b b0 b1 && eccpOK x z a a0 b b0 b1

theorem branchOKN_eq (l : ℕ) (m : ℕ × ℕ) (hl : l ≤ 150) :
    branchOKN (runBits (pairsFrom (single l m) (ecOps.drop l) l) l (0, 0) 0) =
      branchOK (run (pairs ecOps (single l m)) (0, 0)) := by
  have hl' : l ≤ ecOps.length := by rw [length_ecOps]; exact hl
  have h1 := runBits_single_fst ecOps l m hl'
  have h2 := testBit_runBits_single ecOps l m hl'
  have hlen := length_run_ecOps l m
  generalize runBits (pairsFrom (single l m) (ecOps.drop l) l) l (0, 0) 0 = r at h1 h2
  generalize run (pairs ecOps (single l m)) (0, 0) = r' at h1 h2 hlen
  obtain ⟨⟨x, z⟩, N⟩ := r
  obtain ⟨⟨x', z'⟩, bs⟩ := r'
  simp only at h1 h2 hlen
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
  simp only [branchOKN, branchOK, clsN_eq bs hlen N 53 (by norm_num) h2,
    clsN_eq bs hlen N 39 (by norm_num) h2, clsN_eq bs hlen N 143 (by norm_num) h2,
    clsN_eq bs hlen N 99 (by norm_num) h2, clsN_eq bs hlen N 129 (by norm_num) h2]

/-- The check of the single faults at the positions `lo, …, lo + n - 1`. -/
def ecFaultCheckOn (lo n : ℕ) : Bool :=
  (List.range' lo n).all fun l =>
    (masksAt (ecOps.getD l ⟨.wait, 0, 0⟩)).all fun p =>
      branchOKN (runBits (pairsFrom (single l p) (ecOps.drop l) l) l (0, 0) 0)

theorem ecFaultCheckOn_0 : ecFaultCheckOn 0 15 = true := by decide +kernel

theorem ecFaultCheckOn_15 : ecFaultCheckOn 15 15 = true := by decide +kernel

theorem ecFaultCheckOn_30 : ecFaultCheckOn 30 15 = true := by decide +kernel

theorem ecFaultCheckOn_45 : ecFaultCheckOn 45 15 = true := by decide +kernel

theorem ecFaultCheckOn_60 : ecFaultCheckOn 60 15 = true := by decide +kernel

theorem ecFaultCheckOn_75 : ecFaultCheckOn 75 15 = true := by decide +kernel

theorem ecFaultCheckOn_90 : ecFaultCheckOn 90 15 = true := by decide +kernel

theorem ecFaultCheckOn_105 : ecFaultCheckOn 105 15 = true := by decide +kernel

theorem ecFaultCheckOn_120 : ecFaultCheckOn 120 15 = true := by decide +kernel

theorem ecFaultCheckOn_135 : ecFaultCheckOn 135 15 = true := by decide +kernel

/-- **Every single fault of the error-correction fragment passes the checks.** -/
theorem branchOK_ec (l : ℕ) (hl : l < 150) (p : ℕ × ℕ)
    (hp : p ∈ masksAt (ecOps.getD l ⟨.wait, 0, 0⟩)) :
    branchOK (run (pairs ecOps (single l p)) (0, 0)) = true := by
  have key : ∀ lo n, ecFaultCheckOn lo n = true → lo ≤ l → l < lo + n →
      branchOK (run (pairs ecOps (single l p)) (0, 0)) = true := by
    intro lo n h h1 h2
    simp only [ecFaultCheckOn, List.all_eq_true, List.mem_range'_1] at h
    rw [← branchOKN_eq l p hl.le]
    exact h l ⟨h1, h2⟩ p hp
  have h : ∀ k < 10, ecFaultCheckOn (15 * k) 15 = true := by
    intro k hk
    interval_cases k
    exacts [ecFaultCheckOn_0, ecFaultCheckOn_15, ecFaultCheckOn_30, ecFaultCheckOn_45,
      ecFaultCheckOn_60, ecFaultCheckOn_75, ecFaultCheckOn_90, ecFaultCheckOn_105,
      ecFaultCheckOn_120, ecFaultCheckOn_135]
  exact key (15 * (l / 15)) 15 (h _ (by omega)) (by omega) (by omega)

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
