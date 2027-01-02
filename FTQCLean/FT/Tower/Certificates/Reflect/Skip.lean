/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Certificates.Reflect.Num

/-!
# The simulation of a single fault from its position

Before the position `l` of a single fault, the bit-mask simulation `Reflect.run` of a fragment
carries the trivial error and records no flip. `Reflect.run_single` runs only the instructions
from `l` on and pads the record with `l` trivial flips; the kernel then skips the first `l`
instructions of every single-fault simulation.

`Reflect.runBits` records the flips as the bits of one number instead of a list, so that the
kernel reads a flip by `Nat.testBit` instead of walking the list
(`Reflect.testBit_runBits_single`).

## Main statements

* `FTQCLean.Tower.Reflect.run_single`: the simulation of a single fault from its position.
* `FTQCLean.Tower.Reflect.testBit_runBits_single`, `FTQCLean.Tower.Reflect.runBits_single_fst`:
  the flips and the final error of a single fault, from its position, as numbers.
-/

namespace FTQCLean.Tower.Reflect

theorem pairsFrom_append (fn : ℕ → ℕ × ℕ) (A B : List RawOp) (k : ℕ) :
    pairsFrom fn (A ++ B) k = pairsFrom fn A k ++ pairsFrom fn B (k + A.length) := by
  induction A generalizing k with
  | nil => rfl
  | cons o A ih =>
    simp only [List.cons_append, pairsFrom, ih, List.length_cons]
    rw [show k + 1 + A.length = k + (A.length + 1) by omega]

theorem natFold_append (A B : List (RawOp × (ℕ × ℕ))) (s : ℕ × ℕ) :
    natFold (A ++ B) s = natFold B (natFold A s) := by
  simp [natFold, List.foldl_append]

theorem bitsSpec_append (A B : List (RawOp × (ℕ × ℕ))) (s : ℕ × ℕ) :
    bitsSpec (A ++ B) s = bitsSpec A s ++ bitsSpec B (natFold A s) := by
  induction A generalizing s with
  | nil => rfl
  | cons p A ih =>
    simp only [List.cons_append, bitsSpec, ih]
    rfl

theorem natStep_zero (o : RawOp) : natStep (o, (0, 0)) (0, 0) = (0, 0) := by
  rcases o with ⟨k, q0, q1⟩
  cases k <;> simp [natStep, natAct, setBit, Nat.xorPair]

theorem natBitAt_zero (o : RawOp) : natBitAt (o, (0, 0)) (0, 0) = false := by
  rcases o with ⟨k, q0, q1⟩
  cases k <;> simp [natBitAt, natBit, Nat.xorPair]

/-- Before the fault, nothing happens. -/
theorem prefix_trivial (fn : ℕ → ℕ × ℕ) (l : ℕ) :
    ∀ (A : List RawOp) (k : ℕ), k + A.length ≤ l → (∀ i < l, fn i = (0, 0)) →
      natFold (pairsFrom fn A k) (0, 0) = (0, 0) ∧
        bitsSpec (pairsFrom fn A k) (0, 0) = List.replicate A.length false
  | [], _, _, _ => ⟨rfl, rfl⟩
  | o :: A, k, hk, hfn => by
    have hA := prefix_trivial fn l A (k + 1) (by simp at hk; omega) hfn
    have h0 : fn k = (0, 0) := hfn k (by simp at hk; omega)
    simp only [pairsFrom, natFold, List.foldl_cons, bitsSpec, h0, natStep_zero, natBitAt_zero,
      List.length_cons, List.replicate_succ]
    exact ⟨hA.1, by rw [hA.2]⟩

/-- **The simulation of a single fault from its position**: the instructions before the position
`l` of the fault leave the trivial error and record `l` trivial flips. -/
theorem run_single (L : List RawOp) (l : ℕ) (m : ℕ × ℕ) (hl : l ≤ L.length) :
    run (pairs L (single l m)) (0, 0) =
      ((run (pairsFrom (single l m) (L.drop l) l) (0, 0)).1,
        (run (pairsFrom (single l m) (L.drop l) l) (0, 0)).2 ++ List.replicate l false) := by
  have hsplit := pairsFrom_append (single l m) (L.take l) (L.drop l) 0
  rw [List.take_append_drop, List.length_take, Nat.min_eq_left hl, Nat.zero_add] at hsplit
  have hpre := prefix_trivial (single l m) l (L.take l) 0 (by simp)
    (fun i hi => by simp [single, Nat.ne_of_lt hi])
  simp only [List.length_take, Nat.min_eq_left hl] at hpre
  rw [pairs, hsplit, run_eq, run_eq, natFold_append, bitsSpec_append, hpre.1, hpre.2,
    List.reverse_append, List.reverse_replicate]

/-! ### The record as a number -/

/-- The simulation from the step `k`, with the error `s` and the flips so far as the bits of
`acc`: the flip of step `k + i` is bit `k + i`. -/
def runBits : List (RawOp × (ℕ × ℕ)) → ℕ → ℕ × ℕ → ℕ → (ℕ × ℕ) × ℕ
  | [], _, s, acc => (s, acc)
  | p :: ps, k, s, acc =>
    force (natStep p s).1 fun x => force (natStep p s).2 fun z =>
      force (if natBitAt p s then acc ||| 2 ^ k else acc) fun a => runBits ps (k + 1) (x, z) a

theorem runBits_fst (ps : List (RawOp × (ℕ × ℕ))) (k : ℕ) (s : ℕ × ℕ) (acc : ℕ) :
    (runBits ps k s acc).1 = natFold ps s := by
  induction ps generalizing k s acc with
  | nil => rfl
  | cons p ps ih =>
    simp only [runBits, force_eq]
    exact ih _ _ _

theorem testBit_runBits (ps : List (RawOp × (ℕ × ℕ))) (k : ℕ) (s : ℕ × ℕ) (acc : ℕ)
    (hacc : ∀ j, k ≤ j → acc.testBit j = false) (j : ℕ) :
    (runBits ps k s acc).2.testBit j =
      if j < k then acc.testBit j else (bitsSpec ps s).getD (j - k) false := by
  induction ps generalizing k s acc with
  | nil =>
    simp only [runBits, bitsSpec, List.getD_nil]
    split_ifs with h
    · rfl
    · exact hacc j (by omega)
  | cons p ps ih =>
    simp only [runBits, force_eq]
    have hacc' : ∀ j, k + 1 ≤ j →
        (if natBitAt p s then acc ||| 2 ^ k else acc).testBit j = false := fun j hj => by
      split_ifs
      · rw [Nat.testBit_or, hacc j (by omega), Nat.testBit_two_pow_of_ne (by omega)]; rfl
      · exact hacc j (by omega)
    rw [ih _ _ _ hacc']
    by_cases hjk : j < k
    · have h1 : j < k + 1 := by omega
      have hne : k ≠ j := by omega
      simp only [h1, hjk, ite_true]
      split_ifs <;> simp [Nat.testBit_or, Nat.testBit_two_pow_of_ne hne]
    · by_cases hjk' : j = k
      · subst hjk'
        have hb := hacc j le_rfl
        cases h : natBitAt p s <;> simp [bitsSpec, h, hb, Nat.testBit_or]
      · have e : j - k = (j - (k + 1)) + 1 := by omega
        simp [hjk, show ¬ j < k + 1 by omega, bitsSpec, e]

/-- **The flips of a single fault, from its position, as the bits of a number**: bit `j` is the
flip of step `j`. -/
theorem testBit_runBits_single (L : List RawOp) (l : ℕ) (m : ℕ × ℕ) (hl : l ≤ L.length)
    (j : ℕ) :
    (runBits (pairsFrom (single l m) (L.drop l) l) l (0, 0) 0).2.testBit j =
      (run (pairs L (single l m)) (0, 0)).2.reverse.getD j false := by
  rw [run_single L l m hl, List.reverse_append, List.reverse_replicate, run_eq,
    List.reverse_reverse, testBit_runBits _ _ _ _ (fun _ _ => Nat.zero_testBit _)]
  simp only [Nat.zero_testBit, List.getD_eq_getElem?_getD, List.getElem?_append,
    List.length_replicate]
  split_ifs with h1
  · simp [h1]
  · rfl

theorem runBits_single_fst (L : List RawOp) (l : ℕ) (m : ℕ × ℕ) (hl : l ≤ L.length) :
    (runBits (pairsFrom (single l m) (L.drop l) l) l (0, 0) 0).1 =
      (run (pairs L (single l m)) (0, 0)).1 := by
  rw [run_single L l m hl, runBits_fst, run_eq]

end FTQCLean.Tower.Reflect
