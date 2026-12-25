/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.Fibonacci.BlockGood
import FTQCLean.FT.Threshold.Fibonacci.FaultCount

/-!
# The faults of the preparation at level one

The preparation of a Bell pair of level one has `52` locations whose faults act in a given picture.
The outcome depends on the faults through `14` bits: the checks of the two measured blocks, the
checks and the bits of the two output blocks, and the logical values of the output blocks after the
correction. The errors of an accepted pair are written in a normal form that depends on these bits
only: a logical error of one block when all checks vanish, and otherwise one error on every output
block with a nonzero check.

## Main definitions

* `FibonacciScheme.srcCode`: the bits of a fault.
* `FibonacciScheme.isTop`, `FibonacciScheme.isLeaf`: the normal form.
* `FibonacciScheme.topEv`, `FibonacciScheme.leafEv`, `FibonacciScheme.bothEv`: the events of an
  accepted pair with a logical error, with an error on a qubit, and with errors on both blocks.

## Main statements

* `FibonacciScheme.count_topEv`, `FibonacciScheme.count_leafEv`, `FibonacciScheme.count_bothEv`:
  the numbers of the assignments of at most two faults for these events.

Source: P. Aliferis and J. Preskill, *Fibonacci scheme for fault-tolerant quantum computation*,
arXiv:0809.5063, Section IV C; D. Gottesman, *Surviving as a Quantum Computer in a Classical World*
(draft of 31 March 2026), Section 13.1.
-/

open Finset WeightedCover

namespace FibonacciScheme

/-! ### The bits of a fault -/

/-- All sources of errors at level one: the halves of the twelve pairs, and four locations for each
of the seven kinds of errors made by single locations. -/
def srcList : List Src :=
  ((List.finRange 3).flatMap fun e => [false, true].flatMap fun β => [false, true].flatMap fun g =>
    [.inl ((e, β, g), false), .inl ((e, β, g), true)]) ++
  (List.finRange 4).flatMap fun k => [.inr (.inl 0, k), .inr (.inl 1, k), .inr (.inl 2, k),
    .inr (.inr (false, false), k), .inr (.inr (false, true), k), .inr (.inr (true, false), k),
    .inr (.inr (true, true), k)]

theorem srcList_nodup : srcList.Nodup := by decide +kernel

theorem mem_srcList : ∀ s, s ∈ srcList.toFinset := by decide +kernel

theorem length_srcList : srcList.length = 52 := by decide +kernel

/-- The bit of a source read by a sum of sources: the two bits of the `CNOT` of the pair `e` are
those of its two sides, and `σ e` is the side that is read. The other sources have one bit. -/
def sideV (σ : Fin 3 → Bool) : Src → Bool × Bool → Bool
  | .inr (.inl e, _), v => bif σ e then v.2 else v.1
  | _, v => v.1

/-- The sides of the `CNOT`s read by the test `h`. -/
def sideT (h : Bool) (e : Fin 3) : Bool := if e = 0 then h else true

/-- The contribution of a source to the record of the test `h` on the qubit `k`. -/
def recC (m : Bool) (s : Src) (v : Bool × Bool) (h : Bool) (k : Fin 4) : Bool :=
  decide (s ∈ (testSrc false m h k).toFinset) && sideV (sideT h) s v

/-- The contribution of a source to the output block `h` on the qubit `k`. -/
def outC (m : Bool) (s : Src) (v : Bool × Bool) (h : Bool) (k : Fin 4) : Bool :=
  decide (s ∈ (outSrc false m h k).toFinset) && sideV (fun _ => false) s v

/-- **The fourteen bits**: the checks of the two records and of the two output blocks, the logical
values of the corrected output blocks, and the bits of the output blocks. -/
def codeBit (m : Bool) (R O : Bool → Fin 4 → Bool) : Fin 14 → Bool :=
  ![par (R false), par (R true), par (O false), par (O true), lg m (R false) + lg m (O false),
    lg m (R true) + lg m (O true), O false 0, O false 1, O false 2, O false 3, O true 0, O true 1,
    O true 2, O true 3]

/-- **The bits of a fault** of the source `s`, as a number. -/
def srcCode (m : Bool) (s : Src) (v : Bool × Bool) : ℕ :=
  Nat.ofBits (codeBit m (recC m s v) (outC m s v))

/-- The nonzero contributions of a source. -/
def srcCodes (m : Bool) : Src → List ℕ
  | .inr (.inl e, k) => [srcCode m (.inr (.inl e, k)) (true, false),
      srcCode m (.inr (.inl e, k)) (false, true), srcCode m (.inr (.inl e, k)) (true, true)]
  | s => [srcCode m s (true, false)]

/-- The nonzero contributions of all sources. -/
def srcTable (m : Bool) : List (List ℕ) :=
  bif m then
    [[17], [17], [1], [1], [51], [3], [51], [3], [84], [148], [260], [516], [69], [261], [133],
      [517], [1064], [2088], [4104], [8200], [1034], [4106], [2058], [8202], [17, 34, 51], [84,
      17, 69], [1064, 34, 1034], [17], [17], [34], [34], [17, 34, 51], [148, 17, 133], [2088,
      34, 2058], [17], [17], [34], [34], [1, 2, 3], [260, 1, 261], [4104, 2, 4106], [1], [1],
      [2], [2], [1, 2, 3], [516, 1, 517], [8200, 2, 8202], [1], [1], [2], [2]]
  else
    [[51], [3], [51], [3], [34], [34], [2], [2], [69], [133], [261], [517], [17], [17], [1],
      [1], [1034], [2058], [4106], [8202], [34], [34], [2], [2], [17, 34, 51], [84, 17, 69],
      [1064, 34, 1034], [17], [17], [34], [34], [1, 2, 3], [132, 1, 133], [2056, 2, 2058], [1],
      [1], [2], [2], [17, 34, 51], [276, 17, 261], [4136, 34, 4106], [17], [17], [34], [34], [1,
      2, 3], [516, 1, 517], [8200, 2, 8202], [1], [1], [2], [2]]

theorem map_srcCodes : ∀ m, srcList.map (srcCodes m) = srcTable m := by decide +kernel

/-! ### The normal form -/

/-- The first qubit of the class `c` in error, or the first qubit of the class: an error on it
changes the logical value by `c`. -/
def leafAt (m c : Bool) (O : Fin 4 → Bool) : Fin 4 :=
  let k := bif c then 0 else bif m then 2 else 1
  let l := bif c then bif m then 1 else 2 else 3
  bif !O k && O l then l else k

/-- The pair is accepted: the checks of the records vanish. -/
def okBits (b : ℕ → Bool) : Bool := !b 0 && !b 1

/-- **The normal form has a logical error** on the block `h`: all checks vanish, and the other block
has no logical error. -/
def isTop (b : ℕ → Bool) (h : Bool) : Bool :=
  !b 2 && !b 3 && b (bif h then 5 else 4) && !b (bif h then 4 else 5)

/-- The logical value of the error of the block `h` in the normal form, when its check is
nonzero. -/
def leafC (b : ℕ → Bool) (h : Bool) : Bool :=
  bif b 2 && b 3 then b (bif h then 5 else 4) else b 4 ^^ b 5

/-- **The normal form has an error** on the qubit `k` of the block `h`. -/
def isLeaf (m : Bool) (b : ℕ → Bool) (h : Bool) (k : Fin 4) : Bool :=
  b (bif h then 3 else 2) &&
    leafAt m (leafC b h) (fun k => b ((bif h then 10 else 6) + k)) == k

/-- An accepted pair with a logical error on the block `h`. -/
def topEv (h : Bool) (x : ℕ) : Bool := okBits x.testBit && isTop x.testBit h

/-- An accepted pair with an error on the qubit `k` of the block `h`. -/
def leafEv (m h : Bool) (k : Fin 4) (x : ℕ) : Bool := okBits x.testBit && isLeaf m x.testBit h k

/-- An accepted pair with errors on the qubit `k` of the first block and `l` of the second: the
first four bits are `0, 0, 1, 1`. -/
def bothEv (m : Bool) (k l : Fin 4) (x : ℕ) : Bool :=
  Nat.beq (x &&& 15) 12 && (isLeaf m x.testBit false k && isLeaf m x.testBit true l)

/-! ### The numbers of assignments -/

theorem count_topEv : ∀ m h, faultCount (topEv h) (srcTable m) 0 0 = 0 ∧
    faultCount (topEv h) (srcTable m) 1 0 = 0 ∧
      faultCount (topEv h) (srcTable m) 2 0 ≤ bif m then 116 else 148 := by
  decide +kernel

theorem count_leafEv (m h : Bool) : ∀ k, faultCount (leafEv m h k) (srcTable m) 0 0 = 0 ∧
    faultCount (leafEv m h k) (srcTable m) 1 0 = (bif m then 2 else 1) ∧
      faultCount (leafEv m h k) (srcTable m) 2 0 ≤ 75 := by
  cases m <;> cases h <;> decide +kernel

theorem count_bothEv (m : Bool) (k : Fin 4) : ∀ l,
    faultCount (bothEv m k l) (srcTable m) 0 0 = 0 ∧
      faultCount (bothEv m k l) (srcTable m) 1 0 = 0 ∧
        faultCount (bothEv m k l) (srcTable m) 2 0 = bif m then 4 else 1 := by
  cases m <;> fin_cases k <;> decide +kernel

end FibonacciScheme
