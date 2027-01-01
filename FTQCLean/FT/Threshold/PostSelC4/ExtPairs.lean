/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.PostSelC4.Count
import FTQCLean.FT.Threshold.PostSelC4.ExtFail
import FTQCLean.FT.Threshold.PostSelC4.Local

/-!
# The malignant pairs of the extended rectangles of the postselected `[[4, 2, 2]]` simulation

The extended rectangle of a location `x` of `C` in `FT(C)` (`PostSelC4.Compile.ft`) is its gadget,
the error detections of the links entering it (its *leading* error detections) and those of the
links leaving it (its *trailing* error detections). In one picture, the faults of the extended
rectangle act on the logical bits and the parities of its blocks through the effects of
`FTQCLean.FT.Threshold.PostSelC4.Local`, and these are additive in the faults. This file decides,
for every kind of location, which pairs of its locations are *malignant*
(`FTQCLean.FT.Threshold.PostSelC4.ExtFail`) and counts them in the kernel.

## The count

The locations of an extended rectangle are numbered `0, …, 117`: `28 i + e` for the location `e`
of the leading error detection of the slot `i`, `56 + g` for the location `g` of the gadget and
`62 + 28 i + e` for the trailing error detections; the slots are the blocks of the gadget. The
effects of a fault at one location are packed into a number
(`PostSelC4.Compile.lcode`), and the test of a pair is done with the bit masks of
`FTQCLean.FT.Threshold.AGP.Malignant.MaskCount`.

| location | locations | malignant pairs |
|----------|-----------|-----------------|
| `CNOT` | 116 | 1531 |
| wait | 60 | 546 |
| preparation | 34 | 128 |
| measurement | 32 | 84 or 88 |

No single location is malignant.

## Main statements

* `PostSelC4.Compile.card_lpair_le`: at most `1531` malignant pairs in an extended rectangle.
* `PostSelC4.Compile.lpair_self`: no single location is malignant.

Source: P. Aliferis, D. Gottesman and J. Preskill, *Accuracy threshold for postselected quantum
computation*, arXiv:quant-ph/0703264, §§5, 6.4, 12.1.3; D. Gottesman, *Surviving as a Quantum
Computer in a Classical World* (draft of 31 March 2026), Definition 14.7.
-/

open CSSTower MaskCount

namespace PostSelC4.Compile

/-! ### The locations of an extended rectangle -/

/-- The bits `bs` as a number. -/
def packB : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * packB bs

theorem testBit_packB (bs : List Bool) (j : ℕ) : (packB bs).testBit j = bs.getD j false := by
  induction bs generalizing j with
  | nil => simp [packB]
  | cons b bs ih =>
    have h : packB (b :: bs) = Nat.bit b (packB bs) := by
      cases b <;> simp [packB, Nat.bit]; omega
    cases j with
    | zero => rw [h, Nat.testBit_bit_zero]; rfl
    | succ j => rw [h, Nat.testBit_bit_succ, ih]; rfl

/-- The eight faults of a location in one picture. -/
def pfs : List PF :=
  [((false, false), false), ((true, false), false), ((false, true), false), ((true, true), false),
    ((false, false), true), ((true, false), true), ((false, true), true), ((true, true), true)]

theorem mem_pfs (g : PF) : g ∈ pfs := by
  obtain ⟨⟨a, b⟩, c⟩ := g
  cases a <;> cases b <;> cases c <;> decide

/-- The effects of the faults `f` of an error detection: on the logical bit, on the parity of `A₂`
and on the check. -/
def edCode (p : AGP.Pic) (f : ℕ → PF) : ℕ :=
  packB [edTau p f, edPar p f, edSig p f]

/-- The effects of the faults `f` of the gadget of a location of the kind `op` with the basis `b`,
at the bits `6, …, 9`: the logical bit and the parity of its blocks `0` and `1`. -/
def gadCode (op : CSSTower.Op (Fin 2)) (b : Bool) (p : AGP.Pic) (f : ℕ → PF) : ℕ :=
  packB [false, false, false, false, false, false] +
    64 * match op with
    | .cnot _ _ _ => packB [gadLam cnotOps 4 p 0 f, gadMu cnotOps 4 p 0 f, gadLam cnotOps 4 p 1 f,
        gadMu cnotOps 4 p 1 f]
    | .wait _ => packB [gadLam waitOps 4 p 0 f, gadMu waitOps 4 p 0 f]
    | .prep _ => packB [!p.basis b && gadLam (prepOps b) 6 p 0 f, gadMu (prepOps b) 6 p 0 f]
    | .meas _ => packB [measLam b p f, measMu b p f]

/-- The slots of a location of the kind `op` that an error detection enters. -/
def leadUsed : CSSTower.Op (Fin 2) → ℕ → Bool
  | .cnot _ _ _, i => i < 2
  | .wait _, i => i == 0
  | .meas _, i => i == 0
  | .prep _, _ => false

/-- The slots of a location of the kind `op` that an error detection leaves. -/
def trailUsed : CSSTower.Op (Fin 2) → ℕ → Bool
  | .cnot _ _ _, i => i < 2
  | .wait _, i => i == 0
  | .prep _, i => i == 0
  | .meas _, _ => false

/-- **The effects of a fault `g` at the location `n`** of the extended rectangle of a location of
the kind `op` with the basis `b`, in the picture `p`, packed into a number: the bits `3 i`,
`3 i + 1`, `3 i + 2` for the leading error detection of the slot `i`, `6 + 2 i`, `7 + 2 i` for the
gadget and
`10 + i` for the check of the trailing error detection of the slot `i`. -/
def lcode (op : CSSTower.Op (Fin 2)) (b : Bool) (p : AGP.Pic) (n : ℕ) (g : PF) : ℕ :=
  if n < 56 then
    (if leadUsed op (n / 28) then edCode p (sgl (n % 28) g) <<< (3 * (n / 28)) else 0)
  else if n < 62 then gadCode op b p (sgl (n - 56) g)
  else if n < 118 then
    (if trailUsed op ((n - 62) / 28) && edSig p (sgl ((n - 62) % 28) g) then
      2 ^ (10 + (n - 62) / 28) else 0)
  else 0

/-- The effects of the faults at the location `n`. -/
def lspan (op : CSSTower.Op (Fin 2)) (b : Bool) (p : AGP.Pic) (n : ℕ) : List ℕ :=
  pfs.map (lcode op b p n)

/-- The failure of the extended rectangle of a location of the kind `op` with the basis `b` with
the effects `v`, in the picture `p`, in some modes and with some kept outputs. -/
def lfail (op : CSSTower.Op (Fin 2)) (b : Bool) (p : AGP.Pic) (v : ℕ) : Bool :=
  (List.range 4).any fun m => (List.range 4).any fun k =>
    extFail (p.basis b) (!p.basis b) op (fun i => m.testBit i) (fun i => k.testBit i)
      (fun i => v.testBit (3 * i)) (fun i => v.testBit (3 * i + 1))
      (fun i => v.testBit (3 * i + 2)) (fun i => v.testBit (6 + 2 * i))
      (fun i => v.testBit (7 + 2 * i)) (fun i => v.testBit (10 + i))

/-- **The test of a pair of locations** `n`, `n'`: in some picture, some faults at the two make the
extended rectangle fail. -/
def lpair (op : CSSTower.Op (Fin 2)) (b : Bool) (n n' : ℕ) : Bool :=
  [AGP.Pic.X, AGP.Pic.Z].any fun p =>
    (lspan op b p n).any fun u => (lspan op b p n').any fun w => lfail op b p (u ^^^ w)

/-! ### The count -/

/-- The effects of single faults, in both pictures and for every kind of location. -/
def effK : List ℕ :=
  [0, 2, 3, 4, 5, 6, 16, 24, 32, 40, 48, 128, 192, 512, 640, 768, 960, 1024, 2048]

/-- The rows of the effects of single faults in the picture `p`. -/
def lrows (op : CSSTower.Op (Fin 2)) (b : Bool) (p : AGP.Pic) : List ℕ :=
  effK.map fun x => rowOf (lfail op b p) x effK

/-- The pair masks of the location `n`, with the `Z` picture above the bit `32`. -/
def lmasks (op : CSSTower.Op (Fin 2)) (b : Bool) (n : ℕ) : ℕ × ℕ :=
  (rowsOr (lrows op b .X) effK (lspan op b .X n) |||
      rowsOr (lrows op b .Z) effK (lspan op b .Z n) <<< 32,
    bitsOf effK (lspan op b .X n) ||| bitsOf effK (lspan op b .Z n) <<< 32)

/-- The effects of single faults lie in `effK`. -/
def lmembers (op : CSSTower.Op (Fin 2)) (b : Bool) : Bool :=
  (List.range 118).all fun n =>
    (lspan op b .X n).all effK.contains && (lspan op b .Z n).all effK.contains

theorem lrowsOr_lt (op : CSSTower.Op (Fin 2)) (b : Bool) (p : AGP.Pic) (vs : List ℕ) :
    rowsOr (lrows op b p) effK vs < 2 ^ 32 := by
  refine rowsOr_lt fun r hr => ?_
  obtain ⟨x, -, rfl⟩ := List.mem_map.mp hr
  exact lt_of_lt_of_le (rowOf_lt _ _ _) (Nat.pow_le_pow_right (by decide) (by decide))

/-- **The mask test is the test of the pair**, for locations whose effects lie in `effK`. -/
theorem maskTest_lmasks {op : CSSTower.Op (Fin 2)} {b : Bool} (h : lmembers op b = true)
    {n n' : ℕ} (hn : n < 118) (hn' : n' < 118) :
    AGP.maskTest (lmasks op b n) (lmasks op b n') = lpair op b n n' := by
  have hm : ∀ n < 118, ∀ p, ∀ v ∈ lspan op b p n, v ∈ effK := fun n hn p v hv => by
    have h' := List.all_eq_true.mp h n (List.mem_range.mpr hn)
    simp only [Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at h'
    cases p
    exacts [h'.1 v hv, h'.2 v hv]
  have hc : bitsOf effK (lspan op b .X n') < 2 ^ 32 :=
    lt_of_lt_of_le (bitsOf_lt (hm n' hn' .X)) (Nat.pow_le_pow_right (by decide) (by decide))
  rw [Bool.eq_iff_iff]
  simp only [AGP.maskTest, lmasks, bne_iff_ne]
  rw [and_or_shiftLeft_ne_zero_iff (lrowsOr_lt op b .X _) hc,
    and_rowsOr_bitsOf_ne_zero_iff (K := effK) (R := lrows op b .X) (lfail op b .X) rfl
      (hm n hn .X) (hm n' hn' .X),
    and_rowsOr_bitsOf_ne_zero_iff (K := effK) (R := lrows op b .Z) (lfail op b .Z) rfl
      (hm n hn .Z) (hm n' hn' .Z)]
  simp [lpair, List.any_eq_true]

/-- The pair count of the list `0, …, n - 1` is the number of pairs `a < b < n` passing the test. -/
theorem pairCount_range_eq_card (g : ℕ → ℕ → Bool) (n : ℕ) :
    pairCount g (List.range n) = ((Finset.range n ×ˢ Finset.range n).filter
      fun q => q.1 < q.2 ∧ g q.1 q.2 = true).card := by
  rw [pairCount_eq_card g 0, List.length_range]
  refine congrArg Finset.card (Finset.filter_congr fun q hq => ?_)
  rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hq
  rw [List.getD_eq_getElem _ _ (by rw [List.length_range]; exact hq.1),
    List.getD_eq_getElem _ _ (by rw [List.length_range]; exact hq.2), List.getElem_range,
    List.getElem_range]

/-- **The count of the malignant pairs**: the pairs of locations of the extended rectangle of a
location of the kind `op` with the basis `b` that pass the test, by their masks. -/
theorem card_lpair_eq {op : CSSTower.Op (Fin 2)} {b : Bool} (h : lmembers op b = true) {N : ℕ}
    (hN : pairCount AGP.maskTest ((List.range 118).map (lmasks op b)) = N) :
    ((Finset.range 118 ×ˢ Finset.range 118).filter
      fun q => q.1 < q.2 ∧ lpair op b q.1 q.2 = true).card = N := by
  rw [← hN, pairCount_map_congr _ _ (lpair op b) _ fun n hn n' hn' =>
    maskTest_lmasks h (List.mem_range.mp hn) (List.mem_range.mp hn'), pairCount_range_eq_card]

/-- The kinds of locations in their own numbering: a `CNOT` from the block `0` to the block `1`,
and a wait, a preparation and a measurement of the basis `b` on the block `0`. -/
def LKind (op : CSSTower.Op (Fin 2)) (b : Bool) : Prop :=
  (op = .cnot 0 1 (by decide) ∧ b = false) ∨ op = .wait 0 ∨ op = .prep 0 ∨ op = .meas 0

/-- The data checked in the kernel for a kind of location: the effects of single faults lie in
`effK`, no single location is malignant, and the count of the malignant pairs. -/
def lcheck (op : CSSTower.Op (Fin 2)) (b : Bool) : ℕ × Bool :=
  (pairCount AGP.maskTest ((List.range 118).map (lmasks op b)),
    lmembers op b && ((List.range 118).map (lmasks op b)).all fun x => !AGP.maskTest x x)

theorem lcheck_cnot : lcheck (.cnot 0 1 (by decide)) false = (1531, true) := by
  decide +kernel

theorem lcheck_wait (b : Bool) : lcheck (.wait 0) b = (546, true) := by
  cases b <;> decide +kernel

theorem lcheck_prep (b : Bool) : lcheck (.prep 0) b = (128, true) := by
  cases b <;> decide +kernel

theorem lcheck_meas_false : lcheck (.meas 0) false = (84, true) := by
  decide +kernel

theorem lcheck_meas_true : lcheck (.meas 0) true = (88, true) := by
  decide +kernel

theorem lcheck_of_lKind {op : CSSTower.Op (Fin 2)} {b : Bool} (h : LKind op b) :
    (lcheck op b).1 ≤ 1531 ∧ (lcheck op b).2 = true := by
  rcases h with ⟨rfl, rfl⟩ | rfl | rfl | rfl
  · rw [lcheck_cnot]
    decide
  · rw [lcheck_wait]
    decide
  · rw [lcheck_prep]
    decide
  · cases b
    · rw [lcheck_meas_false]
      decide
    · rw [lcheck_meas_true]
      decide

/-- **At most `1531` malignant pairs** in the extended rectangle of a location (the `CNOT`; `546`
for a wait, `128` for a preparation, `84` or `88` for a measurement). -/
theorem card_lpair_le {op : CSSTower.Op (Fin 2)} {b : Bool} (h : LKind op b) :
    ((Finset.range 118 ×ˢ Finset.range 118).filter
      fun q => q.1 < q.2 ∧ lpair op b q.1 q.2 = true).card ≤ 1531 := by
  have hc := lcheck_of_lKind h
  simp only [lcheck, Bool.and_eq_true] at hc
  rw [card_lpair_eq hc.2.1 rfl]
  exact hc.1

/-- **No single location is malignant.** -/
theorem lpair_self {op : CSSTower.Op (Fin 2)} {b : Bool} (h : LKind op b) {n : ℕ} (hn : n < 118) :
    lpair op b n n = false := by
  have hc := (lcheck_of_lKind h).2
  simp only [lcheck, Bool.and_eq_true, List.all_map, List.all_eq_true] at hc
  have h' := hc.2 n (List.mem_range.mpr hn)
  simp only [Function.comp_apply, Bool.not_eq_eq_eq_not, Bool.not_true] at h'
  rwa [maskTest_lmasks hc.1 hn hn] at h'

end PostSelC4.Compile
