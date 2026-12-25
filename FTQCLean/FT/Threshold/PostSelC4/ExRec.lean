/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.AGP.CNOTExRec
import FTQCLean.FT.Threshold.AGP.MaskCount

/-!
# The `CNOT` exRec of the postselected `[[4, 2, 2]]` scheme and its malignant pairs

Aliferis, Gottesman and Preskill (arXiv:quant-ph/0703264, "AGP-PS" below) prove an accuracy
threshold for postselected quantum computation with the `[[4, 2, 2]]` code and error detection by
teleportation, the value quoted by Gottesman (L8920–8921, L13863). The number that drives it is
the count of malignant pairs of locations in the `CNOT` exRec (AGP-PS §12.1.3). This file writes
the exRec down location by location, in the Pauli-frame model of
`FTQCLean.FT.Threshold.AGP.CNOTExRec`, defines its notions of correctness, and reduces malignancy of
a pair to a test on the signatures of the faults of the two locations.

## The code and the circuit (AGP-PS §§11.1, 11.2, 12.1)

The code has the stabilizers `XXXX`, `ZZZZ`, one logical qubit with `X_L = XXII`, `Z_L = ZIZI`,
and a gauge qubit with `X_T = XIXI`, `Z_T = ZZII`.

* **Ancilla blocks** (AGP-PS Fig. 12): `|0⟩_L |+⟩_T` is `|+⟩` on the qubits `0, 1`, `|0⟩` on
  `2, 3` and `CNOT`s from `0` to `2` and from `1` to `3`; `|+⟩_L |0⟩_T` is `|+⟩, |0⟩, |+⟩, |0⟩`
  and `CNOT`s from `0` to `1` and from `2` to `3` (`PostSelC4.blockPrep`).
* **Error detection** (AGP-PS Fig. 14, `PostSelC4.ed`): two ancilla blocks `A₁`, `A₂` prepared in a
  logical Bell state by a transversal `CNOT`, and a transversal Bell measurement of the data block
  and `A₁` (`CNOT` from the data to `A₁`, `X` measurement of the data, `Z` measurement of `A₁`).
  In a `zED` the block `A₁` is `|+⟩_L |0⟩_T`, `A₂` is `|0⟩_L |+⟩_T` and the `CNOT` goes from
  `A₁` to `A₂`; in a `pED` the blocks are exchanged and the `CNOT` goes from `A₂` to `A₁`. The
  outcomes are checked against `XXXX`, `ZZZZ` and the gauge operator fixed by the input (`Z_T` in a
  `zED`, `X_T` in a `pED`); the logical outcomes update the Pauli frame of `A₂`, which is the
  output (`PostSelC4.frame`). `16 + 12 = 28` locations.
* **The `CNOT` exRec** (AGP-PS Fig. 21, `PostSelC4.exRec`): the leading `zED`s of the control and
  the target block, the transversal `CNOT`, the trailing `pED`s: `4 · 28 + 4 = 116` locations.
* **The contracted exRec** (AGP-PS Fig. 23, §12.1.2), used from the second level on: the
  preparation of a pair of an ancilla block together with its `CNOT`, and a `CNOT` of the Bell
  measurement together with its two measurements, are one location each: `12` locations per error
  detection, `52` in the exRec.

## The model

The two pictures are those of `FTQCLean.FT.Threshold.AGP.CNOTExRec` (the `X` components of the
errors, the `Z` components). The qubits are numbered `0, …, 3` (control data), `4, …, 7` (target
data), and `8 + 8 k, …` (`A₁`), `12 + 8 k, …` (`A₂`) for the error detection `k` (`0, 1` leading,
`2, 3` trailing). The Pauli frame updates of the leading error detections are applied as linear
steps without locations. The output of the leading error detections is copied to the bits
`40, …, 47` before the gate, the output of the gate to the bits `48, …, 55` after it.

## Correctness (AGP-PS §§5, 6.4)

A block at the input of the exRec is in mode `A` when the exRec before it is good: its input is a
codeword from an ideal encoder. It is in mode `B` when that exRec is bad: its input is arbitrary,
and the reference is the logical value that an ideal decoder reads at the output of the leading
error detection (B-correctness). A truncation removes one trailing error detection (weak
correctness). In all cases the statement is after postselection: the exRec is **incorrect** under
a notion when every error detection it keeps accepts and the output of a block it keeps is not
the codeword of the ideal `CNOT` applied to the references, the gauge qubit in `|+⟩_T` (the
decoder of AGP-PS Fig. 22(a): the output must commute with `ZZZZ`, `XXXX` and `X_T`). A set of
locations is **malignant** (Definition 14.7) for a list of notions when, for one of them, some
input errors on the blocks in mode `B` and some Pauli faults on the set make the exRec incorrect.

## Main definitions

* `PostSelC4.ed`, `PostSelC4.exRec`, `PostSelC4.steps`: the circuit.
* `PostSelC4.Accepts`, `PostSelC4.Fails`, `PostSelC4.IsMalignant`, `PostSelC4.correctness`,
  `PostSelC4.weakCorrectness`.
* `PostSelC4.sigSweep`, `PostSelC4.inOK`, `PostSelC4.PairCrit`, `PostSelC4.pairTest`: the
  signatures of the faults and the test of a pair.

## Main statements

* `PostSelC4.length_exRec_false`, `PostSelC4.length_exRec_true`: `116` and `52` locations.
* `PostSelC4.isMalignant_pair_iff`: a pair is malignant exactly when the signatures of its two
  locations pass the test, the input errors in mode `B` having been chosen
  (`PostSelC4.exists_input_iff`).
* `PostSelC4.card_eq_pairCount`, `PostSelC4.not_isMalignant_singleton_of`: the count of malignant
  pairs (`PostSelC4.malCount`) as a pair count of a list, and single locations.

Source: P. Aliferis, D. Gottesman and J. Preskill, *Accuracy threshold for postselected quantum
computation*, arXiv:quant-ph/0703264, §§5, 6.4, 10, 11.1, 11.2, 12.1 and Figs. 12, 14, 21–23;
D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 31 March 2026),
Definition 14.7, L8916–8921, L13860–13863.
-/

namespace PostSelC4

open FrameCircuit MaskCount
open AGP (Pic)

/-! ### Locations -/

/-- A location of the `[[4, 2, 2]]` exRecs: an elementary location of a CSS circuit, or, in the
contracted exRecs, a combined gadget counted as one location. -/
inductive Op where
  /-- An elementary location. -/
  | elem (o : AGP.Op)
  /-- `|+⟩` on `a`, `|0⟩` on `b` and a `CNOT` from `a` to `b`, with a Pauli fault on `a, b` after
  it: one location of the contracted exRec. -/
  | bellPrep (a b : ℕ)
  /-- A `CNOT` from `c` to `t` and the measurements of `X` on `c` and `Z` on `t`, with a Pauli
  fault on `c, t` before it: one location of the contracted exRec. -/
  | bellMeas (c t : ℕ)

/-- The steps of the location `l` in the picture `p`. -/
def Op.steps (l : ℕ) : Op → Pic → List Step
  | elem o, p => o.steps l p
  | bellPrep a b, .X => [.lin a a, .lin b b, .lin a b, .fault l [a, b]]
  | bellPrep a b, .Z => [.lin a a, .lin b b, .lin b a, .fault l [a, b]]
  | bellMeas c t, .X => [.fault l [c, t], .lin c t]
  | bellMeas c t, .Z => [.fault l [c, t], .lin t c]

/-- The steps of a list of locations numbered from `l`. -/
def stepsFrom (p : Pic) : ℕ → List Op → List Step
  | _, [] => []
  | l, o :: os => o.steps l p ++ stepsFrom p (l + 1) os

/-- Four locations. -/
def four (f : ℕ → Op) : List Op :=
  (List.range 4).map f

/-- A pair of qubits of an ancilla block: `|+⟩` on `a`, `|0⟩` on `b` and a `CNOT` from `a` to `b`;
three locations, or one in the contracted exRec (`con`). -/
def pairPrep (con : Bool) (a b : ℕ) : List Op :=
  if con then [.bellPrep a b] else [.elem (.prepP a), .elem (.prep0 b), .elem (.cnot a b)]

/-- **The ancilla blocks** of AGP-PS Fig. 12 on the qubits `A, …, A + 3`: `|0⟩_L |+⟩_T`
(`zeroL`, pairs `(0, 2), (1, 3)`) or `|+⟩_L |0⟩_T` (pairs `(0, 1), (2, 3)`). -/
def blockPrep (con : Bool) (A : ℕ) (zeroL : Bool) : List Op :=
  if zeroL then pairPrep con A (A + 2) ++ pairPrep con (A + 1) (A + 3)
  else pairPrep con A (A + 1) ++ pairPrep con (A + 2) (A + 3)

/-- The first qubit of the ancilla block `A₁` of the error detection `k`. -/
def anc1 (k : ℕ) : ℕ := 8 + 8 * k

/-- The first qubit of the ancilla block `A₂` of the error detection `k`, its output. -/
def anc2 (k : ℕ) : ℕ := 12 + 8 * k

/-- **Error detection by teleportation** (AGP-PS Fig. 14) of the block from the qubit `D`, with the
ancilla blocks of index `k`: a `zED` (`z`) or a `pED`. -/
def ed (con : Bool) (D k : ℕ) (z : Bool) : List Op :=
  blockPrep con (anc1 k) (!z) ++ blockPrep con (anc2 k) z ++
    four (fun i => if z then .elem (.cnot (anc1 k + i) (anc2 k + i))
      else .elem (.cnot (anc2 k + i) (anc1 k + i))) ++
    if con then four fun i => .bellMeas (D + i) (anc1 k + i)
    else four (fun i => .elem (.cnot (D + i) (anc1 k + i))) ++
      four (fun i => .elem (.measX (D + i))) ++ four (fun i => .elem (.measZ (anc1 k + i)))

/-- The number of locations of an error detection: `28`, or `12` contracted. -/
def edLen (con : Bool) : ℕ := if con then 12 else 28

/-- The transversal `CNOT` from the output of the leading error detection of the control block to
that of the target block. -/
def ga : List Op :=
  four fun i => .elem (.cnot (anc2 0 + i) (anc2 1 + i))

/-- **The `CNOT` exRec** of AGP-PS Fig. 21 (contracted for `con`, Fig. 23): the leading `zED`s,
the gate, the trailing `pED`s. Location `l` is its entry `l`. -/
def exRec (con : Bool) : List Op :=
  ed con 0 0 true ++ ed con 4 1 true ++ ga ++ ed con (anc2 0) 2 false ++ ed con (anc2 1) 3 false

/-- The `CNOT` exRec has `4 · 28 + 4 = 116` locations (AGP-PS §12.1.2). -/
theorem length_exRec_false : (exRec false).length = 116 := by decide +kernel

/-- The contracted `CNOT` exRec has `4 · 12 + 4 = 52` locations (AGP-PS §12.1.2). -/
theorem length_exRec_true : (exRec true).length = 52 := by decide +kernel

/-! ### The frame circuit -/

/-- **The Pauli frame update** after the error detection `k` of the block from `D`: an odd outcome
of `Z_L ⊗ Z_L` (the `Z` outcomes of `A₁` at `0, 2`) applies `X_L = XXII` to `A₂`, an odd outcome of
`X_L ⊗ X_L` (the `X` outcomes of the data at `0, 1`) applies `Z_L = ZIZI`. -/
def frame (D k : ℕ) : Pic → List Step
  | .X => [.lin (anc1 k) (anc2 k), .lin (anc1 k + 2) (anc2 k), .lin (anc1 k) (anc2 k + 1),
      .lin (anc1 k + 2) (anc2 k + 1)]
  | .Z => [.lin D (anc2 k), .lin (D + 1) (anc2 k), .lin D (anc2 k + 2),
      .lin (D + 1) (anc2 k + 2)]

/-- The copy of the block from `a` into the bits from `b`. -/
def snap (a b : ℕ) : List Step :=
  (List.range 4).map fun i => .lin (a + i) (b + i)

/-- The frame circuit of the exRec in the picture `p`. It is irreducible: elaboration never needs
its value, and unfolding it to find the head of a list stalls on the open `con`; the kernel
computations of `FTQCLean.FT.Threshold.PostSelC4.Count` see through it. -/
@[irreducible] def steps (con : Bool) (p : Pic) : List Step :=
  stepsFrom p 0 (ed con 0 0 true) ++ frame 0 0 p ++
    stepsFrom p (edLen con) (ed con 4 1 true) ++ frame 4 1 p ++
    snap (anc2 0) 40 ++ snap (anc2 1) 44 ++ stepsFrom p (2 * edLen con) ga ++
    snap (anc2 0) 48 ++ snap (anc2 1) 52 ++
    stepsFrom p (2 * edLen con + 4) (ed con (anc2 0) 2 false ++ ed con (anc2 1) 3 false)

/-- The state of the picture `p` after the exRec, with input error `u` on the data blocks and the
fault components `φ`. -/
def final (con : Bool) (p : Pic) (φ : ℕ → ℕ) (u : ℕ) : ℕ :=
  run φ (steps con p) u

/-! ### What the classical processing reads -/

/-- The parity of the bits of `s` at the positions `qs`. -/
def parity (s : ℕ) : List ℕ → ℕ
  | [] => 0
  | q :: qs => (if s.testBit q then 1 else 0) ^^^ parity s qs

/-- The parities of `s` at the lists `fs`, the first in bit `0`. -/
def pack (s : ℕ) : List (List ℕ) → ℕ
  | [] => 0
  | qs :: fs => parity s qs ^^^ pack s fs <<< 1

/-- The four qubits of a block. -/
def blk (b : ℕ) : List ℕ :=
  [b, b + 1, b + 2, b + 3]

/-- **The parities read in the picture `p`**, bit by bit.

* `X` picture. Checks (the `Z` outcomes of the blocks `A₁`): `ZZZZ` and `Z_T` of the leading
  `zED` of the control block (bits `0, 1`) and of the target block (`2, 3`), `ZZZZ` of the
  trailing `pED`s (`4, 5`). Output and reference: the `ZZZZ` syndrome and the logical `X` error
  (odd overlap with `Z_L = ZIZI`) of the output of the control block (`6, 7`) and of the target
  block (`8, 9`); the logical `X` error of the output of the leading error detections (`10, 11`).
* `Z` picture. Checks (the `X` outcomes of the data blocks): `XXXX` of the leading `zED`s
  (`0, 1`), `XXXX` and `X_T` of the trailing `pED` of the control block (`2, 3`) and of the target
  block (`4, 5`). Output and reference: the `XXXX` and `X_T` syndromes and the logical `Z` error
  (odd overlap with `X_L = XXII`) of the output of the control block (`6, 7, 8`) and of the target
  block (`9, 10, 11`); the logical `Z` error of the output of the leading error detections
  (`12, 13`). -/
def features : Pic → List (List ℕ)
  | .X => [blk (anc1 0), [anc1 0, anc1 0 + 1], blk (anc1 1), [anc1 1, anc1 1 + 1], blk (anc1 2),
      blk (anc1 3), blk 48, [48, 50], blk 52, [52, 54], [40, 42], [44, 46]]
  | .Z => [blk 0, blk 4, blk (anc2 0), [anc2 0, anc2 0 + 2], blk (anc2 1), [anc2 1, anc2 1 + 2],
      blk 48, [48, 50], [48, 49], blk 52, [52, 54], [52, 53], [40, 41], [44, 45]]

/-- **The signature** of a state in the picture `p`: the parities of `PostSelC4.features`. -/
def sig (p : Pic) (s : ℕ) : ℕ :=
  pack s (features p)

/-! ### Notions of correctness -/

/-- The mode of an input block: `A` after a good exRec, `B` after a bad one (AGP-PS §5). -/
inductive Mode where
  | A
  | B
  deriving DecidableEq

/-- The trailing error detection removed by a truncation (AGP-PS §6.4): none, that of the control
block, or that of the target block. -/
inductive Cut where
  | none
  | ctl
  | tgt
  deriving DecidableEq

/-- A notion of correctness of the `CNOT` exRec: the modes of the control and the target block,
and the truncation. -/
abbrev Notion : Type :=
  Mode × Mode × Cut

/-- The notions of correctness of AGP-PS §5: `AA`, `AB`, `BA`, `BB`, untruncated. -/
def correctness : List Notion :=
  [(.A, .A, .none), (.A, .B, .none), (.B, .A, .none), (.B, .B, .none)]

/-- The notions of weak correctness of AGP-PS §6.4: one trailing error detection removed. -/
def weakCorrectness : List Notion :=
  [(.A, .A, .ctl), (.A, .A, .tgt), (.A, .B, .ctl), (.A, .B, .tgt), (.B, .A, .ctl), (.B, .A, .tgt),
    (.B, .B, .ctl), (.B, .B, .tgt)]

/-- The check bits of `PostSelC4.features` of the error detections that the notion `n` keeps: the
leading ones, and the trailing ones not removed. -/
def accMask (n : Notion) : Pic → ℕ
  | .X => 15 ||| (if n.2.2 = .ctl then 0 else 16) ||| (if n.2.2 = .tgt then 0 else 32)
  | .Z => 3 ||| (if n.2.2 = .ctl then 0 else 12) ||| (if n.2.2 = .tgt then 0 else 48)

/-- The check bits of the leading error detections of the blocks in mode `B`. -/
def leadMask (n : Notion) : Pic → ℕ
  | .X => (if n.1 = .B then 3 else 0) ||| (if n.2.1 = .B then 12 else 0)
  | .Z => (if n.1 = .B then 1 else 0) ||| (if n.2.1 = .B then 2 else 0)

/-- The check bits that remain once the input errors of the blocks in mode `B` are chosen. -/
def accRedMask (n : Notion) (p : Pic) : ℕ :=
  accMask n p ^^^ leadMask n p

/-- The reference of a block: none in mode `A`, the decoded output `r` of its leading error
detection in mode `B`. -/
def refBit : Mode → Bool → Bool
  | .A, _ => false
  | .B, r => r

/-- **The output is wrong**, read on the output and reference bits `t` (the signature without its
six check bits): a block kept by the truncation has a nonzero syndrome or a logical error other
than the ideal `CNOT` of the references. A `CNOT` copies the logical `X` error of the control
into the target and the logical `Z` error of the target into the control. -/
def failBits (n : Notion) : Pic → ℕ → Bool
  | .X, t =>
    let rc := refBit n.1 (t.testBit 4)
    let rt := refBit n.2.1 (t.testBit 5)
    (n.2.2 != .ctl && (t.testBit 0 || t.testBit 1 != rc)) ||
      (n.2.2 != .tgt && (t.testBit 2 || t.testBit 3 != (rc ^^ rt)))
  | .Z, t =>
    let rc := refBit n.1 (t.testBit 6)
    let rt := refBit n.2.1 (t.testBit 7)
    (n.2.2 != .ctl && (t.testBit 0 || t.testBit 1 || t.testBit 2 != (rc ^^ rt))) ||
      (n.2.2 != .tgt && (t.testBit 3 || t.testBit 4 || t.testBit 5 != rt))

/-- **Every error detection kept by the notion `n` accepts** in the picture `p`; the leading ones
in both modes, B-correctness being a statement after postselection on them too. -/
def Accepts (n : Notion) (p : Pic) (s : ℕ) : Prop :=
  sig p s &&& accMask n p = 0

/-- **The exRec is incorrect** under the notion `n` in the picture `p`. -/
def Fails (n : Notion) (p : Pic) (s : ℕ) : Prop :=
  failBits n p (sig p s >>> 6) = true

/-- The data qubits of the input blocks in mode `B`. -/
def inQ (n : Notion) : List ℕ :=
  (if n.1 = .B then [0, 1, 2, 3] else []) ++ (if n.2.1 = .B then [4, 5, 6, 7] else [])

/-- The input error `f` on the blocks in mode `B` (bit `j` of `f` on the qubit `(inQ n)[j]`); the
blocks in mode `A` come from an ideal encoder. -/
def inErr (n : Notion) (f : ℕ) : ℕ :=
  combine ((inQ n).map (2 ^ ·)) f

/-- **A malignant set of locations** of the `CNOT` exRec (contracted for `con`) for the notions
`ns` (Definition 14.7; AGP-PS §§10, 12.1.3): for one of the notions, some input errors on the blocks
in mode `B` and some Pauli faults on the locations of `S` (an `X` and a `Z` component at each)
make every error detection kept accept and the exRec incorrect. -/
def IsMalignant (con : Bool) (ns : List Notion) (S : Finset ℕ) : Prop :=
  ∃ n ∈ ns, ∃ fX fZ : ℕ, ∃ φX φZ : ℕ → ℕ, (∀ l ∉ S, φX l = 0 ∧ φZ l = 0) ∧
    Accepts n .X (final con .X φX (inErr n fX)) ∧ Accepts n .Z (final con .Z φZ (inErr n fZ)) ∧
    (Fails n .X (final con .X φX (inErr n fX)) ∨ Fails n .Z (final con .Z φZ (inErr n fZ)))

/-! ### Linearity -/

theorem parity_xor (a b : ℕ) (qs : List ℕ) : parity (a ^^^ b) qs = parity a qs ^^^ parity b qs := by
  induction qs with
  | nil => simp [parity]
  | cons q qs ih =>
    simp only [parity, Nat.testBit_xor, ih]
    rw [ite_xor_xor]
    xor_ac

theorem pack_xor (a b : ℕ) (fs : List (List ℕ)) : pack (a ^^^ b) fs = pack a fs ^^^ pack b fs := by
  induction fs with
  | nil => simp [pack]
  | cons qs fs ih =>
    simp only [pack, parity_xor, ih, Nat.shiftLeft_xor_distrib]
    xor_ac

theorem sig_xor (p : Pic) (a b : ℕ) : sig p (a ^^^ b) = sig p a ^^^ sig p b :=
  pack_xor a b _

theorem sig_zero (p : Pic) : sig p 0 = 0 := by
  simpa using sig_xor p 0 0

/-! ### The sweep in signature space -/

/-- The signatures of the unit errors at the end of the exRec. -/
def sigBasis (p : Pic) : List ℕ :=
  (List.range 56).map fun b => sig p (2 ^ b)

/-- **The sweep of the exRec in signature space**: the signature of the effect of every bit at
the start, and the signatures of the effects of the fault components at every location. -/
def sigSweep (con : Bool) (p : Pic) : List ℕ × List (ℕ × List ℕ) :=
  sweepWith (sigBasis p) (steps con p)

/-- The signatures of the effects of the fault components at the location `l`. -/
abbrev sigsAt (con : Bool) (p : Pic) (l : ℕ) : List ℕ :=
  vsAt (sigSweep con p).2 l

/-- The signatures of the effects of the input errors of the blocks in mode `B`. -/
def inSigs (con : Bool) (n : Notion) (p : Pic) : List ℕ :=
  (inQ n).map (getE (sigSweep con p).1)

theorem sigSweep_eq {con : Bool} {p : Pic} (hwf : WF 56 (steps con p)) :
    sigSweep con p = ((sweep 56 (steps con p)).1.map (sig p),
      (sweep 56 (steps con p)).2.map fun e => (e.1, e.2.map (sig p))) := by
  rw [sweep_eq_sweepWith, sigSweep, sigBasis, ← sweepWith_map (sig_xor p) (by simp) hwf,
    List.map_map]
  rfl

theorem lt_of_mem_inQ {n : Notion} {q : ℕ} (hq : q ∈ inQ n) : q < 56 := by
  simp only [inQ, List.mem_append] at hq
  rcases hq with hq | hq <;> split_ifs at hq <;> simp at hq <;> omega

/-- **The signature of a final state**: the signature of the input errors plus the sum of the
signatures of the fault components. -/
theorem sig_final {con : Bool} {p : Pic} (hwf : WF 56 (steps con p)) (n : Notion) (φ : ℕ → ℕ)
    (f : ℕ) :
    sig p (final con p φ (inErr n f)) =
      combine (inSigs con n p) f ^^^ tabEval φ (sigSweep con p).2 := by
  have hlen : (sweep 56 (steps con p)).1.length = 56 := length_sweep_fst _ _
  have hin : ∀ q ∈ inQ n, sig p (run (fun _ => 0) (steps con p) (2 ^ q)) =
      getE (sigSweep con p).1 q := by
    intro q hq
    have hq' := lt_of_mem_inQ hq
    rw [sigSweep_eq hwf, getE_map (by omega), getE_sweep hwf hq']
  have h1 : sig p (run (fun _ => 0) (steps con p) (combine ((inQ n).map (2 ^ ·)) f)) =
      combine (inSigs con n p) f := by
    rw [run_zero_combine_pow, combine_map (sig_xor p), List.map_map, inSigs]
    exact congrArg (fun vs => combine vs f) (List.map_congr_left fun q hq => hin q hq)
  have h2 : sig p (run φ (steps con p) 0) = tabEval φ (sigSweep con p).2 := by
    rw [run_eq_tabEval hwf, tabEval_map (sig_xor p), sigSweep_eq hwf]
  unfold final inErr
  rw [run_eq_xor, sig_xor, h1, h2]

/-! ### The input errors of the blocks in mode `B` -/

/-- **The certificate of the input errors** under the notion `n` in the picture `p`: their
signatures touch no check bit that remains (`accRedMask`), do not change whether the output is
wrong (they shift the reference and the output alike), and can cancel any value of the checks of
the leading error detections of the blocks in mode `B`. -/
def inOK (con : Bool) (n : Notion) (p : Pic) : Bool :=
  (inSigs con n p).all (fun d => d &&& accRedMask n p == 0 &&
      (List.range (2 ^ 8)).all fun t => failBits n p (t ^^^ (d >>> 6) % 2 ^ 8) == failBits n p t) &&
    (List.range (2 ^ 6)).all fun c =>
      (span (inSigs con n p)).any fun d => (c ^^^ d) &&& leadMask n p == 0

theorem testBit_mod_256 {t i : ℕ} (h : i < 8) : (t % 256).testBit i = t.testBit i := by
  rw [show (256 : ℕ) = 2 ^ 8 from rfl, Nat.testBit_mod_two_pow]
  simp [h]

theorem failBits_mod (n : Notion) (p : Pic) (t : ℕ) :
    failBits n p (t % 2 ^ 8) = failBits n p t := by
  rw [show (2 : ℕ) ^ 8 = 256 from rfl]
  cases p
  · simp only [failBits, testBit_mod_256 (show 0 < 8 by decide),
      testBit_mod_256 (show 1 < 8 by decide), testBit_mod_256 (show 2 < 8 by decide),
      testBit_mod_256 (show 3 < 8 by decide), testBit_mod_256 (show 4 < 8 by decide),
      testBit_mod_256 (show 5 < 8 by decide)]
  · simp only [failBits, testBit_mod_256 (show 0 < 8 by decide),
      testBit_mod_256 (show 1 < 8 by decide), testBit_mod_256 (show 2 < 8 by decide),
      testBit_mod_256 (show 3 < 8 by decide), testBit_mod_256 (show 4 < 8 by decide),
      testBit_mod_256 (show 5 < 8 by decide), testBit_mod_256 (show 6 < 8 by decide),
      testBit_mod_256 (show 7 < 8 by decide)]

theorem failBits_xor_combine {n : Notion} {p : Pic} {vs : List ℕ}
    (h : ∀ d ∈ vs, ∀ t < 2 ^ 8, failBits n p (t ^^^ (d >>> 6) % 2 ^ 8) = failBits n p t)
    (f t : ℕ) : failBits n p (t ^^^ combine vs f >>> 6) = failBits n p t := by
  induction vs generalizing f t with
  | nil => simp [combine]
  | cons d vs ih =>
    rw [combine_cons, Nat.shiftRight_xor_distrib, ← Nat.xor_assoc,
      ih (fun d' hd' => h d' (List.mem_cons_of_mem _ hd'))]
    split_ifs
    · rw [← failBits_mod n p (t ^^^ d >>> 6), Nat.xor_mod_two_pow,
        h d List.mem_cons_self _ (Nat.mod_lt _ (Nat.two_pow_pos _)), failBits_mod]
    · simp

theorem combine_and_eq_zero {vs : List ℕ} {m : ℕ} (h : ∀ d ∈ vs, d &&& m = 0) (f : ℕ) :
    combine vs f &&& m = 0 := by
  induction vs generalizing f with
  | nil => simp [combine]
  | cons d vs ih =>
    rw [combine_cons, Nat.and_xor_distrib_right,
      ih (fun d' hd' => h d' (List.mem_cons_of_mem _ hd'))]
    split_ifs
    · simp [h d List.mem_cons_self]
    · simp

theorem and_eq_mod_and {x m k : ℕ} (hm : m < 2 ^ k) : x &&& m = x % 2 ^ k &&& m := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and, Nat.testBit_mod_two_pow]
  by_cases hi : i < k
  · simp [hi]
  · have : m.testBit i = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hm (Nat.pow_le_pow_right Nat.two_pos (not_lt.mp hi)))
    simp [this]

theorem accMask_eq (n : Notion) (p : Pic) : accMask n p = accRedMask n p ||| leadMask n p := by
  obtain ⟨m₁, m₂, c⟩ := n
  cases m₁ <;> cases m₂ <;> cases c <;> cases p <;> decide

theorem accRedMask_and (n : Notion) (p : Pic) :
    accMask n p &&& accRedMask n p = accRedMask n p := by
  obtain ⟨m₁, m₂, c⟩ := n
  cases m₁ <;> cases m₂ <;> cases c <;> cases p <;> decide

theorem leadMask_lt (n : Notion) (p : Pic) : leadMask n p < 2 ^ 6 := by
  obtain ⟨m₁, m₂, c⟩ := n
  cases m₁ <;> cases m₂ <;> cases c <;> cases p <;> decide

/-- **Choosing the input errors of the blocks in mode `B`**: some input error makes the error
detections accept and the exRec incorrect at the signature `σ` of the faults exactly when the
checks that remain are zero and the output is wrong. -/
theorem exists_input_iff {con : Bool} {n : Notion} {p : Pic} (hok : inOK con n p = true)
    (σ : ℕ) :
    (∃ f, (combine (inSigs con n p) f ^^^ σ) &&& accMask n p = 0 ∧
        failBits n p ((combine (inSigs con n p) f ^^^ σ) >>> 6) = true) ↔
      σ &&& accRedMask n p = 0 ∧ failBits n p (σ >>> 6) = true := by
  simp only [inOK, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, List.mem_range,
    List.any_eq_true] at hok
  obtain ⟨hd, hc⟩ := hok
  have hacc : ∀ f, combine (inSigs con n p) f &&& accRedMask n p = 0 :=
    combine_and_eq_zero fun d hdm => (hd d hdm).1
  have hfail : ∀ f, failBits n p ((combine (inSigs con n p) f ^^^ σ) >>> 6) =
      failBits n p (σ >>> 6) := by
    intro f
    rw [Nat.shiftRight_xor_distrib, Nat.xor_comm]
    exact failBits_xor_combine (fun d hdm t ht => (hd d hdm).2 t ht) f _
  constructor
  · rintro ⟨f, hA, hF⟩
    refine ⟨?_, by rwa [hfail] at hF⟩
    have h := congrArg (· &&& accRedMask n p) hA
    simp only [Nat.zero_and, Nat.and_assoc, accRedMask_and, Nat.and_xor_distrib_right, hacc,
      Nat.zero_xor] at h
    exact h
  · rintro ⟨hA, hF⟩
    obtain ⟨d, hdm, hdc⟩ := hc (σ % 2 ^ 6) (Nat.mod_lt _ (Nat.two_pow_pos _))
    obtain ⟨f, rfl⟩ := mem_span.mp hdm
    refine ⟨f, ?_, by rw [hfail]; exact hF⟩
    rw [accMask_eq, Nat.and_or_distrib_left, Nat.or_eq_zero_iff, Nat.and_xor_distrib_right, hacc,
      hA, Nat.xor_zero]
    refine ⟨rfl, ?_⟩
    rw [and_eq_mod_and (leadMask_lt n p), Nat.xor_mod_two_pow] at hdc ⊢
    rw [Nat.xor_comm]
    rwa [Nat.mod_mod_of_dvd _ (dvd_refl _)] at hdc

/-- The labels of the sweep, from the labels of the circuit. -/
theorem map_fst_sigSweep {con : Bool} {p : Pic}
    (h : labels (steps con p) = List.range (4 * edLen con + 4)) :
    (sigSweep con p).2.map Prod.fst = List.range (sigSweep con p).2.length := by
  have h1 : (sigSweep con p).2.map Prod.fst = labels (steps con p) := map_fst_sweepWith _ _
  have h2 : (sigSweep con p).2.length = 4 * edLen con + 4 := by
    rw [← List.length_map (f := Prod.fst), h1, h, List.length_range]
  rw [h1, h2, h]

/-- Malignancy for fewer notions implies malignancy for more. -/
theorem IsMalignant.mono {con : Bool} {ns ns' : List Notion} (h : ∀ n ∈ ns, n ∈ ns')
    {S : Finset ℕ} (hm : IsMalignant con ns S) : IsMalignant con ns' S := by
  obtain ⟨n, hn, rest⟩ := hm
  exact ⟨n, h n hn, rest⟩

/-! ### Malignant pairs in terms of signatures -/

/-- The test of a signature `σ` of the faults under the notions `ns` in the picture `p`. -/
def dec (ns : List Notion) (p : Pic) (σ : ℕ) : Bool :=
  ns.any fun n => σ &&& accRedMask n p == 0 && failBits n p (σ >>> 6)

/-- In the picture `p`, a signature of the location `a` plus a signature of the location `b`
passes the test of the notions `ns`. -/
def PairCrit (con : Bool) (ns : List Notion) (p : Pic) (a b : ℕ) : Prop :=
  ∃ v ∈ span (sigsAt con p a), ∃ w ∈ span (sigsAt con p b), dec ns p (v ^^^ w) = true

theorem exists_iff_pair {con : Bool} {p : Pic} (hwf : WF 56 (steps con p))
    (hlab : (sigSweep con p).2.map Prod.fst = List.range (sigSweep con p).2.length)
    {n : Notion} (hok : inOK con n p = true) {a b : ℕ} (hab : a ≠ b) :
    (∃ f : ℕ, ∃ φ : ℕ → ℕ, (∀ l, l ≠ a → l ≠ b → φ l = 0) ∧
      Accepts n p (final con p φ (inErr n f)) ∧ Fails n p (final con p φ (inErr n f))) ↔
    ∃ v ∈ span (sigsAt con p a), ∃ w ∈ span (sigsAt con p b),
      (v ^^^ w) &&& accRedMask n p = 0 ∧ failBits n p ((v ^^^ w) >>> 6) = true := by
  constructor
  · rintro ⟨f, φ, hφ, hA, hF⟩
    unfold Accepts at hA
    unfold Fails at hF
    rw [sig_final hwf, tabEval_pair hlab hab hφ] at hA hF
    exact ⟨_, combine_mem_span _ _, _, combine_mem_span _ _,
      (exists_input_iff hok _).mp ⟨f, hA, hF⟩⟩
  · rintro ⟨v, hv, w, hw, h⟩
    obtain ⟨f, hA, hF⟩ := (exists_input_iff hok _).mpr h
    obtain ⟨g, rfl⟩ := mem_span.mp hv
    obtain ⟨g', rfl⟩ := mem_span.mp hw
    let φ : ℕ → ℕ := fun l => if l = a then g else if l = b then g' else 0
    have hφ : ∀ l, l ≠ a → l ≠ b → φ l = 0 := fun l hla hlb => by simp [φ, hla, hlb]
    have hφa : φ a = g := by simp [φ]
    have hφb : φ b = g' := by simp [φ, Ne.symm hab]
    refine ⟨f, φ, hφ, ?_, ?_⟩
    · unfold Accepts
      rw [sig_final hwf, tabEval_pair hlab hab hφ, hφa, hφb]
      exact hA
    · unfold Fails
      rw [sig_final hwf, tabEval_pair hlab hab hφ, hφa, hφb]
      exact hF

theorem final_zero (con : Bool) (p : Pic) (n : Notion) :
    final con p (fun _ => 0) (inErr n 0) = 0 := by
  rw [inErr, combine_zero]
  exact run_zero_zero _

theorem accepts_zero (n : Notion) (p : Pic) : Accepts n p 0 := by
  rw [Accepts, sig_zero, Nat.zero_and]

theorem mem_pair_iff {a b l : ℕ} : l ∉ ({a, b} : Finset ℕ) ↔ l ≠ a ∧ l ≠ b := by
  simp

theorem dec_eq_true_iff {ns : List Notion} {p : Pic} {σ : ℕ} :
    dec ns p σ = true ↔ ∃ n ∈ ns, σ &&& accRedMask n p = 0 ∧ failBits n p (σ >>> 6) = true := by
  simp [dec]

/-- **Malignant pairs in terms of signatures**, given the certificates of the sweep and of the
input errors. -/
theorem isMalignant_pair_iff {con : Bool} {ns : List Notion} (hwf : ∀ p, WF 56 (steps con p))
    (hlab : ∀ p, (sigSweep con p).2.map Prod.fst = List.range (sigSweep con p).2.length)
    (hok : ∀ n ∈ ns, ∀ p, inOK con n p = true) {a b : ℕ} (hab : a ≠ b) :
    IsMalignant con ns {a, b} ↔ PairCrit con ns .X a b ∨ PairCrit con ns .Z a b := by
  constructor
  · rintro ⟨n, hn, fX, fZ, φX, φZ, hsupp, hAX, hAZ, hF⟩
    have hs : ∀ l, l ≠ a → l ≠ b → φX l = 0 ∧ φZ l = 0 :=
      fun l hla hlb => hsupp l (mem_pair_iff.mpr ⟨hla, hlb⟩)
    rcases hF with hF | hF
    · obtain ⟨v, hv, w, hw, h⟩ := (exists_iff_pair (hwf .X) (hlab .X) (hok n hn .X) hab).mp
        ⟨fX, φX, fun l hla hlb => (hs l hla hlb).1, hAX, hF⟩
      exact Or.inl ⟨v, hv, w, hw, dec_eq_true_iff.mpr ⟨n, hn, h⟩⟩
    · obtain ⟨v, hv, w, hw, h⟩ := (exists_iff_pair (hwf .Z) (hlab .Z) (hok n hn .Z) hab).mp
        ⟨fZ, φZ, fun l hla hlb => (hs l hla hlb).2, hAZ, hF⟩
      exact Or.inr ⟨v, hv, w, hw, dec_eq_true_iff.mpr ⟨n, hn, h⟩⟩
  · rintro (⟨v, hv, w, hw, h⟩ | ⟨v, hv, w, hw, h⟩)
    · obtain ⟨n, hn, h⟩ := dec_eq_true_iff.mp h
      obtain ⟨f, φ, hφ, hA, hF⟩ :=
        (exists_iff_pair (hwf .X) (hlab .X) (hok n hn .X) hab).mpr ⟨v, hv, w, hw, h⟩
      refine ⟨n, hn, f, 0, φ, fun _ => 0, fun l hl => ?_, hA, ?_, Or.inl hF⟩
      · obtain ⟨hla, hlb⟩ := mem_pair_iff.mp hl
        exact ⟨hφ l hla hlb, rfl⟩
      · rw [final_zero]
        exact accepts_zero _ _
    · obtain ⟨n, hn, h⟩ := dec_eq_true_iff.mp h
      obtain ⟨f, φ, hφ, hA, hF⟩ :=
        (exists_iff_pair (hwf .Z) (hlab .Z) (hok n hn .Z) hab).mpr ⟨v, hv, w, hw, h⟩
      refine ⟨n, hn, 0, f, fun _ => 0, φ, fun l hl => ?_, ?_, hA, Or.inr hF⟩
      · obtain ⟨hla, hlb⟩ := mem_pair_iff.mp hl
        exact ⟨rfl, hφ l hla hlb⟩
      · rw [final_zero]
        exact accepts_zero _ _

/-- A malignant single location gives the test of the pair `a, a`. -/
theorem pairCrit_of_isMalignant_singleton {con : Bool} {ns : List Notion}
    (hwf : ∀ p, WF 56 (steps con p))
    (hlab : ∀ p, (sigSweep con p).2.map Prod.fst = List.range (sigSweep con p).2.length)
    (hok : ∀ n ∈ ns, ∀ p, inOK con n p = true) {a : ℕ} (h : IsMalignant con ns {a}) :
    PairCrit con ns .X a a ∨ PairCrit con ns .Z a a := by
  obtain ⟨n, hn, fX, fZ, φX, φZ, hsupp, hAX, hAZ, hF⟩ := h
  have hs : ∀ l, l ≠ a → φX l = 0 ∧ φZ l = 0 := fun l hla => hsupp l (by simpa using hla)
  have key : ∀ p f (φ : ℕ → ℕ), (∀ l, l ≠ a → φ l = 0) →
      Accepts n p (final con p φ (inErr n f)) → Fails n p (final con p φ (inErr n f)) →
      PairCrit con ns p a a := by
    intro p f φ hφ hA hF
    unfold Accepts at hA
    unfold Fails at hF
    rw [sig_final (hwf p), tabEval_one (hlab p) hφ] at hA hF
    have h := (exists_input_iff (hok n hn p) _).mp ⟨f, hA, hF⟩
    refine ⟨_, combine_mem_span _ (φ a), _, combine_mem_span _ 0, ?_⟩
    rw [combine_zero, Nat.xor_zero]
    exact dec_eq_true_iff.mpr ⟨n, hn, h⟩
  rcases hF with hF | hF
  · exact Or.inl (key .X fX φX (fun l hl => (hs l hl).1) hAX hF)
  · exact Or.inr (key .Z fZ φZ (fun l hl => (hs l hl).2) hAZ hF)

/-! ### Counting -/

/-- The spans of the signatures of the locations of the exRec in the two pictures. -/
def locTab (con : Bool) : List (List ℕ × List ℕ) :=
  (List.range (4 * edLen con + 4)).map fun a => (span (sigsAt con .X a), span (sigsAt con .Z a))

/-- The test of a pair of locations on their spans. -/
def pairTest (ns : List Notion) (x y : List ℕ × List ℕ) : Bool :=
  (x.1.any fun v => y.1.any fun w => dec ns .X (v ^^^ w)) ||
    (x.2.any fun v => y.2.any fun w => dec ns .Z (v ^^^ w))

theorem length_locTab (con : Bool) : (locTab con).length = 4 * edLen con + 4 := by
  simp [locTab]

theorem pairTest_iff {con : Bool} {ns : List Notion} {a b : ℕ} (ha : a < 4 * edLen con + 4)
    (hb : b < 4 * edLen con + 4) :
    pairTest ns ((locTab con).getD a ([], [])) ((locTab con).getD b ([], [])) = true ↔
      PairCrit con ns .X a b ∨ PairCrit con ns .Z a b := by
  rw [List.getD_eq_getElem _ _ (by rw [length_locTab]; exact ha),
    List.getD_eq_getElem _ _ (by rw [length_locTab]; exact hb)]
  simp [locTab, pairTest, PairCrit]

open scoped Classical in
/-- **The number of malignant pairs** of locations of the exRec (contracted for `con`) for the
notions `ns` (AGP-PS §12.1.3). -/
noncomputable def malCount (con : Bool) (ns : List Notion) : ℕ :=
  ((Finset.range (4 * edLen con + 4) ×ˢ Finset.range (4 * edLen con + 4)).filter
    fun q => q.1 < q.2 ∧ IsMalignant con ns {q.1, q.2}).card

open scoped Classical in
/-- **The count of malignant pairs as a pair count**, given the certificates of the sweep and of
the input errors. -/
theorem card_eq_pairCount {con : Bool} {ns : List Notion} (hwf : ∀ p, WF 56 (steps con p))
    (hlab : ∀ p, (sigSweep con p).2.map Prod.fst = List.range (sigSweep con p).2.length)
    (hok : ∀ n ∈ ns, ∀ p, inOK con n p = true) :
    ((Finset.range (4 * edLen con + 4) ×ˢ Finset.range (4 * edLen con + 4)).filter
      fun q => q.1 < q.2 ∧ IsMalignant con ns {q.1, q.2}).card =
      pairCount (pairTest ns) (locTab con) := by
  rw [pairCount_eq_card (pairTest ns) ([], []), length_locTab]
  refine card_filter_range_product_congr fun a b ha hb => and_congr_right fun hlt => ?_
  rw [isMalignant_pair_iff hwf hlab hok (Nat.ne_of_lt hlt), pairTest_iff ha hb]

/-- **No single location is malignant**, given the certificates and the test of every location
against itself. -/
theorem not_isMalignant_singleton_of {con : Bool} {ns : List Notion}
    (hwf : ∀ p, WF 56 (steps con p))
    (hlab : ∀ p, (sigSweep con p).2.map Prod.fst = List.range (sigSweep con p).2.length)
    (hok : ∀ n ∈ ns, ∀ p, inOK con n p = true)
    (hself : (locTab con).all (fun x => !pairTest ns x x) = true) {a : ℕ}
    (ha : a < 4 * edLen con + 4) : ¬ IsMalignant con ns {a} := by
  intro hm
  have hcrit := (pairTest_iff (ns := ns) ha ha).mpr
    (pairCrit_of_isMalignant_singleton hwf hlab hok hm)
  have hmem : (locTab con).getD a ([], []) ∈ locTab con := by
    rw [List.getD_eq_getElem _ _ (by rw [length_locTab]; exact ha)]
    exact List.getElem_mem _
  simp only [List.all_eq_true, Bool.not_eq_true'] at hself
  rw [hself _ hmem] at hcrit
  exact Bool.false_ne_true hcrit

end PostSelC4
