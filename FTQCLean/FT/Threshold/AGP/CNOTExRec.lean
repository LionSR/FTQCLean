/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.AGP.FrameCircuit
import Mathlib.Data.Finset.Insert

/-!
# The `CNOT` extended rectangle of Aliferis, Gottesman and Preskill, and its malignant sets

This file writes down, location by location, the largest extended rectangle of the
`[[7, 1, 3]]` simulation analyzed by Aliferis, Gottesman and Preskill (AGP,
arXiv:quant-ph/0504218, §8), the one whose malignant pairs give the threshold
`2.73 × 10⁻⁵` quoted in Gottesman's §14.7.4, and defines its malignant sets of locations
(Definition 14.7) in the Pauli-frame model.

## The circuit (AGP Figs. 7, 11 and 12)

* **Encoder** (`AGP.encoder`, Fig. 12): `|0̄⟩` from `|+⟩` on the rows `1, 2, 4` and `|0⟩` on the
  other rows, nine `CNOT`s in three time steps, and two storage locations; row `5` is prepared one
  step late. The `|+̄⟩` encoder reverses every `CNOT` and exchanges the two preparations.
  `18` locations.
* **Steane error correction** (`AGP.ec`, Fig. 7): an ancilla `|0̄⟩` is verified against a second
  `|0̄⟩` (transversal `CNOT` from ancilla to verifier, `Z` measurement of the verifier), an ancilla
  `|+̄⟩` against a second `|+̄⟩` (`CNOT` from verifier to ancilla, `X` measurement); both ancillas
  then wait one measurement cycle; the `|0̄⟩` ancilla is the control of a transversal `CNOT` into
  the data and is measured in the `X` basis (the syndrome of the `Z` errors), the data block is the
  control of a transversal `CNOT` into the `|+̄⟩` ancilla, measured in the `Z` basis (the syndrome
  of the `X` errors). On the control block the `|0̄⟩` ancilla is coupled first, on the target block
  the `|+̄⟩` ancilla (Fig. 11). `4 · 18 + 2 · 7 + 2 · 7 + 2 · 7 + 2 · 7 + 2 · 7 = 142` locations.
* **The `CNOT` exRec** (`AGP.exRec`, Fig. 11): the leading ECs of the control and the target
  block, the transversal `CNOT`, the trailing ECs: `4 · 142 + 7 = 575` locations, numbered by
  their position in `AGP.exRec`.

## The model

The two Pauli-frame pictures (`AGP.Pic`) are the frame circuits of
`FTQCLean.FT.Threshold.AGP.FrameCircuit`: in the `X` picture a bit is the `X` component of the
error of a qubit, a `CNOT` copies it from control to target, a preparation of `|0⟩` resets it, a
preparation of `|+⟩` resets it and absorbs the `X` component of its fault, a `Z` measurement reads
it; the `Z` picture is dual. A Pauli fault at a location is an `X` component and a `Z` component
on its qubits (AGP §8.2: a Pauli operator after each gate, preparation or wait, before each
measurement). The classical processing (`AGP.Accepts`, `AGP.Fails`) is AGP's: an ancilla is
rejected when its verifier shows a nonzero syndrome or the wrong logical value; the corrections
are kept in a Pauli frame, so a syndrome is decoded relative to the frame (`corr (σ ^^^ syn F)`);
the rectangle is correct when the decoded output is the `CNOT` of the decoded input of the
rectangle (AGP §6.2).

A set `S` of locations is **malignant** (`AGP.IsMalignant`, Definition 14.7) when some input
errors on the two data blocks and some Pauli faults on `S` make every ancilla accepted and the
rectangle incorrect.

## Main definitions

* `AGP.syn`, `AGP.par`, `AGP.corr`, `AGP.dec`, `AGP.IsSimplex`: the Steane code on 7-bit words.
* `AGP.Op`, `AGP.encoder`, `AGP.ec`, `AGP.exRec`, `AGP.steps`.
* `AGP.Accepts`, `AGP.Fails`, `AGP.IsMalignant`.

## Main statements

* `AGP.length_exRec`: the exRec has `575` locations.

Source: P. Aliferis, D. Gottesman and J. Preskill, *Quantum accuracy threshold for concatenated
distance-3 codes*, arXiv:quant-ph/0504218, §§6, 7.2.2, 8.1–8.3, Figs. 7, 11, 12; D. Gottesman,
*Surviving as a Quantum Computer in a Classical World* (draft of 31 March 2026), Definition 14.7,
§14.7.4.
-/

namespace AGP

open FrameCircuit

/-! ### The Steane code on 7-bit words -/

/-- The Hamming syndrome of a word on the positions `0, …, 6`: position `i` has the check column
`i + 1` (AGP eq. (60)). -/
def syn (w : ℕ) : ℕ :=
  combine [1, 2, 3, 4, 5, 6, 7] w

/-- The parity of a word on seven positions, `0` or `1`: the value of the logical operator. -/
def par (w : ℕ) : ℕ :=
  combine [1, 1, 1, 1, 1, 1, 1] w

/-- The correction of a syndrome: the single position whose column it is (none for `0`). -/
def corr (σ : ℕ) : ℕ :=
  if σ = 0 then 0 else 2 ^ (σ - 1)

/-- **Decoding**: the logical value (parity) of the nearest codeword of the Hamming code. -/
def dec (w : ℕ) : ℕ :=
  par (w ^^^ corr (syn w))

/-- The word lies in the simplex code: zero syndrome and even parity. A verifier block of
`|0̄⟩` shows such a word when the ancilla is accepted (AGP §8.1). -/
def IsSimplex (w : ℕ) : Prop :=
  syn w = 0 ∧ par w = 0

instance (w : ℕ) : Decidable (IsSimplex w) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The seven bits of `s` from position `b` on. -/
def blk (s b : ℕ) : ℕ :=
  (s >>> b) % 128

/-- `0` for `0`, `1` otherwise. -/
def nz (x : ℕ) : ℕ :=
  if x = 0 then 0 else 1

/-! ### The circuit -/

/-- A location of a CSS circuit (AGP §8.1 lists the types: rests during a gate cycle or during a
measurement cycle, preparations of `|0⟩` and `|+⟩`, measurements of `X` and `Z`, `CNOT`s). -/
inductive Op where
  /-- Preparation of `|0⟩`. -/
  | prep0 (q : ℕ)
  /-- Preparation of `|+⟩`. -/
  | prepP (q : ℕ)
  /-- `CNOT` with control `c` and target `t`. -/
  | cnot (c t : ℕ)
  /-- Measurement of `Z`. -/
  | measZ (q : ℕ)
  /-- Measurement of `X`. -/
  | measX (q : ℕ)
  /-- Rest during a gate cycle. -/
  | restG (q : ℕ)
  /-- Rest during a measurement cycle. -/
  | restM (q : ℕ)

/-- The type of a location in AGP's numbering `1, …, 7` (§8.3). -/
def Op.type : Op → ℕ
  | restG _ => 1
  | restM _ => 2
  | prep0 _ => 3
  | prepP _ => 4
  | measX _ => 5
  | measZ _ => 6
  | cnot _ _ => 7

/-- The rows of the `|0̄⟩` encoder prepared in `|+⟩`. -/
def plusRow (r : ℕ) : Bool :=
  r == 1 || r == 2 || r == 4

/-- **The encoder of Fig. 12** on the block of qubits `B, …, B + 6` (row `r` is qubit `B + r - 1`):
`|0̄⟩` for `plus = false`, `|+̄⟩` (reversed `CNOT`s, exchanged preparations) for `plus = true`. -/
def encoder (B : ℕ) (plus : Bool) : List Op :=
  let q (r : ℕ) := B + r - 1
  let prep (r : ℕ) := if plusRow r != plus then Op.prepP (q r) else Op.prep0 (q r)
  let cn (a b : ℕ) := if plus then Op.cnot (q b) (q a) else Op.cnot (q a) (q b)
  [prep 1, prep 2, prep 3, prep 4, prep 6, prep 7, cn 1 3, cn 4 6, cn 2 7, prep 5,
    cn 1 5, cn 4 7, cn 2 6, Op.restG (q 3), cn 2 3, cn 4 5, cn 1 7, Op.restG (q 6)]

/-- Seven transversal locations. -/
def tr (f : ℕ → Op) : List Op :=
  (List.range 7).map f

/-- The base qubit of the four ancilla blocks of the EC gadget `k`: `|0̄⟩` ancilla `A0`, its
verifier `V0`, `|+̄⟩` ancilla `AP`, its verifier `VP`. The data blocks are `0, …, 6` (control)
and `7, …, 13` (target). -/
def ancA0 (k : ℕ) : ℕ := 14 + 28 * k

/-- **Steane error correction with verified ancillas** (Fig. 7) on the data block from qubit `D`,
with ancilla blocks of index `k`; `zFirst` couples the `|0̄⟩` ancilla first (Fig. 11). -/
def ec (D k : ℕ) (zFirst : Bool) : List Op :=
  let A0 := ancA0 k
  let V0 := A0 + 7
  let AP := A0 + 14
  let VP := A0 + 21
  let c0 := tr fun i => Op.cnot (A0 + i) (D + i)
  let cP := tr fun i => Op.cnot (D + i) (AP + i)
  encoder A0 false ++ encoder V0 false ++ encoder AP true ++ encoder VP true ++
    tr (fun i => Op.cnot (A0 + i) (V0 + i)) ++ tr (fun i => Op.cnot (VP + i) (AP + i)) ++
    tr (fun i => Op.measZ (V0 + i)) ++ tr (fun i => Op.measX (VP + i)) ++
    tr (fun i => Op.restM (A0 + i)) ++ tr (fun i => Op.restM (AP + i)) ++
    (if zFirst then c0 ++ cP else cP ++ c0) ++
    tr (fun i => Op.measX (A0 + i)) ++ tr (fun i => Op.measZ (AP + i))

/-- The two leading EC gadgets (control block, then target block). -/
def leading : List Op :=
  ec 0 0 true ++ ec 7 1 false

/-- The transversal `CNOT` and the two trailing EC gadgets. -/
def trailing : List Op :=
  tr (fun i => Op.cnot i (7 + i)) ++ ec 0 2 true ++ ec 7 3 false

/-- **The `CNOT` extended rectangle** of AGP Fig. 11. Location `l` is its entry `l`. -/
def exRec : List Op :=
  leading ++ trailing

theorem length_leading : leading.length = 284 := by decide +kernel

/-- The `CNOT` exRec has `4 · 142 + 7 = 575` locations (AGP §8.3). -/
theorem length_exRec : exRec.length = 575 := by decide +kernel

/-! ### The two Pauli-frame pictures -/

/-- The two pictures: `X` components of the errors, `Z` components. -/
inductive Pic where
  | X
  | Z
deriving DecidableEq

namespace Compile

/-- The picture that reads a basis. -/
def readPic (b : Bool) : Pic :=
  if b then .Z else .X

/-- **The picture that does not see the basis `b`**: the `X` picture for `b`, the `Z` picture
otherwise. -/
def randPic (b : Bool) : Pic :=
  if b then .X else .Z

end Compile

/-- The steps of the location `l` with operation `o` in the picture `p`. A measured qubit is not
acted on afterwards, so its final bit is the flip of the outcome. -/
def Op.steps (l : ℕ) : Op → Pic → List Step
  | prep0 q, .X => [.lin q q, .fault l [q]]
  | prep0 q, .Z => [.lin q q, .fault l []]
  | prepP q, .X => [.lin q q, .fault l []]
  | prepP q, .Z => [.lin q q, .fault l [q]]
  | cnot c t, .X => [.lin c t, .fault l [c, t]]
  | cnot c t, .Z => [.lin t c, .fault l [c, t]]
  | measZ q, .X => [.fault l [q]]
  | measZ _, .Z => [.fault l []]
  | measX _, .X => [.fault l []]
  | measX q, .Z => [.fault l [q]]
  | restG q, _ => [.fault l [q]]
  | restM q, _ => [.fault l [q]]

/-- The steps of a list of locations numbered from `l`. -/
def stepsFrom (p : Pic) : ℕ → List Op → List Step
  | _, [] => []
  | l, o :: os => o.steps l p ++ stepsFrom p (l + 1) os

/-- The copy of the errors of the two data blocks into the bits `126, …, 139` after the leading
ECs: the input of the rectangle, kept for its decoding. -/
def snapshot : List Step :=
  (List.range 14).map fun q => .lin q (126 + q)

/-- The frame circuit of the exRec in the picture `p`. -/
def steps (p : Pic) : List Step :=
  stepsFrom p 0 leading ++ snapshot ++ stepsFrom p 284 trailing

/-! ### The classical processing -/

/-- The verifier block of the EC gadget `k` read in the picture `p`: the `|0̄⟩` verifier (`Z`
measurement) in the `X` picture, the `|+̄⟩` verifier (`X` measurement) in the `Z` picture. -/
def verBase : Pic → ℕ → ℕ
  | .X, k => ancA0 k + 7
  | .Z, k => ancA0 k + 21

/-- The syndrome block of the EC gadget `k` read in the picture `p`: the `|+̄⟩` ancilla in the
`X` picture, the `|0̄⟩` ancilla in the `Z` picture. -/
def ancBase : Pic → ℕ → ℕ
  | .X, k => ancA0 k + 14
  | .Z, k => ancA0 k

/-- The block whose logical error the transversal `CNOT` copies in the picture `p` (`0` the
control, `1` the target); the other block receives it. -/
def src : Pic → ℕ
  | .X => 0
  | .Z => 1

/-- The syndrome measured by the EC gadget `k`. -/
def sigma (p : Pic) (s k : ℕ) : ℕ :=
  syn (blk s (ancBase p k))

/-- **All ancillas are accepted** in the picture `p` (AGP §8.1: reject on a nonzero syndrome or
the wrong logical value of the verifier). -/
def Accepts (p : Pic) (s : ℕ) : Prop :=
  IsSimplex (blk s (verBase p 0)) ∧ IsSimplex (blk s (verBase p 1)) ∧
    IsSimplex (blk s (verBase p 2)) ∧ IsSimplex (blk s (verBase p 3))

instance (p : Pic) (s : ℕ) : Decidable (Accepts p s) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

/-- **The rectangle is incorrect** in the picture `p`. The leading EC gadgets leave the Pauli frame
`corr σ` on their blocks; the error of the input of the rectangle is the snapshot corrected by
the frame. The transversal `CNOT` propagates the frame of the source block into the other one.
A trailing EC gadget decodes its syndrome relative to the frame and updates it. The rectangle is
correct when the decoded output is the `CNOT` of the decoded input (AGP §§6.2, 8.2). -/
def Fails (p : Pic) (s : ℕ) : Prop :=
  let j := src p
  let i := 1 - j
  let inS := blk s (126 + 7 * j) ^^^ corr (sigma p s j)
  let inK := blk s (126 + 7 * i) ^^^ corr (sigma p s i)
  let fS := corr (sigma p s j)
  let fK := corr (sigma p s i) ^^^ corr (sigma p s j)
  let outS := blk s (7 * j) ^^^ fS ^^^ corr (sigma p s (j + 2) ^^^ syn fS)
  let outK := blk s (7 * i) ^^^ fK ^^^ corr (sigma p s (i + 2) ^^^ syn fK)
  dec outS ≠ dec inS ∨ dec outK ≠ dec inK ^^^ dec inS

instance (p : Pic) (s : ℕ) : Decidable (Fails p s) :=
  inferInstanceAs (Decidable (_ ∨ _))

/-- The state of the picture `p` after the exRec, with input error `u` on the data blocks and the
fault components `φ`. -/
def final (p : Pic) (φ : ℕ → ℕ) (u : ℕ) : ℕ :=
  run φ (steps p) u

/-- **A malignant set of locations** of the `CNOT` exRec (Definition 14.7; AGP §8.2): some errors
on the input blocks and some Pauli faults on the locations of `S` (an `X` component and a `Z`
component at each) make every ancilla accepted and the rectangle incorrect. -/
def IsMalignant (S : Finset ℕ) : Prop :=
  ∃ uX uZ : ℕ, ∃ φX φZ : ℕ → ℕ, uX < 2 ^ 14 ∧ uZ < 2 ^ 14 ∧
    (∀ l ∉ S, φX l = 0 ∧ φZ l = 0) ∧
    Accepts .X (final .X φX uX) ∧ Accepts .Z (final .Z φZ uZ) ∧
    (Fails .X (final .X φX uX) ∨ Fails .Z (final .Z φZ uZ))

end AGP
