/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Codes.D5.Certificate
import FTQCLean.FT.Tower.Codes.D5.ECFrag
import FTQCLean.FT.Tower.CSS.NumCertW
import FTQCLean.FT.Tower.Certificates.Reflect.Iso

/-!
# The numbered copies of the fragments of the `[[17, 1, 5]]` gadgets

The wide numbering (`CSS.WNumbering`) of the gadget data `D5.data D5.ecFrag D5.ecTrack`, on
which the wide finite checks `CSS.WNumbering.kindOK` and `CSS.WNumbering.ecOK` run, together with
the parity checks of the code and the parities of the record read by the rule of error
correction.

* The gate fragment of a kind acts on `k.arity` data blocks of `17` qubits (numbers `17 j + i`)
  and `51` ancillas (numbers `17 k.arity + a`). The preparations are the numbered fragments
  `D5.zeroFrag`, `D5.plusFrag` themselves (numbering `D5.numP`); the numbered copy of a
  transversal fragment lists the operations of the columnwise fragment in the same order
  (`D5.codes_gate`), so it is isomorphic to it (`Frag.Iso.ofCodes`).
* Error correction acts on the data block (numbers `0`–`16`) and `136` ancillas (numbers
  `17 + a`, `D5.numE`). Its instruction list `D5.ecOps` is the preparation of `|0̄⟩` shifted by
  `17`, the preparation of `|+̄⟩` shifted by `85` and the `17` columns of Steane error correction;
  it lists the operations of `D5.ecFrag` in the same order (`D5.codes_ec`).
* `D5.faceChecks`, `D5.allL`: the parity checks of `C_X` (the eight faces) and the logical
  parity (all seventeen qubits).
* `D5.dEC`: the parities read by `D5.ruleEC`, the face syndromes of the outcomes of the `X` and
  of the `Z` measurements of the columns (positions `612 + 4 i + 1` and `612 + 4 i + 3`).

Source: Gottesman, *Surviving as a Quantum Computer in a Classical World*, Sections 12.3.1 and
13.1; Delfosse and Paetznick, *Spacetime codes of Clifford circuits*, `2304.05943v2`.

## Main definitions

* `FTQCLean.Tower.D5.wNum`: the wide numbering.
* `FTQCLean.Tower.D5.faceChecks`, `FTQCLean.Tower.D5.allL`, `FTQCLean.Tower.D5.dEC`.
-/

set_option Elab.async false

open Finset

namespace FTQCLean.Tower.D5

open Reflect Tower.CSS

/-! ### The gate fragments -/

/-- The numbering of the qubits of a transversal gate fragment of the kind `k`: the data blocks
first (`17 j + i`), then the ancillas (`17 k.arity + a`). -/
def numG (k : Kind) : Num (Fin k.arity × Fin 17 ⊕ Fin 51) where
  ι q := match q with
    | .inl p => 17 * p.1.val + p.2.val
    | .inr a => 17 * k.arity + a.val
  dq n := if h : n < 17 * k.arity then
      .inl (⟨n / 17, by omega⟩, ⟨n % 17, Nat.mod_lt _ (by norm_num)⟩)
    else .inr ⟨(n - 17 * k.arity) % 51, Nat.mod_lt _ (by norm_num)⟩
  dq_ι q := by
    rcases q with ⟨j, b⟩ | a
    · have hj := j.isLt
      have hb := b.isLt
      simp only
      split_ifs with h
      · congr 1
        ext
        · simp only; omega
        · simp only; omega
      · exfalso; exact h (by nlinarith)
    · simp only
      split_ifs with h
      · exfalso; omega
      · congr 1
        ext
        simp only [Nat.add_sub_cancel_left]
        exact Nat.mod_eq_of_lt a.isLt

/-- The numbering of the qubits of the gate fragment of a kind: `numP` for the preparations,
`numG k` otherwise. -/
def nG : (k : Kind) → Num (Fin k.arity × Fin 17 ⊕ Fin 51)
  | .prep0 => numP
  | .prepPlus => numP
  | k => numG k

/-- A transversal layer of operations of the kind `k` on the block at `s`. -/
def blkOps (k : Kind) (s : ℕ) : List RawOp := (List.range 17).map fun i => ⟨k, s + i, s + i⟩

/-- The instruction list of the gate fragment of a kind: the verified preparations, and one
transversal layer otherwise (`S` once on every qubit, since `sPow = 1`). -/
def gOps : Kind → List RawOp
  | .prep0 => zeroOps
  | .prepPlus => plusOps
  | .cnot => (List.range 17).map fun i => ⟨.cnot, i, 17 + i⟩
  | k => blkOps k 0

theorem valid_gOps (k : Kind) : ∀ o ∈ gOps k, (nG k).Valid o := by
  have : (gOps k).all (fun o => decide ((nG k).Valid o)) = true := by
    cases k <;> decide +kernel
  simpa using this

theorem nG_lt (k : Kind) (q : Fin k.arity × Fin 17 ⊕ Fin 51) :
    (nG k).ι q < 17 * k.arity + 51 := by
  cases k <;> rcases q with ⟨j, b⟩ | a
  all_goals first
    | (have := j.isLt; have := b.isLt; change 17 * j.val + b.val < _
       simp only [Kind.arity] at *; omega)
    | (have := a.isLt; change _ + a.val < _; simp only [Kind.arity]; omega)

/-- The numbered copy of a transversal gate fragment lists the operations of the columnwise
fragment in the same order. -/
theorem codes_gate (k : Kind) (hk : ¬k.IsPrep) :
    (((nG k).frag (gOps k) (valid_gOps k)).order.map
        fun l => (((nG k).frag (gOps k) (valid_gOps k)).op l).code) =
      ((data ecFrag ecTrack).gate k).order.map
        fun l => (((data ecFrag ecTrack).gate k).op l).code := by
  cases k <;> first | exact absurd trivial hk |
    exact @of_decide_eq_true _ (instDecidableEqList _ _) (by decide +kernel)

/-- **The numbered copies of the gate fragments**: the preparations are numbered fragments, the
other kinds are carried to theirs by `Frag.Iso.ofCodes`. -/
def isoGate : (k : Kind) →
    Frag.Iso ((nG k).frag (gOps k) (valid_gOps k)) ((data ecFrag ecTrack).gate k)
  | .prep0 => Frag.Iso.refl _
  | .prepPlus => Frag.Iso.refl _
  | .wait => Frag.Iso.ofCodes _ _ (codes_gate .wait id)
  | .H => Frag.Iso.ofCodes _ _ (codes_gate .H id)
  | .S => Frag.Iso.ofCodes _ _ (codes_gate .S id)
  | .cnot => Frag.Iso.ofCodes _ _ (codes_gate .cnot id)
  | .measZ => Frag.Iso.ofCodes _ _ (codes_gate .measZ id)
  | .measX => Frag.Iso.ofCodes _ _ (codes_gate .measX id)

/-! ### Error correction -/

/-- A raw instruction shifted by `s` qubits. -/
def shiftOp (s : ℕ) (o : RawOp) : RawOp := ⟨o.kind, s + o.q0, s + o.q1⟩

/-- The column `i` of Steane error correction (`D5.tOp` on `D5.colE i`): `CNOT` from the `|0̄⟩`
ancilla to the data, its `X` measurement, `CNOT` from the data to the `|+̄⟩` ancilla, its `Z`
measurement. -/
def colOps (i : ℕ) : List RawOp :=
  [⟨.cnot, 17 + i, i⟩, ⟨.measX, 17 + i, 17 + i⟩, ⟨.cnot, i, 85 + i⟩, ⟨.measZ, 85 + i, 85 + i⟩]

/-- **The instruction list of error correction** (`680` instructions): the two verified
preparations on the ancillas, then the columns. -/
def ecOps : List RawOp :=
  zeroOps.map (shiftOp 17) ++ plusOps.map (shiftOp 85) ++ (List.range 17).flatMap colOps

/-- The numbering of the qubits of error correction: the data block, then the ancillas. -/
def numE : Num (Fin 17 ⊕ Fin 136) where
  ι q := match q with
    | .inl b => b.val
    | .inr a => 17 + a.val
  dq n := if h : n < 17 then .inl ⟨n, h⟩ else .inr ⟨(n - 17) % 136, Nat.mod_lt _ (by norm_num)⟩
  dq_ι q := by
    rcases q with b | a
    · simp [b.isLt]
    · simp [Nat.mod_eq_of_lt a.isLt]

theorem valid_ecOps : ∀ o ∈ ecOps, numE.Valid o := by
  have : ecOps.all (fun o => decide (numE.Valid o)) = true := by decide +kernel
  simpa using this

/-- The numbered copy of error correction lists the operations of `D5.ecFrag` in the same
order. -/
theorem codes_ec : ((numE.frag ecOps valid_ecOps).order.map
      fun l => ((numE.frag ecOps valid_ecOps).op l).code) =
    ecFrag.order.map fun l => (ecFrag.op l).code :=
  @of_decide_eq_true _ (instDecidableEqList _ _) (by decide +kernel)

/-! ### The numbering -/

/-- **The wide numbering of the fragments of the `[[17, 1, 5]]` gadgets.** -/
def wNum : WNumbering (data ecFrag ecTrack) where
  nG := nG
  gBase k := 17 * k.arity + 51
  nG_lt := nG_lt
  nG_cover k := by cases k <;> decide +kernel
  gOps := gOps
  valid_g := valid_gOps
  isoG := isoGate
  as := List.finRange 51
  mem_as := List.mem_finRange
  nE := numE
  eBase := 153
  nE_lt q := by
    rcases q with b | a
    · exact lt_of_lt_of_le b.isLt (by norm_num)
    · change 17 + a.val < 153
      have := a.isLt
      omega
  nE_cover := by decide +kernel
  eOps := ecOps
  valid_e := valid_ecOps
  isoE := Frag.Iso.ofCodes _ _ codes_ec
  es := List.finRange 136
  mem_es := List.mem_finRange

/-! ### The code and the rule of error correction -/

/-- The parity checks of `C_X`: the qubits of the eight faces. -/
def faceChecks : List (List (Fin 17)) := (List.finRange 8).map faceL

/-- The qubits of the logical parity: all seventeen. -/
def allL : List (Fin 17) := List.finRange 17

/-- The positions of the outcomes of the `X` measurements of the columns on a face. -/
def dX (f : Fin 8) : List ℕ := (faceL f).map fun i => 612 + 4 * i.val + 1

/-- The positions of the outcomes of the `Z` measurements of the columns on a face. -/
def dZ (f : Fin 8) : List ℕ := (faceL f).map fun i => 612 + 4 * i.val + 3

/-- **The parities read by the rule of error correction**: the face syndromes of the two strings
of outcomes. -/
def dEC : List (List ℕ) := (List.finRange 8).map dX ++ (List.finRange 8).map dZ

end FTQCLean.Tower.D5
