/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Codes.Hamming.Q15Rules
import FTQCLean.FT.Tower.CSS.NumCertW

/-!
# The numbered copies of the fragments of the gadgets of `Q_4`

A wide numbering (`CSS.WNumbering`) of the fragments of the gadgets of the `[[15, 7, 3]]` quantum
Hamming code (`Q15.data`, Yamasaki–Koashi, arXiv:2207.08826v3, Section "Gadgets"), on which the
kernel checks of the fault-free register fragments run:

* the preparations and error correction are already numbered fragments
  (`Hamming.prepNum`, `Hamming.ecNum`), with themselves as copies;
* the transversal fragments (wait, `H`, `S`, `CNOT`, the measurements of `Z` and `X`) have the
  numbered copies `Q15.gateOps` on `Q15.numG` (the qubit `b` of the block `j` is `15 j + b`, the
  ancilla `a` is `15 n + a` for a fragment of arity `n`), with the operations of the columnwise
  fragments in the same order, a decided equality of the lists of their kinds and qubits
  (`Q15.codes_gate`, `Frag.Iso.ofCodes`).

## Main definitions

* `FTQCLean.Tower.Hamming.Q15.wnum`: the wide numbering.
-/

open Finset

namespace FTQCLean.Tower.Hamming.Q15

open Reflect _root_.FTQCLean.Tower.Hamming.Gadgets

/-- The numbering of the qubits of the transversal fragment of the kind `k`: the qubit `b` of the
block `j` is `15 j + b`, the ancilla `a` is `15 n + a` for the arity `n` of `k`. -/
def numG (k : Kind) : Num (Fin k.arity × Fin (blockLen 4) ⊕ Fin (2 * blockLen 4)) where
  ι q := match q with
    | .inl p => 15 * p.1.val + p.2.val
    | .inr a => 15 * k.arity + a.val
  dq n := if h : n < 15 * k.arity then
      .inl (⟨n / 15, by omega⟩, ⟨n % 15, Nat.mod_lt _ (by decide)⟩)
    else .inr ⟨(n - 15 * k.arity) % 30, Nat.mod_lt _ (by decide)⟩
  dq_ι q := by
    rcases q with ⟨j, b⟩ | a
    · have hj := j.isLt
      have hb : b.val < 15 := b.isLt
      simp only
      split_ifs with h
      · congr 1
        ext
        · simp only; omega
        · simp only; omega
      · exfalso; exact h (by nlinarith)
    · have ha : a.val < 30 := a.isLt
      simp only
      split_ifs with h
      · exfalso; omega
      · congr 1
        ext
        simp only [Nat.add_sub_cancel_left]
        exact Nat.mod_eq_of_lt ha

/-- The numbering of the qubits of the gate fragment of a kind: `Hamming.prepNum` for the
preparations, `Q15.numG` for the transversal fragments. -/
def nG : (k : Kind) → Num (Fin k.arity × Fin (blockLen 4) ⊕ Fin (2 * blockLen 4))
  | .prep0 => prepNum 4 hn
  | .prepPlus => prepNum 4 hn
  | .wait => numG .wait
  | .H => numG .H
  | .S => numG .S
  | .cnot => numG .cnot
  | .measZ => numG .measZ
  | .measX => numG .measX

/-- The instruction list of the gate fragment of a kind: the verified preparations, and one
operation per position of the block for the transversal kinds (`S` once, as `sPow = 1`). -/
def gateOps : Kind → List RawOp
  | .prep0 => prepZero 4
  | .prepPlus => prepPlus 4
  | .wait => measAll 4 .wait 0
  | .H => measAll 4 .H 0
  | .S => measAll 4 .S 0
  | .cnot => transv 4 0 15
  | .measZ => measAll 4 .measZ 0
  | .measX => measAll 4 .measX 0

/-- Validity of a list of instructions from a Boolean check. -/
theorem valid_of_all {Q : Type} (N : Num Q) (L : List RawOp)
    (h : L.all (fun o => decide (N.Valid o)) = true) : ∀ o ∈ L, N.Valid o := by
  simpa using h

/-- The numbered instructions of every kind are valid: the preparations by
`Hamming.valid_prepZero`, `Hamming.valid_prepPlus`, the other kinds by a kernel check. -/
theorem valid_gateOps (k : Kind) : ∀ o ∈ gateOps k, (nG k).Valid o := by
  cases k
  case prep0 => exact valid_prepZero 4 hn
  case prepPlus => exact valid_prepPlus 4 hn
  all_goals exact valid_of_all _ _ (by decide +kernel)

/-- The numbered copy of the gate fragment of a kind. -/
abbrev numFrag (k : Kind) : Frag (Fin k.arity × Fin (blockLen 4) ⊕ Fin (2 * blockLen 4)) :=
  (nG k).frag (gateOps k) (valid_gateOps k)

/-- The numbered copy of a transversal fragment has the kinds and qubits of the columnwise
fragment, operation by operation (Gottesman, Section 6.4: the transversal gadgets), checked by
the kernel. -/
theorem codes_gate (k : Kind) (hk : ¬k.IsPrep) :
    ((numFrag k).order.map (fun l => ((numFrag k).op l).code) :
      List (Kind × List (Fin k.arity × Fin (blockLen 4) ⊕ Fin (2 * blockLen 4)))) =
      (data.gate k).order.map fun l => ((data.gate k).op l).code := by
  cases k <;> first | exact absurd trivial hk |
    exact @of_decide_eq_true _ (instDecidableEqList _ _) (by decide +kernel)

/-- **The numbered copy of the gate fragment of a kind** is isomorphic to it: the preparations
are their own copies, the transversal fragments are carried by `Frag.Iso.ofCodes`. -/
def isoG : (k : Kind) → Frag.Iso (numFrag k) (data.gate k)
  | .prep0 => Frag.Iso.refl _
  | .prepPlus => Frag.Iso.refl _
  | .wait => Frag.Iso.ofCodes _ _ (codes_gate .wait id)
  | .H => Frag.Iso.ofCodes _ _ (codes_gate .H id)
  | .S => Frag.Iso.ofCodes _ _ (codes_gate .S id)
  | .cnot => Frag.Iso.ofCodes _ _ (codes_gate .cnot id)
  | .measZ => Frag.Iso.ofCodes _ _ (codes_gate .measZ id)
  | .measX => Frag.Iso.ofCodes _ _ (codes_gate .measX id)

/-- **The wide numbering of the fragments of the gadgets of `Q_4`** (`CSS.WNumbering`): the gate
fragments on `15 n + 30` qubits for a kind of arity `n`, error correction on `105` qubits. -/
def wnum : CSS.WNumbering data where
  nG := nG
  gBase k := 15 * k.arity + 30
  nG_lt k q := by
    cases k
    case prep0 | prepPlus =>
      rcases q with ⟨j, b⟩ | a
      · exact lt_of_lt_of_le b.isLt (by decide)
      · change 15 + a.val < _
        have : a.val < 30 := a.isLt
        change _ < 15 * 1 + 30
        omega
    all_goals
      rcases q with ⟨j, b⟩ | a
      · have := j.isLt
        have : b.val < 15 := b.isLt
        change 15 * j.val + b.val < _
        omega
      · have : a.val < 30 := a.isLt
        change 15 * _ + a.val < _
        omega
  nG_cover k := by
    cases k
    case prep0 | prepPlus => exact fun i hi => prepNum_ι_dq 4 hn i hi
    all_goals decide +kernel
  gOps := gateOps
  valid_g := valid_gateOps
  isoG := isoG
  as := List.finRange _
  mem_as := List.mem_finRange
  nE := ecNum 4 hn
  eBase := 105
  nE_lt q := by
    rcases q with b | a
    · exact lt_of_lt_of_le b.isLt (by decide)
    · have : a.val < 90 := a.isLt
      change 15 + a.val < 105
      omega
  nE_cover := fun i hi => ecNum_ι_dq 4 hn i hi
  eOps := ecList 4
  valid_e := valid_ecList 4 hn
  isoE := Frag.Iso.refl _
  es := List.finRange _
  mem_es := List.mem_finRange

end FTQCLean.Tower.Hamming.Q15
