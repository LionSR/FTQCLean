/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.AGP.CSSCompile

/-!
# The locations of AGP's exRecs inside the compiled circuit

The exRecs of AGP's gadgets whose certificates are in `FTQCLean.FT.Threshold.AGP` number their
qubits once for the whole exRec: the data blocks from `0` and `7`, and the ancilla blocks of the
EC gadget of index `k` from `AGP.ancA0 k = 14 + 28 k` (`AGP.ecS D k z`). In the compiled circuit
`FT(C)` (`AGP.Compile.ft`) every EC gadget is `AGP.ecS 0 0 z`, placed on the data block of its
link and on the ancilla blocks of its link. This file relates the two numberings: the EC gadget of
index `k` on the data block from `D` is the EC gadget of index `0` on the block `0` with its
qubits relabelled (`AGP.Compile.ecS_eq_map`), and a placement of a relabelled location is the
placement along the composite (`AGP.Op.place_relabel`).

## Main definitions

* `AGP.Op.relabel`: a location with its qubits relabelled.
* `AGP.Compile.ecShift`: the relabelling of the EC gadget of index `0` on the block `0` to the one
  of index `k` on the block from `D`.

## Main statements

* `AGP.Op.place_relabel`, `AGP.Op.basis_relabel`, `AGP.Compile.ecS_eq_map`.

Source: P. Aliferis, D. Gottesman and J. Preskill, arXiv:quant-ph/0504218, §§7.2.2, 8.3, Figs. 7,
11; D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 31 March 2026),
Definition 10.6, Theorem 14.1.
-/

namespace AGP

/-- A location with its qubits relabelled along `σ`. -/
def Op.relabel (σ : ℕ → ℕ) : Op → Op
  | prep0 q => prep0 (σ q)
  | prepP q => prepP (σ q)
  | cnot c t => cnot (σ c) (σ t)
  | measZ q => measZ (σ q)
  | measX q => measX (σ q)
  | restG q => restG (σ q)
  | restM q => restM (σ q)

/-- The placement of a relabelled location is the placement along the composite. -/
theorem Op.place_relabel {X : Type} [DecidableEq X] (ι : ℕ → X) (σ : ℕ → ℕ) (o : Op) :
    (o.relabel σ).place ι = o.place (ι ∘ σ) := by
  cases o <;> rfl

/-- Relabelling keeps the basis of a location. -/
theorem Op.basis_relabel (σ : ℕ → ℕ) (o : Op) : (o.relabel σ).basis = o.basis := by
  cases o <;> rfl

namespace Compile

/-- **The relabelling of the EC gadget** of index `0` on the data block `0, …, 6` to the one of
index `k` on the data block from `D`: the data qubits are shifted by `D`, the ancilla qubits from
`14` to `ancA0 k`. -/
def ecShift (D k n : ℕ) : ℕ :=
  if n < 14 then D + n else ancA0 k + (n - 14)

/-- **The EC gadget of index `k` on the data block from `D`** is the EC gadget of index `0` on the
block `0` with its qubits relabelled by `ecShift D k`. -/
theorem ecS_eq_map (D k : ℕ) (z : Bool) :
    ecS D k z = (ecS 0 0 z).map (Op.relabel (ecShift D k)) := by
  cases z <;>
    simp [ecS, encoder, tr, plusRow, Op.relabel, ecShift, ancA0, switchOp, List.range_succ]

end Compile

end AGP
