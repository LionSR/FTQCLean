/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.MFUniversal.Level
import FTQCSkel.FT.MFUniversal.WireSpec

/-!
# The measurement-free `FT(C)` as a circuit with classical wires (Section 15.3.1)

The measurement-free compiled circuit `GSpec.compileMF` of `FTQCSkel.FT.MFUniversal.Level` is a
circuit with classical wires (`WSpec`): its wires are the qubits `(b, q)` of the blocks, the
record bits of the EC gadgets and of the verifications being the bits; its locations are
transversal `CNOT`s and idles, preparations of ancilla blocks, `CNOT`s, Hadamard gates, resets
of record bits, copies of a qubit onto a record bit (each onto a bit reset just before) and
Pauli corrections of one qubit controlled by fourteen record bits. Every Kraus operator of a
location of `compileMF` is a combination of the Kraus operators of the corresponding location
of the circuit with classical wires, which has the finer labels, so the two circuits have the
same ideal outcome distribution.

## Main definitions

* `MFSteane.mfBit`: the record bits among the qubits of a block.
* `GSpec.wMF`: the measurement-free compiled circuit as a circuit with classical wires.

## Main statements

* `MFSteane.exists_wloc_mfGate`: the measurement-free EC gadget, location by location.
* `GSpec.exists_wloc_col`: the columns of the transversal gadgets.
* `GSpec.exists_wspec_compileMF`, `GSpec.spanLE_wMF`, `GSpec.ideal_wMF`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 15.3.1 (pp. 286–290, Figures 15.4, 15.5).
-/

open Finset Matrix
open scoped Kronecker ComplexOrder

namespace HilbertMB

open HilbertStrip Wire

namespace MFSteane

open PauliFrame.ECCircuit PauliFrame.TInjection Steane713 Hamming743 EnvSlice SteaneCh

/-- **The record bits among the qubits of a block**: the records of the EC gadget and of the two
verifications of its ancillas. -/
def mfBit : ECQ2 → Bool
  | Sum.inl (Sum.inl _) => false
  | Sum.inl (Sum.inr _) => true
  | Sum.inr (_, Sum.inl _) => false
  | Sum.inr (_, Sum.inr _) => true

-- SKEL unit=g15.mw_mf size=L route=mfGate_prim case by case, WLoc.map along ι; copies in measSub
/-- **The measurement-free Steane EC gadget as locations of a circuit with classical wires**:
every location is a well-typed location on its qubits whose labelled Kraus operators span the
Kraus operators of the location, and every copy writes onto a record bit reset earlier in the
gadget and not touched in between. -/
theorem exists_wloc_mfGate : ∃ κ : ℕ → WLoc ECQ2,
    (∀ p < mfN, (κ p).Ok mfBit ∧ (κ p).supp ⊆ mfSupp p ∧ KFam.SpanLE (mfGate p) (κ p).fam) ∧
      ∀ p < mfN, ∀ q c, κ p = WLoc.copy q c →
        ∃ i < p, κ i = WLoc.reset c ∧ ∀ l, i < l → l < p → c ∉ (κ l).supp := by
  sorry

end MFSteane

namespace CompiledEC

open Steane713 Hamming743 PauliFrame.TInjection PauliFrame.ECCircuit BlockCode Stab
  EnvSlice EnvCode DepthOne SteaneCh MFSteane

namespace GSpec

variable {B : Type} [Fintype B] [DecidableEq B] {n : ℕ} {Out : Type} (D : GSpec B n Out)

-- SKEL unit=g15.mw_mf size=M route=idle: WLoc.idle; cx: WLoc.cnot, liftI of blkCX is a permM
/-- **A column of a transversal gadget as a location of a circuit with classical wires**: an
idle or a `CNOT` on the data qubits `i` of the blocks of the gate. -/
theorem exists_wloc_col (g : DGate B) (i : Fin 7) : ∃ k : WLoc (B × ECQ2),
    k.Ok (fun x => mfBit x.2) ∧ k.supp ⊆ g.blk ×ˢ {dq i} ∧
      KFam.SpanLE (liftK (colι g.blk i) (KFam.unitFam g.colGate)) k.fam := by
  sorry

-- SKEL unit=g15.mw_mf size=L route=kinds by slots (locEqG); freshness inside one EC segment
/-- **The measurement-free compiled circuit is a circuit with classical wires** (Gottesman,
Section 15.3.1): there is a circuit with classical wires on the qubits of `compileMF`, with the
record bits as bits, the same input and readout, locations acting on qubits of the locations of
`compileMF`, whose labelled Kraus operators span the Kraus operators of `compileMF`. -/
theorem exists_wspec_compileMF : ∃ Ws : WSpec (B × ECQ2) (D.n1G ECGad.mf) Out,
    (∀ x, Ws.bit x = mfBit x.2) ∧ Ws.input = D.compileMF.input ∧ Ws.read = D.compileMF.read ∧
      (∀ p, Ws.supp p ⊆ D.blk1MF p) ∧
        ∀ p, KFam.SpanLE (D.compileMF.gate p) (Ws.kind p).fam := by
  sorry

/-- **The measurement-free compiled circuit as a circuit with classical wires.** -/
noncomputable def wMF : WSpec (B × ECQ2) (D.n1G ECGad.mf) Out :=
  Classical.choose D.exists_wspec_compileMF

theorem wMF_bit (x : B × ECQ2) : D.wMF.bit x = mfBit x.2 :=
  (Classical.choose_spec D.exists_wspec_compileMF).1 x

theorem wMF_input : D.wMF.input = D.compileMF.input :=
  (Classical.choose_spec D.exists_wspec_compileMF).2.1

theorem wMF_read : D.wMF.read = D.compileMF.read :=
  (Classical.choose_spec D.exists_wspec_compileMF).2.2.1

theorem wMF_supp_subset (p : Fin (D.n1G ECGad.mf + 2)) : D.wMF.supp p ⊆ D.blk1MF p :=
  (Classical.choose_spec D.exists_wspec_compileMF).2.2.2.1 p

/-- Every Kraus operator of a location of the measurement-free compiled circuit is a
combination of the labelled Kraus operators of the location of the circuit with classical
wires. -/
theorem spanLE_wMF (p : Fin (D.n1G ECGad.mf + 2)) :
    KFam.SpanLE (D.compileMF.gate p) (D.wMF.kind p).fam :=
  (Classical.choose_spec D.exists_wspec_compileMF).2.2.2.2 p

/-- **The measurement-free compiled circuit and its description with classical wires have the
same ideal outcome distribution**: the labels of the classical data dephase nothing that the
readout sees. -/
theorem ideal_wMF [DecidableEq Out] : D.compileMF.ideal = D.wMF.circuit.ideal :=
  ChCircuit.ideal_eq_of_spanLE D.wMF_input.symm D.wMF_read.symm D.spanLE_wMF D.wMF.isClassical

end GSpec

end CompiledEC

end HilbertMB
