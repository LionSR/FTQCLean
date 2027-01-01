/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.CSSCircuit.SelectRouted
import FTQCLean.FT.ExRec.SharedEnvironment.Routed

/-!
# The qubits that a switch may act on, over all the records

In the circuit with classical control of a circuit with selected attempts
(`CSSTower.SelectCircuit.routedCM`), a switch acts on its slot qubit `s` and on the qubit `a` at
the position of `s` in the attempt that the records choose (`CSSTower.SelectCircuit.routedBlk`).
Over all the records, the qubits of a location are the union `unionBlk` of these blocks: at a
switch, `s` and the qubits at the position of `s` in every attempt that some record chooses.

The noise of Definition 14.1 on the circuit is that of the blocks chosen by the records
(`HilbertStrip.CMCircuit.noisySharedM`, and with environment blocks
`HilbertStrip.CMCircuit.noisyEnvAnyM`). Every realization of it is a realization of the noise
with the constant blocks `unionBlk` (`CSSTower.SelectCircuit.noisySharedM_realizedIn_union`,
`CSSTower.SelectCircuit.noisyEnvAnyM_realizedIn_union`). The class of `unionBlk` is larger: a
fault at a switch may act on the qubits of every attempt at the position of `s`, which the
location does not do. It is used only inside the proof of the threshold: a bound proved for every
realization of the class of `unionBlk` holds for every realization of Definition 14.1 on the
circuit, and the statements quantify over the latter.

## Main definitions

* `CSSTower.SelectCircuit.unionBlk`: the qubits of a location over all the records.

## Main statements

* `CSSTower.SelectCircuit.routedBlk_subset_unionBlk`, `CSSTower.SelectCircuit.gateLocal_unionBlk`.
* `CSSTower.SelectCircuit.noisySharedM_realizedIn_union`,
  `CSSTower.SelectCircuit.noisyEnvAnyM_realizedIn_union`: **the noise of Definition 14.1 on the
  circuit with classical control is realized in the noise of the constant blocks `unionBlk`.**

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definitions 10.1, 14.1; P. Aliferis, D. Gottesman and J. Preskill,
arXiv:quant-ph/0504218, §8.3.
-/

open Finset

namespace CSSTower

namespace SelectCircuit

open HilbertStrip HilbertStrip.CMCircuit

variable {Out : Type} (D : SelectCircuit Out) (h2 : 2 ≤ D.prog.length)

/-- **The qubits of a location over all the records**: the union over the records `m` of the
qubits `routedBlk h2 j m` of the location `j` at `m`. -/
noncomputable def unionBlk (j : Fin (D.prog.length - 2 + 2)) : Finset D.Q :=
  univ.biUnion (D.routedBlk h2 j)

/-- The qubits of a location at a record are among its qubits over all the records. -/
theorem routedBlk_subset_unionBlk (j : Fin (D.prog.length - 2 + 2)) (m : D.L → Bool) :
    D.routedBlk h2 j m ⊆ D.unionBlk h2 j :=
  subset_biUnion_of_mem (D.routedBlk h2 j) (mem_univ m)

/-- The qubits of a location over all the records: the qubits of the location of `D`, and the
qubits of the exchange of its switch for some record. -/
theorem mem_unionBlk {j : Fin (D.prog.length - 2 + 2)} {q : D.Q} :
    q ∈ D.unionBlk h2 j ↔
      q ∈ (D.locAt h2 j).2.supp ∨ ∃ m, q ∈ D.switchBlk (D.choicesOn m) (D.locAt h2 j).1 := by
  simp only [unionBlk, mem_biUnion, mem_univ, true_and, routedBlk, mem_union,
    List.mem_toFinset]
  constructor
  · rintro ⟨m, h | h⟩
    · exact Or.inl h
    · exact Or.inr ⟨m, h⟩
  · rintro (h | ⟨m, h⟩)
    · exact ⟨fun _ => false, Or.inl h⟩
    · exact ⟨m, Or.inr h⟩

/-- **The locations act on their qubits over all the records.** -/
theorem gateLocal_unionBlk : (D.routedCM h2).GateLocal (D.unionBlk h2) :=
  (D.gateLocalM_routedCM h2).gateLocal (D.routedBlk_subset_unionBlk h2)

variable [Fintype Out] [DecidableEq Out]

/-- **The noise of Definition 14.1 on the circuit with classical control is realized in the noise
of the constant blocks `unionBlk`**, one shared environment. The class of `unionBlk` is larger;
it is used only inside proofs. -/
theorem noisySharedM_realizedIn_union :
    ((D.routedCM h2).noisySharedM (D.routedBlk h2)).RealizedIn
      ((D.routedCM h2).noisySharedAny (D.unionBlk h2)) :=
  noisySharedM_realizedIn_noisySharedAny (D.routedBlk_subset_unionBlk h2)

/-- **The noise of Definition 14.1 with environment blocks `En` on the circuit with classical
control is realized in the noise of the constant blocks `unionBlk`** with the same environment
blocks. The class of `unionBlk` is larger; it is used only inside proofs. -/
theorem noisyEnvAnyM_realizedIn_union (En : Finset D.Q) :
    ((D.routedCM h2).noisyEnvAnyM (D.routedBlk h2) En).RealizedIn
      ((D.routedCM h2).noisyEnvAny (D.unionBlk h2) En) :=
  noisyEnvAnyM_realizedIn_noisyEnvAny (D.routedBlk_subset_unionBlk h2) En

end SelectCircuit

end CSSTower
