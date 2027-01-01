/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.CSSCircuit.SelectRoutedLaw
import FTQCLean.FT.ExRec.Hilbert.Memory.PauliLift

/-!
# Pauli faults suffice on the circuit with classical control of selected attempts

The circuit with classical control `CSSTower.SelectCircuit.routedCM` of a circuit with selected
attempts acts at a switch on the slot qubit and on the qubit of the attempt that the records
choose (`CSSTower.SelectCircuit.routedBlk`). Its noise of Definition 14.1 is
`CMCircuit.noisySharedM` with these blocks: one environment shared by all locations, and at every
location a fault on the qubits of the location in the branch of the records.

This file applies the argument of Section 14.3.3 (`HilbertStrip.CMCircuit.ViewRealization`,
`exists_kron_of_pauliBranch`) to this noise: a property of the operators of the paths of an
extended rectangle that is linear in each path operator, such as the Kraus form of correctness
after a \*-decoder or the preservation of a filter, holds for every realization of the noise
once it holds for the Pauli branches. A Pauli branch at a switch is a Pauli operator of the slot
qubit and of the chosen qubit, after the exchange.

## Main statements

* `CSSTower.SelectCircuit.exists_kron_of_pauliBranch_routedCM`: **Kraus-form correctness for the
  Pauli branches gives it for every realization of Definition 14.1** on the circuit with
  classical control.
* `CSSTower.SelectCircuit.map_pOp_eq_zero_of_pauliBranch_routedCM`: a linear identity of the
  Pauli branches holds for every path operator of every realization.

## What this does not give

The decoders for which the Pauli branches of the extended rectangles of the simulation have the
Kraus form are not constructed here.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definitions 10.1, 14.1, 14.6, Theorem 10.3, Corollary 10.2 and Section 14.3.3;
P. Aliferis, D. Gottesman and J. Preskill, arXiv:quant-ph/0504218, §§5, 8.3.
-/

open Finset Matrix
open scoped Kronecker

namespace CSSTower

namespace SelectCircuit

open HilbertStrip HilbertStrip.CMCircuit PauliLift

variable {Out : Type} [Fintype Out] [DecidableEq Out] (D : SelectCircuit Out)
  (h2 : 2 ≤ D.prog.length) {Φ : Finset (Fin (D.prog.length - 2 + 2))}

/-- **Kraus-form correctness for the Pauli branches gives it for every realization of
Definition 14.1 on the circuit with classical control** (Gottesman, Section 14.3.3, by the
argument of Theorem 10.3): if a linear map `f` (a \*-decoder followed by an input filter) sends
every `t ⊗ E`, `t` a Pauli branch through `l` reporting `o` (at a switch a Pauli operator of the
slot qubit and the chosen qubit), to `g o` times an operator on the syndromes and the
environment, it sends the operator of every path of every realization of the noise confined to
`Φ` to `g` of the reported outcomes times such an operator. -/
theorem exists_kron_of_pauliBranch_routedCM
    (r : ((D.routedCM h2).noisySharedM (D.routedBlk h2)).Real Φ)
    {l : List (Fin (D.prog.length - 2 + 2))} {m : D.L → Bool} {A S : Type}
    (f : Matrix ((D.Q → F2) × r.1.1) ((D.Q → F2) × r.1.1) ℂ →ₗ[ℂ] Matrix (A × S) (A × S) ℂ)
    (g : (D.routedCM h2).OPath l → Matrix A A ℂ)
    (h : ∀ o, ∀ t ∈ (D.routedCM h2).branchSet Φ (fun x m => pauliMats (D.routedBlk h2 x m)) l m o,
      ∀ E : Matrix r.1.1 r.1.1 ℂ, ∃ Z, f (t ⊗ₖ E) = g o ⊗ₖ Z)
    (p : r.2.val.PIdx l) : ∃ Z, f (r.2.val.pOp l m p) = g (r.2.val.pOut l m p) ⊗ₖ Z :=
  r.2.val.exists_kron_of_pauliBranch r.2.property (D.gateLocalM_routedCM h2) f g h p

/-- **A linear identity of the Pauli branches holds for every realization of Definition 14.1 on
the circuit with classical control** (Gottesman, Section 14.3.3, by the argument of
Theorem 10.3), for instance the preservation of a filter. -/
theorem map_pOp_eq_zero_of_pauliBranch_routedCM
    (r : ((D.routedCM h2).noisySharedM (D.routedBlk h2)).Real Φ)
    {l : List (Fin (D.prog.length - 2 + 2))} {m : D.L → Bool} {V : Type} [AddCommGroup V]
    [Module ℂ V] (f : Matrix ((D.Q → F2) × r.1.1) ((D.Q → F2) × r.1.1) ℂ →ₗ[ℂ] V)
    (h : ∀ o, ∀ t ∈ (D.routedCM h2).branchSet Φ (fun x m => pauliMats (D.routedBlk h2 x m)) l m o,
      ∀ E : Matrix r.1.1 r.1.1 ℂ, f (t ⊗ₖ E) = 0)
    (p : r.2.val.PIdx l) : f (r.2.val.pOp l m p) = 0 :=
  r.2.val.map_pOp_eq_zero_of_pauliBranch r.2.property (D.gateLocalM_routedCM h2) f h p

end SelectCircuit

end CSSTower
