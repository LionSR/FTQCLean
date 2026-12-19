/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.MFUniversal.GadSpec
import FTQCSkel.FT.MFUniversal.PhaseInject

/-!
# The encoded magic state from a non-fault-tolerant encoder (Sections 13.5, 15.3.1)

Gottesman, Section 13.5: an encoded magic state is produced with errors by a circuit that is
not fault tolerant, then distilled. Here the gadget of the preparation of a qubit in the
magic state `T|+⟩` (`MFGad.prepT`) is the preparation of `T|+⟩` on the qubit `1` of the block,
followed by the encoder of the 7-qubit code with that qubit as input: preparations of `|0⟩` on
the six other qubits, the `CNOT`s from the qubit `1` to the qubits `2` and `4` (`X₁X₂X₄` is a
logical `X` commuting with the gates that follow on the state `|0⟩` of the qubits `3, 5, 6`),
and the gates of the encoder of `|0̄⟩` (`MFGad.encL`). No location of it is a measurement.

Without faults the gadget prepares the encoded magic state: the chain of its locations, all
ideal, satisfies the gate properties for the preparation of `T|+⟩` with no fault. One fault
may leave an encoded error: the gadget is fragile.

## Main definitions

* `MFGad.tPrepL`, `MFGad.tPrepG`: the encoder with input `T|+⟩`, and the gadget of `prepT`.

## Main statements

* `MFGad.gadOK0_prepT`: the gadget is correct without faults.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Sections 13.1, 13.5, 15.3.1 (pp. 286–291).
-/

open Finset Matrix

namespace HilbertMB

open HilbertStrip SteaneCh Wire

namespace MFGad

section Encoder

variable {X : Type}

/-- **The encoder of the 7-qubit code on the qubits `b` with the magic state as input**
(Gottesman, Sections 13.1, 13.5): the preparation of `T|+⟩` on the qubit `b 1`, the
preparations of `|0⟩` on the six other qubits, the `CNOT`s from `b 1` to `b 2` and `b 4`, the
Hadamard gates on the qubits `3, 5, 6` and the nine `CNOT`s of the encoder of `|0̄⟩`. -/
noncomputable def tPrepL (b : Fin 7 → X) : List (WLoc X) :=
  [prepT (b 1), prep0 (b 0), prep0 (b 2), prep0 (b 3), prep0 (b 4), prep0 (b 5), prep0 (b 6),
    WLoc.cnot (b 1) (b 2), WLoc.cnot (b 1) (b 4),
    WLoc.had (b 3), WLoc.had (b 5), WLoc.had (b 6),
    WLoc.cnot (b 3) (b 0), WLoc.cnot (b 3) (b 1), WLoc.cnot (b 3) (b 2),
    WLoc.cnot (b 5) (b 0), WLoc.cnot (b 5) (b 1), WLoc.cnot (b 5) (b 4),
    WLoc.cnot (b 6) (b 0), WLoc.cnot (b 6) (b 2), WLoc.cnot (b 6) (b 4)]

/-- The encoder has `21` locations. -/
theorem length_tPrepL (b : Fin 7 → X) : (tPrepL b).length = 21 :=
  rfl

/-- The first location of the encoder is the preparation of the magic state. -/
theorem tPrepL_getD_zero (b : Fin 7 → X) (d : WLoc X) : (tPrepL b).getD 0 d = prepT (b 1) :=
  rfl

end Encoder

variable {W : Type}

/-- **The gadget of the preparation of the qubit `a` in the magic state** (Gottesman,
Sections 13.5, 15.3.1): the encoder with input `T|+⟩` on the data wires of the block of
`a`. -/
noncomputable def tPrepG (a : W) : List (WLoc (W × ECQ2)) :=
  tPrepL fun i => (a, dW i)

variable [Fintype W] [DecidableEq W]

-- SKEL unit=g15.mx_prep size=L route=ideal chain = |enc T⟩⟨x| ⊗ env; decode by the code frame
/-- **The gadget of the preparation of a magic state is correct without faults** (Gottesman,
Definitions 10.17, 10.18 with Sections 13.5, 15.3.1): for every environment and every family
of Kraus operators on the locations of the gadget, block local and ideal up to operators
diagonal in the bits they read, every Kraus operator of the chain satisfies the gate
propagation and correctness properties, with no fault, for the preparation of the qubit `a`
in the state `T|+⟩`. -/
theorem gadOK0_prepT {bit : W → Bool} {a : W} (ha : bit a = false)
    {Eb : Type} [Fintype Eb] [DecidableEq Eb] (e : W × ECQ2 → Eb)
    (f : ℕ → KFam ((W × ECQ2 → F2) × (W × ECQ2 → Eb))) (a0 : ℕ)
    (h1 : ∀ l ≤ (mfGad W).M, ∀ x,
      IsBlockLocal ((f (a0 + l)).op x) ((tPrepG a).getD l (WLoc.idle ∅)).supp)
    (h2 : ∀ l ≤ (mfGad W).M,
      KFam.CohIdealOn ((tPrepG a).getD l (WLoc.idle ∅)).fam (f (a0 + l)))
    (p : (KFam.chain f a0 ((mfGad W).M + 1)).idx) :
    BlockCode.IsGaCoh (mfCode.codeE bit e) 1 (prepT a).supp (prepT a).fam
      (CompiledEC.gOp ((KFam.chain f a0 ((mfGad W).M + 1)).op p)) 0 := by
  sorry

end MFGad

end HilbertMB
