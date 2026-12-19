/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.MFUniversal.DistCode

/-!
# The magic state factory corrects one wrong magic state (Sections 13.5, 15.3.1)

Gottesman, Section 13.5 with Section 15.3.1 (pp. 288–291): the factory
`MFGad.facL` of `FTQCSkel.FT.MFUniversal.DistCode` prepares the magic state `T|+⟩` on its
output qubit from fifteen magic states, without measurement. This file states its
correctness for products of Kraus operators: with ideal locations, and also when one of the
fifteen preparations of magic states is replaced by an arbitrary operator on its qubit, every
product of one operator per location is the preparation of `T|+⟩` on the output qubit times
an operator on the other wires of the factory.

The reason: a wrong magic state makes its injection apply `T` or `Z T`
(`MFGad.listProds_tInjL_fault`): a phase error on one qubit of the code after the transversal
`T`. The decoder moves it to the four stabilizer qubits, where it is the column of that qubit,
never zero, and to a `Z` on the logical qubit, undone by the `Z` controlled by the syndrome
bits.

## Main statements

* `MFGad.listProds_facL`: the statement above.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 13.5, Section 15.3.1 (pp. 286–291).
-/

open Finset Matrix

namespace HilbertMB

open HilbertStrip SteaneCh Wire

namespace MFGad

-- SKEL unit=g15.md_fac size=L route=encoder state, T or ZT per qubit, decoder, syndrome h_i ≠ 0
/-- **The magic state factory without measurement corrects one wrong magic state**
(Gottesman, Section 13.5 with Section 15.3.1): if at most one of the fifteen preparations of
magic states is replaced by an arbitrary operator on its qubit, every product of one operator
per location of the factory, the other locations contributing Kraus operators of their ideal
channels, is a Kraus operator of the preparation of the output qubit in the magic state `T|+⟩`
times an operator on the other wires. -/
theorem listProds_facL {F : Finset ℕ} (hF : ∀ l ∈ F, ∃ i : Fin 15, l = 62 + 5 * i.val)
    (hc : #F ≤ 1) {P : Matrix (FW → F2) (FW → F2) ℂ} (hP : P ∈ listProds facL F) :
    ∃ (s : Lab ({FW.out} : Finset FW)) (R : Matrix (FW → F2) (FW → F2) ℂ),
      Matrix.IsSupportedOn (X := fun _ : FW => F2) R (univ.erase FW.out) ∧
        P = eraseOp {FW.out} (tState FW.out) s * R := by
  sorry

end MFGad

end HilbertMB
