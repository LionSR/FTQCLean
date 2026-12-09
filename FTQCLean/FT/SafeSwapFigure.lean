/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.PermutationGadgets

/-!
# The safe SWAP of Figure 11.2, as printed

Gottesman's Figure 11.2 swaps two data qubits through one ancilla with three SWAP gates: on the
wires (ancilla, qubit 1), then (qubit 1, qubit 2), then (ancilla, qubit 2). As wires, the middle
gate acts on both data wires; as states, every gate acts on the ancilla's state and on the state
of one data qubit, since after the first gate the ancilla's state sits on the wire of qubit 1.
This is the book's "none of the three gates directly interacts the two data qubits", and in the
fault model of `SwapCircuit.propagate` (a faulty SWAP may damage both of its wires) one faulty
gate damages at most one data qubit, as the caption claims.

The circuit `SwapCircuit.viaAncilla` of `FTQCLean.FT.PermutationGadgets`, `(0, 1)`, `(0, 2)`,
`(0, 1)`, is a different circuit: it keeps the ancilla wire in every gate, so its middle gate acts
on the state of qubit 1 (then on the ancilla wire) and on qubit 2. It is not the printed figure,
and its failure (`SwapCircuit.viaAncilla_not_faultTolerant`) is not an erratum of the book.

The same three gates on arbitrary distinct wires are `SafeSwap.safeSwap_perm` and
`SafeSwap.safeSwap_single_fault` in `FTQCLean.FT.Assumptions.Architecture`, stated for Pauli
errors.

## Main statements

* `SwapCircuit.netPerm_figure11_2`: the circuit exchanges the two data qubits.
* `SwapCircuit.figure11_2_faultTolerant`: one faulty gate damages at most one data qubit.
* `SwapCircuit.card_data_figure11_2_le`: with one faulty gate, `r` errors become at most `r + 1`
  errors on the data qubits.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (2026 draft),
Section 11.5.2 (Figure 11.2, p. 190) and Section 15.2.2 (p. 284).
-/

open Finset

namespace SwapCircuit

/-- The circuit of Figure 11.2 as printed: wire `0` is the ancilla, wires `1` and `2` the data
qubits; the SWAPs act on the wires `(0, 1)`, `(1, 2)` and `(0, 2)`, in this order. -/
def figure11_2 : List (Fin 3 × Fin 3) := [(0, 1), (1, 2), (0, 2)]

/-- The circuit of Figure 11.2 exchanges the two data qubits and returns the ancilla to its
wire. -/
theorem netPerm_figure11_2 : netPerm figure11_2 = Equiv.swap 1 2 := by
  decide

/-- **Figure 11.2** (Gottesman, Section 11.5.2): in the circuit as printed, a single faulty gate
damages at most one data qubit. -/
theorem figure11_2_faultTolerant (j : ℕ) :
    #((propagate (singleFault figure11_2 j) ∅).filter fun w => w ≠ 0) ≤ 1 := by
  rcases lt_or_ge j 3 with hj | hj
  · interval_cases j <;> decide
  · have h : singleFault figure11_2 j = figure11_2.map fun g => (g, false) := by
      simp only [singleFault, figure11_2, List.mapIdx_cons, List.mapIdx_nil, List.map_cons,
        List.map_nil]
      simp only [Prod.mk.injEq, List.cons.injEq, true_and, decide_eq_false_iff_not, and_true]
      omega
    rw [h, propagate_noFault]
    simp

/-- With a single faulty gate, the circuit of Figure 11.2 turns `r` errors into at most `r + 1`
errors on the data qubits. -/
theorem card_data_figure11_2_le (j : ℕ) (A : Finset (Fin 3)) :
    #((propagate (singleFault figure11_2 j) A).filter fun w => w ≠ 0) ≤ #A + 1 := by
  rw [propagate_eq_image_union, filter_union]
  refine (card_union_le _ _).trans (Nat.add_le_add ?_ (figure11_2_faultTolerant j))
  exact (card_filter_le _ _).trans card_image_le

end SwapCircuit
