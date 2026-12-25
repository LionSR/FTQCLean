# Virmani–Huelga–Plenio, arXiv:quant-ph/0408076, Section II: labels of the three splittings

The Jamiołkowski state of a two-qubit operation is defined as

> ρ(E1,2) := I_A1 ⊗ I_A2 ⊗ E_B1,B2((|+⟩⟨+|)_A1,B1 ⊗ (|+⟩⟨+|)_A2,B2)

so `A1`, `A2` are the references and `B1`, `B2` are the two qubits of the gate. The text then
says:

> (a) an operation is separable iff the Jamiolkowski state is separable across the (A1A2)-(B1B2)
> split. […] (c) an operation is entanglement breaking iff the Jamiolkowski state is separable
> across the (A1B1)-(A2B2) split.

With the formula's labels, the splittings of (a) and (c) are swapped:

- A separable operation `E = Σ A ⊗ B` has a Jamiołkowski state that is separable across
  `A1B1 | A2B2`, the two sides of the gate.
- An entanglement-breaking operation is one whose state is separable across references versus
  gate qubits, `A1A2 | B1B2`.

The computation in Section III agrees with the physical reading and not with the formula's
labels: "The CNOT ... is represented by a Jamiolkowski state that is maximally entangled across
the (A1B1)-(A2B2) splitting". That holds for the references-versus-gate split, not for
`A1B1 | A2B2` in the formula's labels.

Our reading is that the text uses `1, 2` for reference/gate and `A, B` for the two qubits,
while the formula uses the opposite convention.

In short: eq. (1) makes `A_i` the reference of qubit `i`, while (a)–(c) and eq. (22) need `A1`,
`B1` to be the two inputs.

**Effect.** None on the definition of bi-entangling operations. Eq. (2) is the convex hull over
all three pairings of the four parties, so the set does not depend on the labels.
`FTQCLean/Clifford/NoisyGates/BiEntanglingCNOT.lean` uses the formula's labels and all three
pairings.
