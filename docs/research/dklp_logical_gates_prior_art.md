# Prior art: logical gates in the measurement-free 4D Toom scheme

Date: 2026-12-25. Paper only. Time box 1.5 hours. This is about the proposal
`dklp_logical_gates_proposal.md`, target 1.

The proposal applies transversal logical gates in every round to the 4D toric code, with Toom's
rule running all the time:
- CNOT between blocks;
- Hadamard, as `H^{⊗n}` with relabelling to the dual lattice;
- `CZ` between a block and its dual.

There is no measurement and no classical logic. It would come with a proof of a threshold, first
for stochastic noise (Theorem A), then for the circuit under adversarial and Hamiltonian noise
(Theorem B).

## Method

- Ponarovsky, arXiv:2610.38847 v3, was read in its gate sections: §§1–3, 4.1, 4.4–4.6, 5.2, 6
  and 7. Its key sentences were checked against the extracted text.
- A web and arXiv search covered:
  - local and cellular-automaton decoders with gates;
  - single-shot codes with transversal gates;
  - fold-transversal gates;
  - measurement-free computation;
  - coherent-noise thresholds.

arXiv IDs were checked against arXiv records. Apart from Ponarovsky, the details come from
abstracts.

## The closest paper: Ponarovsky, "Local Quantum Fault Tolerance Without Expansion", arXiv:2610.38847 (v3, 3 Dec 2026)

**Gates.** The universal set is `X, Z, CX, H, S, T`. Verbatim: "Logical Paulis and controlled-NOT
are transversal; the other gates use encoded-state gate teleportation [ZLC00]." There is one
logical qubit per block, and `|S⟩`, `|T⟩`, `|H⟩` resource states. Their preparation is not done:
"We neither prove nor describe that phase here".

**Hadamard.** The paper defines the fold-transversal Hadamard-type map `H_φ`: transversal `H`
followed by a "φ-transpose" onto the `(d, d − d′)` code (Def. 4.31–4.32, Claim 4.33, after
Breuckmann–Burton). It uses this map only inside the correction cycle and for an `X`-basis readout
of a discarded register. Verbatim (Fig. 9): "although the Hadamard (at least Hadamard-type) has an
O(1)-depth gate realization (at least when d′ = d/2), we still need all the operations on the
quantum register to be strictly transversal for the sake of the proof. Thus, we realize the
Hadamard via gate teleportation."

**`CZ`.** It appears in the notation only; there is no gadget.

**Gate rate.** "The even layers of C̃ are sweep cycles, while on the odd layers, we set the
realization of the logical gates" (proof of Lemma 6.2). Transversal `CX` can thus act every
other layer.
- **Teleported gates are slow.** They cost depth `O(n + log n)`, where `n` is the linear size of
  the lattice, and "During any classical feed-forward delay, the output register continues to
  undergo ordinary sweep cycles."
- **Logical measurement** needs a non-local classical decoding of depth `O(n)`.
- The paper states: "Our claim of constant depth is therefore about the recurring correction
  cycle, not the entire simulation of each logical gate."

**Tracking through gates.** The space-time base graph (Def. 5.14) links qubits that "are entangled
by a quantum gate". Gate layers propagate errors and do not shrink them (Claim 4.37, Cor. 4.38).
The Toom-contour proof covers a gate layer at every odd time step. **This is the "excuse property
survives a linear map" idea of the proposal, done for transversal CNOT.**

**Noise and measurement.**
- **Noise.** Local stochastic Pauli noise only (Def. 3.7). Faults are forced to be Pauli because
  "fault layers are followed by stabilizer measurements".
- **Measurement.** Syndromes are measured every cycle. Classical logic is noiseless, with
  "constant-depth noiseless classical computation" per time step. Teleportation needs
  feed-forward.
- **Not covered.** Coherent and Hamiltonian noise are not mentioned. Neither is operation without
  measurement.

**Proved.** A threshold with failure `poly · p^{Ω(n)}` for the whole computation (Lemma 6.2,
Thm 6.3), and the local higher-dimensional sweep rule (Claim 4.7). Initialization is not proved,
and there is no claim of constant total depth.

## Other work

| Paper | Gates | Noise | Measurement / classical logic | Gate rate | Proof? |
|---|---|---|---|---|---|
| Drechsler–Oreg–Aharonov, 2610.05589 | none (4D Toom memory) | local Pauli | none (synchronous CA, Floquet Lindbladian) | — | yes; names coherent noise open |
| Dünnweber–Styliaris–Trivedi, 2601.20818 | universal, 2D, concatenated code with a Gács hierarchy | AGP-type fault-path bound | none (dissipative QCA) | slow hierarchical gates | yes |
| Selub–Bhardwaj–Lake, 2609.11457 | 2D surface code: injection, lattice surgery, readout | stochastic, phenomenological | measurement + local classical CA | `O(L)` time scales | yes |
| Balasubramanian–Davydova–Lake, 2412.19803 | none (2D memory) | p-bounded circuit | measurement + local feedback | — | yes |
| Ren–Davydova–Balasubramanian–Bauer, 2611.08488 | memory; gates discussed only | local stochastic | measurement, on-the-fly decoding | — | yes (memory) |
| Kubica–Preskill 1809.10145; Vasmer–Browne–Kubica 2004.07247 | none (sweep memory) | stochastic | measurement | — | yes |
| Breuckmann–Duivenvoorden–Michels–Terhal 1609.00510; Duivenvoorden–Breuckmann–Terhal 1708.09286 | none (4D memory) | stochastic | measurement | — | numerics; RG decoder |
| Bombín 1404.5504 (gauge color code); Brown–Nickerson–Browne 1503.08217 | transversal gates with single-shot correction | stochastic | measurement | gates every round in principle | proof (memory and single-shot) / numerics |
| Zhou et al. 2406.17653; Cain et al. 2403.03272 | transversal gates, `O(1)` syndrome rounds per gate | stochastic | global decoder, feed-forward | `O(1)` rounds per gate | proof / numerics |
| Moussa 1603.02286; Breuckmann–Burton 2202.06647; Guernut–Vuillot 2411.18287 | fold-transversal `H` (duality + permutation), `CZ`/`S` across the fold | — / stochastic | measurement | — | constructions / numerics |
| Aasen et al. 2506.15130 | full Clifford set on rotated 4D geometric codes, single-shot | stochastic | measurement | — | design / numerics |
| Jochym-O'Connor–Yoder 2010.02238 | transversal CCCZ on a 4D toric-code variant | — | — | — | construction |
| Bombín–Chhajlany–Horodecki–Martin-Delgado 0907.5228 | transversal gates for self-correcting color codes in high dimension | thermal | — | — | partly heuristic |
| Heußen et al. 2307.13296; Butt et al. 2410.13568; Veroni–Paler–Giudice 2412.15187 | measurement-free correction and computation, small or concatenated codes | circuit-level stochastic | none | — | numerics |
| Han et al. 2609.20537 | none | coherent / channel, code capacity | ideal syndromes, global decoder | — | yes (one-shot) |

## Verdict: what is new

**Not new** (done by Ponarovsky, for stochastic Pauli noise with measurement):
- logical gates with a local rule on the 4D toric code;
- transversal CNOT interleaved with correction cycles at a constant rate;
- the proof idea that Toom contours, or excuses, are tracked through the linear maps of transversal
  gates.

The Hadamard-type map `H_φ` is also written down there. Measurement-free 4D Toom *memory* under
Pauli noise is Drechsler–Oreg–Aharonov. Measurement-free memory under Hamiltonian noise is this
library's (per the proposal's `hamiltonian_threshold`).

**New, as far as we found:**
1. **Gates without measurement and classical logic.** No measurement-free gate result exists for
   the 4D code. The only proved measurement-free computation is 2D and concatenated
   (2601.20818).
2. **Hadamard by duality, in every round, as a computational gate.** Ponarovsky avoided this
   deliberately to keep every operation "strictly transversal for the sake of the proof". So this
   is a real, if technical, step beyond him.
3. **`CZ` between a block and its dual,** with a local rule and a proof. Fold-transversal `CZ` is
   known only as a construction.
4. **Coherent, adversarial or Hamiltonian noise with gates.** This is the largest gap: no
   local-decoder or Toom-rule result with gates under such noise exists, and even the 4D Toom
   memory is open there outside this library.

## Technical points the search raised (to check before the proof)

- **Orientation under `CZ` with duality.** The proposal says the gates do not move a cell. But
  `CZ` between a face and its dual pairs `v` with `−v` (the proposal's own remark). Toom's rule is
  anisotropic: an excuse lies in the *forward* directions. Under `v ↦ −v` the forward directions
  of one sector become backward ones. So the excuse argument for `Z_b += X_b` may combine
  contours eroding in opposite directions. This must be checked, or the rule of one sector
  reflected. It is a real risk for `CZ`, not for CNOT.
- **The same check for `H` with duality.** The dual lattice is a half-shift, which is harmless.
  But the face `(i, j)` goes to the dual face of the complementary pair `(k, l)`. Whether the `X`
  rule after `H` matches the `Z` rule in orientation needs a line of verification.
  Ponarovsky's choice not to use `H_φ` "for the sake of the proof" suggests the permutation
  complicates the space-time graph.
- **Logical content.** The gates generate a subgroup of the Clifford group on the 6 logical qubits
  of each block. Clifford circuits are classically simulable (Gottesman–Knill). Without a
  measurement-free injection of magic states there is no universality; neither paper nor search
  offers a measurement-free injection for this code. So the result would be a fault-tolerance
  theorem for gates, not a quantum computer.

## Is it worth 2000 lines?

**Only in a reduced form.** Items 1 and 4 are new and natural for this library: CNOT and `H`
without measurement, under Hamiltonian noise. They reuse what exists:
- the measurement-free 4D circuit;
- the Hamiltonian lifting `amplitudes_hamiltonian` and `period_memory`;
- the Toom proof, now with labels.

Ponarovsky's CNOT argument is a template for A1.

Recommendation:
1. **Theorem A for CNOT only first** (the proposal's A1–A3), capped at about 700 lines. Then lift
   it to the circuit and Hamiltonian noise (B1–B2) by the existing machinery, about 600 lines.
2. **Add `H` with duality** only after a paper check of the orientation point above, about 200
   lines.
3. **Drop `CZ` with duality** unless the orientation check passes cleanly. It needs a folded
   lattice and opposite orientations, and adds little, since the group is Clifford either way.

A total of about 1500 lines for CNOT and `H`, measurement-free, under Hamiltonian noise, would be a
clean "first" theorem. The full 2000 with `CZ` is not worth the extra risk. Frame the result as
fault-tolerant Clifford gates in a measurement-free local memory, not as computation.
