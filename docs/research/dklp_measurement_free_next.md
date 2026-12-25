# After the measurement-free 4D memory: what to prove next

**Status, 2026-12-25.** A proposal, written in 30 minutes. Nothing here is in Lean or refereed, and nothing was tested numerically except the arithmetic of the constants.

## Ranking

| | Target | Value | Risk |
|---|---|---|---|
| **1** | **Coherent and non-Markovian noise in the measurement-free 4D circuit** (local noise of Aliferis, Gottesman, Preskill, quant-ph/0504218, Section 11), with a bound exponential in `L` | Removes the main gap of `memory_threshold`. All parts of the machine are quantum and noisy; the 2D theorems of the library for such noise have a classical decoder without faults. The same lemma improves the proved threshold for stochastic noise very much | Medium |
| 2 | No operation without faults at the ends: noisy product state, `T` noisy rounds, noisy readout of every qubit, classical decoding | An experiment without ideal quantum operations, in the `Z` and in the `X` basis. The end is easy: readout errors are faults of one more round, and the decoder runs Toom's rule. The start is new: a product state is a superposition over the syndromes of the other sector. It does not cover an unknown encoded state | Low to medium |
| 3 | Logical gates: transversal CNOT between two blocks, Toom's rule running | First step to computation | High: a CNOT copies the errors of one block to the other, so its new errors are not local stochastic. Toom's proof for one noise set has to be extended |
| 4 | A realistic constant from smaller cause sets | Small. The size comes from the entropy of walks and from `placeCount 4 = 352`, not from the cause sets | |

The `L + 1` last rounds without faults are an ideal decoder, as in the definitions of Aliferis, Gottesman and Preskill. This is why I put target 2 second.

## Target 1

**Statement.** The circuit is that of `memory_threshold`. After every step the qubits and one environment, never renewed, evolve with `1 ⊗ H_B(t) + ∑_l H_l(t)`, `‖H_l‖ ≤ η`, `H_l` on the qubits of the location `l` and the
environment. For `η ≤ η₀` the trace distance to the encoded state after `T` rounds is at most `3 (exp(N (η/η₀)^(cL)) - 1)`, `N` the number of locations. Small systematic rotations are a special case.

**Why the present proof does not give it.** It adds the probabilities of all walks with many faults. For amplitudes only the sum over all fault paths that contain a given set is small, and the walks overlap.

**Idea.** The library can treat one kind of event with amplitudes: "there is a linked set of `n₀` faults" (`LinkedSets.expands_linked`), where two linked sets may be joined if their distance is at most `g(size of the
smaller one)`. So it is enough to show:

> **Lemma.** Let a walk of `m` steps meet at least `m / (2α)` different noise points, each with a fault nearby, and let one fault serve at most `β'` noise points. Then the faults contain a linked set, for `g(s) = G s²`, with at least `m / C` points.

*Proof (sketch).* Decompose the faults into clusters for `g`. Suppose all have fewer than `n₀` faults. Consider the clusters with `2^j` to `2^(j+1)` faults. Two of them have a distance of more than `G 4^j`, so the walk
meets at most `1 + c m / (G 4^j)` of them, and they serve at most `2 β' 2^j (1 + c m / (G 4^j))` noise points. The sum over all `j` with `2^j < n₀` is at most `4 β' n₀ + 4 c β' m / G`. This is less than `m / (2α)` if `G = 16 c α β'` and
`n₀ = m / (16 α β')`. ∎

With `g` linear there would be a factor `log n₀`; the square removes it, and `expands_linked` allows every polynomial. So the exponent stays linear in `L`.

`Crowded` in `Dim/Window.lean` is exactly the hypothesis (`α = rate 4 = 82`, `m = ⌊L/4⌋`), and `mem_boundaries_errors` says that without a crowded walk the memory works.

**By-product for stochastic noise.** The step from circuit faults to the model takes a seventh root and the count of noise points a 352nd root. The lemma works with circuit faults directly, without roots:

| | `log₁₀` of the proved threshold |
|---|---|
| now, `(thresholdRate 4 / causes)^7` | about `-1 450 000` |
| with the lemma, `linkThreshold`, `G` between `10^5` and `10^7`, `D = 5` | roughly `-150` to `-200` |

The second line is an estimate, since `G` and the count of balls are not fixed yet. The price is a smaller constant in the exponent, `n₀` about `L / 10^7`. Both numbers are far from practice.

**Amplitudes.** Existing: `Amplitudes.mul` and `amplitudes_const` (`FT/PeriodAmplitudes.lean`), `amplitudes_hamiltonian` (`FT/PeriodHamiltonian.lean`), `traceDistance_le_of_amplitudes` (`FT/BathAmplitudes.lean`). The reset of the
ancillas is a complete family (`out_complete`, `inj_isometry`), as `amplitudes_const` needs. A good fault path gives a multiple of the encoded state by `decouples_of_harmless`.

| Part | Lines |
|---|---|
| A1. Lemma above for walks on the torus | 180–280 |
| A2. Failure of the circuit needs a linked set of circuit locations (causes, distance on locations, balls), expansion, better stochastic threshold | 200–300 |
| B1. Labelled Pauli errors on disjoint locations of each step, amplitudes of the whole circuit | 250–350 |
| B2. Good paths, trace distance, Hamiltonian noise | 150–250 |
| **Total** | **780–1180** |

Suggested limits: 650 for part A, then a report; 1400 in all. Part A is useful alone.

**Risks.**
1. B1. The Hamiltonian module needs a labelling of the errors by locations. The locations here overlap (a data qubit has its own location in a step with gates), so disjoint locations have to be chosen. I have not checked the exact hypotheses.
2. A1 has bookkeeping of a dyadic sum. No hard step is known to me, but the sketch is not refereed.
3. Novelty. One web search and two searches of an index found no such theorem for a 4D code or a measurement-free circuit. The nearest paper is Zhao, Han, Liu, arXiv:2612.22323 (searched, not read in full): independent
   general channels at all locations of a circuit with measurement, noiseless classical decoding and an ideal final recovery, for qLDPC codes with *linear confinement* `|E|_σ ≤ κ |σ(E)|` up to a scale that grows with the code.
   The 4D toric code does not have this: an `ℓ × ℓ` square of faces has a syndrome of `4 ℓ` edges and no equivalent error with fewer than `ℓ²` faces. For a common environment they write: "establishing sustainable
   single-shot thresholds in non-Markovian settings remains an important future direction." So the Hamiltonian version would be new as far as this search goes, for a code outside their class.

**Not covered even then.** An environment of infinite dimension, unbounded couplings, a perfect start, the last `L + 1` rounds.
