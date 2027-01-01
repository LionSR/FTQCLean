# After Hamiltonian noise: logical gates in the measurement-free 4D scheme

**Status, 2026-12-25.** A proposal, written in 30 minutes. Not refereed, nothing in Lean. One small simulation.

## Ranking

| | Target | Value | Risk |
|---|---|---|---|
| **1** | **Transversal logical gates in every round, without measurement and without waiting**: blocks of the 4D code with CNOT, Hadamard with duality and `CZ` with duality, Toom's rule running all the time | From a memory to a (Clifford) computer | Medium |
| 2 | An environment correlated with the data at the start | Removes one restriction of `hamiltonian_threshold`. `y Φ = (1 ⊗ V_Φ) Ψ` for good `Φ` holds already; missing is a version of `traceDistance_le_of_bad_part` for it. 120–200 lines | Low |
| 3 | An environment that keeps acting on discarded ancillas | Removes the other restriction, the more serious one for the physics. The reset becomes the isometry `∑ \|+⟩⟨k\| ⊗ \|k⟩` into an environment that grows, so `Amplitudes` has to be generalized. 300–500 lines | Medium |
| 4 | A threshold that is not astronomically small | Small, see below | |

**Where `10^(−212)` comes from.** `linkedRate = exp(−(1 + 4 a (D + 2))) / (8 c)`, `a = 17`, `D = 5`, `c = 5632`. The exponential gives `10^(−207)`, and in it only `a (D + 2) = 119` matters. `a` is about `ln G`, with `G = 64 α β' ≈ 1.3·10^7`. With the
counted `β' = 154` instead of 2464 one gets `a = 14` and `10^(−175)`. The rest is a loss of the general estimate `g(s) + 1 ≤ exp(a √s)`, which charges the gap of the smallest clusters at all scales; a count adapted to `G s²` might give `10^(−40)`. This is a
guess. In a simulation Toom's rule fails somewhere near 0.5 %. No constant from this method will be close to that.

## Target 1

**The model.** Several blocks `b`. One *label* is a pair (block, sector). Its errors are a 2-chain on the 4D torus; the second sector is written on the dual lattice, as in `Unitary/`. Transversal gates act on the labels only:

- CNOT from `a` to `b`: `X_b += X_a`, `Z_a += Z_b`;
- Hadamard on all qubits with the relabelling by the dual lattice (this is `dualize`): `X_b ↔ Z_b`;
- `CZ` between each qubit and its dual: `Z_b += X_b`.

In the coordinates used here none of them moves a cell. So between two rounds the errors `E_j` of the labels change by a matrix: `E_j ↦ ∑_k A_t(j, k) E_k` with few entries 1 in each row and column.

**Idea: the excuse property survives such a map.** In the Toom proof a marked vertex that is not near a fault has excuses: marked vertices one round before, for every direction. The marks of `∑_k A(j, k) E_k` lie in the union of the marks of the `E_k`. So a marked
vertex of the label `j` has its excuses among the labels `k` with `A(j, k) = 1`. Run the same proof on pairs (label, vertex): the space-time graph gets additional links between labels that meet in a gate. A step of a walk then has at most `w` times as many
choices, `w` the number of entries in a row or column. The noise points and the count of a crowded walk stay as they are.

**Theorem A (target, for errors on faces and syndromes).** For every sequence of such matrices and local stochastic errors of rate `p ≤ p₀(w)` in `T` rounds, after `L` clean rounds every label is the boundary of a 3-chain, except with probability at most
`K T L^4 (p/p₀)^(cL)`, `K` the number of labels. There is a gate in every round, with no waiting.

**Theorem B (target, for the circuit).** The same for the circuit of `Unitary/` with these gates between the rounds: except with small probability the encoded state is the ideal logical circuit applied to the input. Then adversarial and Hamiltonian noise as before.
For Hamiltonian noise the locations need a distance with balls of polynomial size, so either the number of blocks enters the threshold, or the blocks lie on a lattice with gates between neighbours. The second is natural and enough.

**What is not trivial.** The homological part. `Trivial A s E` says that `E` is a boundary up to pieces near the components of `A`. After a gate `E_a + E_b` is trivial for the union of the two mark sets, which has other components, and has to be brought
back to the marks of `E_a + E_b` alone. This should work as in `Trivial.step`, by filling in small boxes, if the union does not have large components. I have not written it out.

| Part | Lines |
|---|---|
| A1. The system on pairs (label, vertex), excuses, the graph, walks and their number | 300–450 |
| A2. The homological step for a gate | 150–250 |
| A3. Theorem A | 100–150 |
| B1. Blocks and gates in the circuit: frames, causes, Hilbert space | 350–500 |
| B2. General noise and Hamiltonian noise | 250–400 |
| **Total** | **1150–1750** |

Suggested limits: 850 for Theorem A, then a report; 2000 in all. First the proof on paper and a referee, as last time.

**Simulation** (`scripts/toom_network_check.py`): 4 labels, 60 rounds, in every round random additions between pairs of labels, independent errors of rate `p` on faces and syndromes, then clean rounds. Failed labels out of 20 for each `L`:

| | `p = 0.001` | `0.003` | `0.006` |
|---|---|---|---|
| `L = 6`, without / with gates | 0 / 0 | 0 / 3 | 7 / 20 |
| `L = 8`, without / with gates | 0 / 0 | 0 / 4 | 14 / 20 |

So the gates lower the threshold, as they should, and the scheme works at `p = 0.001`. These are 5 runs for each entry.

**Prior art, checked shortly.** Ponarovsky, arXiv:2610.38847 (I read the abstract, the introduction and parts of Section 4), **claims fault-tolerant computation with the 4D toric code and a sweep rule**, for stochastic Pauli noise: transversal CNOT, and `H`, `S`, `T` by gate
teleportation with measurement, noiseless classical logic, and a depth of about `n` for each logical layer. So "logical gates with a local rule in 4D" is **not** new as an idea, and tracking Toom's contours through a CNOT is also done there. Not found there: no
measurement, no classical computation, Hadamard without teleportation, a gate in every round, coherent noise, a formal proof. Dünnweber, Styliaris, Trivedi, arXiv:2601.20818, have measurement-free computation in 2D with a concatenated code. A real search has to
come before the proof.

**What it would not give.** A universal set of gates. There is no `T` gate here, and without measurement I do not see how to inject magic states. The gates listed generate a part of the Clifford group on the 6 logical qubits of each block; which part is not worked out. The gate `CZ` with
duality connects `v` with `−v`, so it is local only on a folded lattice, and its signs on the stabilizers have to be checked.

## Recommendation

Target 2 first, as a small completion (it makes `hamiltonian_threshold` as general in the input as `memory_threshold`), then target 1 with the paper proof of Theorem A.
