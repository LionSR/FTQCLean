# The measurement-free 4D memory: summary, and the plan it came from

## Summary of the results

**The result.** A fixed circuit of preparations, CNOT, Hadamard and `CCZ` gates keeps the 6 logical qubits of the 4D toric code on `(ℤ/L)⁴`. It has no measurement, no classical computation and no decoder: Toom's rule is run by the gates. It has a threshold for stochastic Pauli noise, for arbitrary operators on random locations, for Hamiltonian noise with one environment that is
never renewed, and for interactions between distant qubits. For power laws the condition `α > 4` is sharp for this scheme. All theorems below are in Lean, in `FTQCLean/FT/LocalDecoder/SweepRule/Unitary/`, with the standard axioms only.

**Common hypotheses.** `L ≥ 8`. A round has two half rounds (one for each sector) of 11 steps, with new ancillas in each. Noise acts after every step of `T` rounds; then `L + 1` rounds without faults follow. The data are encoded perfectly at the start. The error is the trace distance of data and a reference system `R` to the state before the circuit.

**Constants.** `N = 352 T L⁴` is the number of locations.

    p₀ = linkedRate = e^(−477) / 45056 ≈ 10^(−212),     n(L) = ⌊⌊L/4⌋ / 3232768⌋ + 1,     B(p) = linkedBound T L p = exp(N (p/p₀)^n(L)) − 1.

### Thresholds

| Theorem (file) | Noise | Condition | Bound |
|---|---|---|---|
| `frame_threshold` (`Threshold`), `circuit_threshold` (`Circuit`) | Local stochastic faults with rate `p`, all Pauli errors on them. The first is for Pauli frames, the second for state vectors | `p ≤ r⁷`, `causes · r ≤ θ` | Probability of a fault set that is not corrected: at most `S(r)`, see below |
| `decouples_threshold` (`Environment`) | The same fault sets; any operators on the faulty qubits and an environment | the same | The same, for "the data do not decouple from the environment" |
| `memory_threshold` (`Mixture`) | The same fault sets; an adversary with isometries on the faulty qubits and the environment, who can read discarded ancillas in the standard basis | the same | Trace distance at most `S(r)` |
| `harmless_threshold`, `memory_threshold_linked` (`Linked`) | As `circuit_threshold` and `memory_threshold` | `p ≤ p₀` | `B(p)` |
| `hamiltonian_threshold` (`Hamiltonian`) | Any Hamiltonian of one environment, and a coupling of norm at most `η` at every location; product initial state | `η ≤ p₀`, `T > 0` | `3 B(η)` |
| `hamiltonian_threshold_correlated` (`Correlated`) | The same, with data, environment and reference in any pure state with encoded data | the same | `4 B(η)` |
| `many_body_threshold` (`LongRange`) | Terms on any sets of at most `m` qubits; initial state as in the line above | for each qubit and at each time `∑_{S ∋ q} ‖H_S‖ ≤ ρ^m`, `ρ ≤ p₀`, `m > 0` | `4 B(ρ)` |
| `long_range_threshold` (`LongRange`) | All pairs of qubits. The noise model and condition (5) of Aharonov, Kitaev, Preskill, quant-ph/0510231 | for each qubit and at each time `∑_{q'} ‖H_{q q'}‖ ≤ η ≤ p₀²` | `4 B(√η)` |
| `power_law_threshold` (`LongRange`) | Pairs with `‖H_{q q'}‖ ≤ λ (1 + d(q, q'))^(−α)` | `α > 4`, `η = 1024 λ ∑_{r ≥ 0} (r + 1)^(3 − α) ≤ p₀²` | `4 B(√η)` |

`S(r) = 2 (T + 1) L⁴ (causes · r / θ)^(⌊L/4⌋ / 57728)`, with `causes = 1368576` and `θ = Dim.thresholdRate 4 ≈ 10^(−207 000)`. So `p` has to be below about `10^(−1.45 · 10⁶)`. This bound has a better exponent than `B` and a far worse threshold.

### The converse

`power_law_no_threshold` (`LongRangeFailure`): for every `α ≤ 4` and `λ > 0` there is an `L₀` such that for all `L ≥ L₀` some couplings with `‖H_{q q'}‖ ≤ λ (1 + d)^(−α)` and one environment qubit give the same output for two orthogonal encoded states, for every `T > 0`. One of the two has an error of at least `1/2`. The couplings are the worst case, chosen for the code,
and act after the first step only. It is a statement on this scheme, not on all schemes. For the surface code and stochastic errors of pairs with probability `A p / r²`, Fowler and Martinis, arXiv:1401.2466, have a counting argument, "a provable lack of a threshold error rate" in their words.

### Limits

- **The constants have no practical meaning.** In `B` the exponent `n(L)` is 1 for `L < 12 931 072`, so a larger `L` helps only from there on.
- **It is a memory.** Logical gates: only a proof on paper (refereed) that Toom's rule tolerates transversal CNOT and a Hadamard gate by duality, for stochastic noise (`dklp_logical_gates_theorem_a.md`).
- **Ends.** The encoded state is given perfectly, and the last `L + 1` rounds have no faults. They play the part of an ideal decoder.
- **Discarded ancillas** are removed cleanly in the theorems with Hamiltonians: the environment neither acts on them nor reads them afterwards.
- **Steps are instantaneous**, with the noise between them, and the circuit is clocked. The environment has a finite dimension, and the couplings are bounded and continuous in time.
- **Four dimensions.** In fewer dimensions of real space the gates are not local.

### What is new, and sources

The idea of the circuit is from Dennis, Kitaev, Landahl, Preskill, quant-ph/0110143, Section X, and the kind of circuit from arXiv:2408.09524. The long-range noise model and the bound for its fault paths are from Aharonov, Kitaev, Preskill, who prove a threshold for computation with concatenated codes; `long_range_threshold` is their model for another scheme, not the answer to an open
question. Measurement-free schemes under noise defined by a bound on fault paths exist in two dimensions with concatenated codes (Dünnweber, Styliaris, Trivedi, arXiv:2601.20818). For details see `dklp_nonmarkovian_prior_art.md` and the reports `referee_dklp_*.md`. The referee's verdict on `power_law_no_threshold` is *correct and sharp* (third addendum in `referee_dklp_hamiltonian.md`).

---

# The plan (written before the proofs)

**Status, 2026-12-25.** A proposal, written in 30 minutes. The section "The lemma in full" was refereed (`referee_dklp_nonmarkovian.md`: correct). **Part A is in Lean:** Lemma 1 and Corollary 2 in
`FT/Counting/FaultClusters/LinkedWalk.lean`, and Lemmas 3 and 4, Proposition 5, the expansion and the better stochastic threshold in `SweepRule/Unitary/Linked.lean`. **Part B is in Lean:** `hamiltonian_threshold` in
`SweepRule/Unitary/Hamiltonian.lean`, with `Periods.lean`. It is the statement of target 1 with the restrictions of Section 6 of that part: the environment does not touch discarded ancillas and starts in a product state. The second restriction is removed in `hamiltonian_threshold_correlated` (`Correlated.lean`), with `4` in place of `3`. The text below is the plan as it was written before.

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

`Crowded` in `FT/LocalDecoder/SweepRule/HigherDimension/Window.lean` is exactly the hypothesis (`α = rate 4 = 82`, `m = ⌊L/4⌋`), and `mem_boundaries_errors` says that without a crowded walk the memory works.

**By-product for stochastic noise.** The step from circuit faults to the model takes a seventh root and the count of noise points a 352nd root. The lemma works with circuit faults directly, without roots:

| | log₁₀ of the proved threshold |
|---|---|
| now, `(thresholdRate 4 / causes)^7` | about `-1 450 000` |
| with the lemma, `linkThreshold 5632 5 17` (last section) | about `-212` |

The price is a smaller constant in the exponent, `n₀` about `L / 1.3·10^7`: for smaller `L` the bound does not improve with `L`. Both numbers are far from practice.

**Amplitudes.** Existing: `Amplitudes.mul` and `amplitudes_const` (`FT/Hamiltonian/FaultPaths/PeriodAmplitudes.lean`), `amplitudes_hamiltonian` (`FT/Hamiltonian/FaultPaths/PeriodHamiltonian.lean`), `traceDistance_le_of_amplitudes` (`FT/Hamiltonian/FaultPaths/BathAmplitudes.lean`). The reset of the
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
1. B1. Checked: overlapping locations are **not** an obstruction, see the last section. What remains is bookkeeping, a product of `22 (T + 1 + L)` periods.
2. A1 has bookkeeping of a dyadic sum. No hard step is known to me. The proof below is refereed, and in Lean.
3. Novelty. **See now `dklp_nonmarkovian_prior_art.md`, which finds the target new and names arXiv:2601.20818 as the closest result.** Before that: one web search and two searches of an index found no such theorem for a 4D code or a measurement-free circuit. The nearest paper is Zhao, Han, Liu, arXiv:2612.22323 (searched, not read in full): independent
   general channels at all locations of a circuit with measurement, noiseless classical decoding and an ideal final recovery, for qLDPC codes with *linear confinement* `|E|_σ ≤ κ |σ(E)|` up to a scale that grows with the code.
   The 4D toric code does not have this: an `ℓ × ℓ` square of faces has a syndrome of `4 ℓ` edges and no equivalent error with fewer than `ℓ²` faces. For a common environment they write: "establishing sustainable
   single-shot thresholds in non-Markovian settings remains an important future direction." So the Hamiltonian version would be new as far as this search goes, for a code outside their class.

**Not covered even then.** An environment of infinite dimension, unbounded couplings, a perfect start, the last `L + 1` rounds.

## The lemma in full

### 1. The abstract lemma

**Setting.** `V` is a finite set (the circuit locations) with a symmetric function `δ : V × V → ℕ`. No triangle inequality is used. For `G ≥ 16` let `g(s) = G s²`. Two sets `S, S'` are *far* if
`δ(x, y) > g(min(#S, #S'))` for all `x ∈ S`, `y ∈ S'` (`ClusterCount.farRel`). Every finite `Φ ⊆ V` has a decomposition into clusters: disjoint nonempty sets, any two of them far, none of them decomposable
(`ClusterBound.exists_decomp`). A cluster is the same as a linked set that is maximal in this sense (`LinkedSets.linked_iff_irred`).

**Lemma 1.** Let `m ≥ 1`, `J ⊆ {0, …, m−1}`, `Φ ⊆ V`, `c : J → Φ`, `β' ≥ 1`, with

- (i) `δ(c(j), c(k)) ≤ 2 |j − k| + 8` for `j, k ∈ J`;
- (ii) every `l ∈ Φ` is `c(j)` for at most `β'` indices `j`.

Let `M ≥ 1` be such that every cluster of `Φ` has at most `M` points. Then `#J < 4 β' M + 16 β' m / G`.

*Proof.* For `i ≥ 0` let class `i` be the clusters `S` with `2^i ≤ #S < 2^(i+1)`. Only `i ≤ I = ⌊log₂ M⌋` occur.

*Clusters met in one class.* Let `S ≠ S'` be of class `i`, and `c(j) ∈ S`, `c(k) ∈ S'`. Then `min(#S, #S') ≥ 2^i`, and `g` is monotone, so `G 4^i < δ(c(j), c(k)) ≤ 2 |j − k| + 8`. Since `G 4^i ≥ 16`,

    |j − k| > (G 4^i − 8) / 2 ≥ G 4^i / 4.

For each cluster of class `i` that contains some `c(j)` choose one such index. There are, say, `r_i` of them, all in `{0, …, m−1}`, any two at distance more than `G 4^i / 4`. So `(r_i − 1) G 4^i / 4 ≤ m`, that is
`r_i ≤ 1 + 4 m / (G 4^i)` (also if `r_i = 0`).

*Indices in one class.* By (ii) a cluster `S` contains `c(j)` for at most `β' #S < β' 2^(i+1)` indices. So the number of `j` with `c(j)` in class `i` is at most `β' 2^(i+1) r_i ≤ 2 β' 2^i + 8 β' m / (G 2^i)`.

*Sum.* Every `c(j)` lies in one cluster. With `∑_{i ≤ I} 2^i < 2 · 2^I ≤ 2 M` and `∑_i 2^(−i) ≤ 2` (strictly less for a finite sum)

    #J ≤ ∑_{i ≤ I} (2 β' 2^i + 8 β' m / (G 2^i)) < 4 β' M + 16 β' m / G.   ∎

**Corollary 2.** Let also `m ≤ 2 α #J` with `α ≥ 1`, and `G = 64 α β'`. Then `Φ` contains a linked set with at least

    n₀ = ⌊m / (16 α β')⌋ + 1

points. If `m < 16 α β'` this is `n₀ = 1`, and the claim is only that `Φ` is not empty.

*Proof.* `J` is not empty since `m ≥ 1`, so `Φ` has a cluster. If all clusters had fewer than `n₀` points, then `M = n₀ − 1 ≤ m / (16 α β')` would be a bound with `M ≥ 1`. The lemma gives
`#J < m / (4α) + m / (4α) = m / (2α)`, against `m ≤ 2 α #J`. So a cluster has at least `n₀` points, and it is linked. ∎

*Why the square.* With `g(s) = G s` every class would contribute `8 β' m / G`, and `log₂ M` classes would need `G` of the order `log m`. Any power larger than 1 works.

### 2. The noise points and their causes

**Input from the Toom proof.** `Crowded S α m` (`FT/LocalDecoder/SweepRule/HigherDimension/Window.lean`): there are a point `z` and `m` steps, each at most 1 in time and at most 2 in every coordinate, and `J ⊆ Fin m` with `m ≤ 2 α #J`, such that the
positions `x_j = (n_j, w_j)`, `j ∈ J`, are different and `w_j ∈ S n_j`. The time is truncated at 0 and the space is `(ℤ/L)^4`. Write `|·|` for the distance to 0 on `ℤ/L` (`ZMod.valMinAbs`), and for the maximum over the
coordinates. Truncation and reduction do not increase distances, so

    |n_j − n_k| ≤ |j − k|,   |w_j − w_k| ≤ 2 |j − k|.      (1)

**The distance of circuit locations.** A location is `l = ((h, μ), (v, S))`: half round `h < 2T`, step `μ < 11`, cell `(v, S)`. Odd half rounds are written on the dual lattice, and `dualCell (v, S) = (−v, Sᶜ)`. So put
`x(l) = v` for even `h` and `x(l) = −v` for odd `h`, and

    δ(l, l') = max(|h − h'|, |x(l) − x(l')|).

It is symmetric. One distance serves both sectors. A ball of radius `r` has at most `(2r + 1)^5 · 11 · 16 ≤ 5632 (r + 1)^5` points, since `2r + 1 ≤ 2 (r + 1)`.

**Lemma 3.** Let `P` be compatible with `Φ`, `s ∈ {0, 1}`, `σ_0(w) = w`, `σ_1(w) = −w`. Let `(n, w)` be a noise point of the sector `s`: `w ∈ noiseSet (newErrors Ψ) (measurementErrors Ψ) n` with `Ψ = faultSet P T s`. (By `errors_faultSet` these are `newE P s` and `measE P s`.) Then there is `l ∈ Φ` with

- `2n − h ∈ {1, 2, 3, 4}`;
- `|x(l) − σ_s(w)| ≤ 4`.

One can choose `l` such that each `l` is chosen for at most `β' = 7 · 352 = 2464` noise points of the sector.

*Proof.* `n = t + 1`, as `noiseSet 0 = ∅`. By `exists_place` the point is caused by a fault `z = (t, d)` of the sector with `d.1 = w − shift I − shift I'`, `#I ≤ 2`, `I' ⊆ d.2`; every coordinate of the
displacement is 0, 1 or 2. By `exists_mem_of_ne` there is `l ∈ Φ` with `Causes s l z`: a qubit `q ∈ supp l` with `Rel s h μ q t d`. The three cases of `Rel` are `h = 2t + s`, `h = 2t + s − 2`, `h = 2t + s − 1`, so
`2n − h = 2t + 2 − h` is `2 − s`, `4 − s` or `3 − s`, in `{1, …, 4}`.
In the first two cases `h ≡ s`, `d` and `q` are in the same coordinates, and `|q.1 − d.1| ≤ 1` (`edg`, `fwd` or equal). In the third `h ≢ s`, and `|q.1 − (dualCell d).1| ≤ 1` (`cof` or equal) with `(dualCell d).1 = −d.1`. In all cases
the point `q.1` in the coordinates of `x` is at distance at most 1 from `σ_s(d.1)`. A location has `|q.1 − v| ≤ 1` for its qubits. Together `2 + 1 + 1 = 4`.
*Count.* Choose for every noise point one place and one fault `z`, and one cause `l`. Given `l`, there are at most 7 faults `z` of the sector (`card_effects_le`), and given `z` and the place (at most 352, `placeCount_eq`), the
point is determined. ∎

**Lemma 4.** If the noise set of a sector is crowded with `(α, m)`, `m ≥ 1`, then `Φ` contains a linked set, for `δ` and `g(s) = 64 α β' s²`, with at least `⌊m / (16 α β')⌋ + 1` points.

*Proof.* Let `c(j)` be the chosen cause of `x_j`. (ii) holds because the `x_j`, `j ∈ J`, are different. For (i): from `h = 2n − e` with `1 ≤ e ≤ 4` and (1), `|h_j − h_k| ≤ 2 |j − k| + 3`, and
`|x(c(j)) − x(c(k))| ≤ 4 + 2 |j − k| + 4`, as `σ_s` preserves distances. Use Corollary 2. ∎

### 3. The plug into the Toom proof

Take `α = rate 4 = 82`, `m = ⌊L/4⌋`, `β' = 2464`. Then `16 α β' = 3 232 768` and

    G = 64 α β' = 12 931 072,      n₀ = ⌊⌊L/4⌋ / 3 232 768⌋ + 1.

**Proposition 5.** Let `L ≥ 8`. If `Φ` is not `Harmless`, then `Φ` contains a linked set with at least `n₀` points.

*Proof.* The proof of `circuit_threshold` shows `Harmless Φ` if `Restored P (T + 1 + L)` for all `P` compatible with `Φ`. (In Lean this step has to be split off from the sum; it does not use the noise.) Let it fail for `P`.
By `restored_of_good` one sector `s` is not `Good`. By `errors_faultSet` its process is `errors (toomRule) (newE P s) (measE P s)`, and there are no faults at times `t ≥ T + 1` (`exists_mem_of_ne`). `mem_boundaries_errors` with
`T + 1` for `T`, `R = L`, `m = ⌊L/4⌋` (`4m ≤ L`, `7 < L`, `m ≤ R`) says: if the noise set is not crowded with `(82, m)`, the sector is good. So it is crowded. Use Lemma 4. ∎

The event on the right is the same for both sectors, so there is no factor 2 and no union of two events.

### 4. The plug into `expands_linked`

Its hypotheses, for `V = CLoc T L`:

| Hypothesis | Here |
|---|---|
| `δ` symmetric, `g` monotone | yes |
| `#{y : δ x y ≤ r} ≤ c (r + 1)^D`, `c > 0` | `c = 5632`, `D = 5` |
| `g(s) + 1 ≤ exp(a √s)` for all `s` | `a = 17`, see below |
| `0 ≤ p ≤ p₀ = linkThreshold c D a = exp(−(1 + 4 a (D + 2))) / (8 c)` | `p₀ = exp(−477) / 45056`, about `10^(−211.8)` |

*The third line.* For `s = 0` it is `1 ≤ 1`. For `s ≥ 1`: `G s² + 1 ≤ (G + 1) s²`. With `u = √s ≥ 1` and `ln u ≤ u − 1`, `s² = u⁴ ≤ exp(4 (u − 1)) ≤ exp(17 (u − 1))`. And `G + 1 = 12 931 073 ≤ e^17 ≈ 24 154 952`. The product is at most
`exp(17 u)`.

**Conclusion.** With `N = #CLoc = 352 T L^4` the indicator of "`Φ` contains a linked set with `n₀` points" has an expansion `∑ a_i 1[S_i ⊆ Φ]` with `∑ |a_i| p^(#S_i) ≤ ε = exp(N (p/p₀)^(n₀)) − 1`.

- *Stochastic noise.* For local stochastic weights with the rate `p`, the sum of `w_Φ` over the sets that are not `Harmless` is at most `ε`: take the expectation of the expansion, with `P(S_i ⊆ Φ) ≤ p^(#S_i)`. Then
  `decouples_of_harmless` and the proof of `memory_threshold` give the trace distance at most `ε`. Here `p` is the rate of the circuit itself.
- *Amplitudes.* `traceDistance_le_of_amplitudes` takes exactly this expansion, and gives `3 ε`.

*What it means.* For `L < 4 · 3 232 768` one has `n₀ = 1` and the bound is not better than for a single fault. The decay in `L` starts at about `1.3 · 10^7`. The present `circuit_threshold` has the exponent `⌊L/4⌋ / 57 728`
of its small quantity, and a threshold of about `10^(−1 450 000)`. Neither theorem contains the other.

### 5. Overlapping locations in the Hamiltonian module

**They are not an obstruction, and nothing has to be refined.** `amplitudes_hamiltonian` (`FT/Hamiltonian/FaultPaths/PeriodHamiltonian.lean`) asks for:

- `IsLabelling P`, `P : S → X → Pauli ι`: `P s 0 = 1` and `P s (a + b)` equals `P s a · P s b` up to a phase, for **each** location `s`. There is no condition on two different locations: no disjoint supports, no commutation. The proof
  needs only that a product of errors at the locations is again one, up to a phase (`listOp_mul`), and this holds in the Pauli group for any supports;
- a list of the locations without repetition, and a finite `X`, one additive group for all `s`;
- `IsPeriod`: self-adjoint terms, continuous in time, with norm at most `η`.

*Choice.* `S = CLoc T L`, `X` = pairs of bit vectors on the register `Anc ⊕ Dat`, and `P s (z, x)` = the Pauli operator of `(z, x)` restricted to the qubits of `s`, with phase 0. Restriction is additive, so it is a labelling. Every operator
on the qubits of `s` and `E` is a term of this form, by `isSupportedOn_mem_span_pauli`. That many labels give the same operator does no harm, since `X` does not enter the bounds.

*Coordinates.* Odd half rounds are written on the dual lattice, with ideal Hadamard gates on the data. So a physical term `H_l` enters conjugated by Hadamard gates on its own qubits. This changes neither its support nor its norm.
*Coefficients.* Expand `H_l(t)` in Pauli operators on the qubits of `l`, use one label for each, and 0 for all other labels. The coefficients are partial traces of `H_l(t)` with Pauli operators, so they are continuous in `t`.

*What must be disjoint* are the sets of locations of two different periods, in `Amplitudes.mul`. They are, because the step is a part of the name of the location.

*A good fault path.* The amplitude of `Φ` for the whole circuit is a sum of products over the steps, with Pauli errors in step `i` on the union of the supports of the locations of `Φ` in step `i`. This is `faultyAt Φ i`. So every term is a
Pauli branch of `gadget`, and `pauliBranch_mem` makes it a scalar on the code space.

**Hypotheses of `traceDistance_le_of_amplitudes`** (`FT/Hamiltonian/FaultPaths/BathAmplitudes.lean`), for a pure state `ψ` and vectors `y Φ k`, `k` the discarded ancillas and the final state of the environment:

| Hypothesis | Source |
|---|---|
| `‖∑_{Φ ⊇ S} y Φ‖ ≤ p^(#S)` | `Amplitudes.bounded` of the product of all periods |
| the bad event `Expands p univ … ε` | Section 4 |
| `y Φ k = c • ψ` for good `Φ` | the paragraph above |
| the total vector has norm 1 | `Amplitudes.preserves` |

The ideal steps enter with `amplitudes_const`: gates are isometries (`step_isometry`), the reset is a complete family (`out_complete`, `inj_isometry`). The steps without faults are periods with an empty set of locations, in which the
environment evolves freely. `ψ` may be a state of data and reference; the environment starts in a product with it. `S` must not be empty, so `T ≥ 1`.

The environment does not act on the discarded ancillas, and in this version it does not read them either: the Hamiltonians do not depend on `ks`. See Section 6.

**So part B is work and not risk.** `FT/LocalDecoder/SweepingMachine/Circuit/PeriodMemory.lean` (378 lines) and `HamiltonianMemory.lean` (159 lines) do the same for the 2D memory and serve as a pattern. Estimate for part B: 350–550 lines.

### 6. The three needs named in the prior-art note

`dklp_nonmarkovian_prior_art.md` lists what the proof needs beyond the library.

| Need | In this plan? |
|---|---|
| 1. Amplitudes with discarded ancillas | **Yes, for ancillas that nobody touches afterwards.** With an open extension, see below |
| 2. The cause-set reduction for amplitudes | **Yes, and it is not needed in the form feared there.** No rate `κ p^(1/β)` appears |
| 3. A reference system | **Yes**, about 20–30 lines that the estimate of part B did not name |

**1. Discarded ancillas.** `traceDistance_le_of_amplitudes` has an index `k` over which the output is summed. Take `k = (ks, i)`: the basis states of all discarded ancillas and the final basis state of the environment. This is the partial trace over
both. The reset is the family `|+⟩⟨k|`, complete by `out_complete`, and `amplitudes_const` accepts it. So the ancillas are a part of the environment in the sense that they are traced out.
*Not covered:* the environment acts again on ancillas that were discarded. In an `Amplitudes` family the operators on `E` do not see the index `ks`. To include it, the reset must become one isometry
`∑_k |+⟩⟨k| ⊗ |k⟩` into a larger environment. The scalars on the code space are a linear space, so sums over `k` do no harm and the claim should stay true. But `Amplitudes` fixes one Pauli circuit for each index, and would have to be generalized. I
have not estimated this carefully; it is not in the 350–550 lines. **This is a real restriction of the model** and has to be in the docstring. `memory_threshold` lets the adversary read the discarded ancillas; the Hamiltonian version would not.

**2. Cause sets.** Amplitudes are only ever attached to sets `Φ` of circuit locations, never to sets of faults of the reduced model. The reduction is used for a statement about one fixed `Φ`: if `Φ` is not `Harmless`, it contains a large linked set
(Proposition 5). There the worst Pauli errors for this `Φ` are chosen, which is allowed, since no weights are involved. The bad event is then a property of `Φ` alone, and `expands_linked` handles its signed weights. `β' = 2464` enters the constants `G` and
`n₀`, not the power of the rate. The reduction is local in the sense asked for: Lemma 3 bounds the distance between a noise point and its cause.

**3. Reference system.** Take the pure state `ψ` on data and reference `R` as the state of `traceDistance_le_of_amplitudes`, and `K ⊗ 1_R` for the operators. Two small facts are needed: `Bounded` and `Preserves` survive `⊗ 1_R` (sum over the basis
states of `R`), and a good fault path gives `c • ψ` with one `c` for all components of `R`. The second is why `pauliBranch_mem` was proved as one scalar on the whole code space. Mixed inputs follow by purification.
*Not covered:* data entangled with the *environment* at the start. `memory_threshold` allows this, the Hamiltonian version would not.

**The nearest result** is Dünnweber, Styliaris, Trivedi, arXiv:2601.20818 (known to me only from the prior-art note): measurement-free, two-dimensional, a concatenated code, with the bound `‖E(F)‖ ≤ η^|F|` on fault paths as the definition of the noise. Here it
would be the 4D toric code, and the bound would be derived from `‖H_l‖ ≤ η`, by `amplitudes_hamiltonian`. It has to be cited in the docstring of the final theorem.

### 7. Checks by computer

`scripts/crowded_walk_check.py`:

- the causes, by enumeration for every kind of location, with a superset of the gates: the space distance is at most 2 (Lemma 3 uses 4), `2n − h` takes the values 1, 2, 3, 4, and a location causes at most 154 noise points (Lemma 3 uses 2464). With 154
  instead of 2464 all constants would improve by a factor 16; proving it is an option for later;
- the inequality of Lemma 1 with `β' = 1`, `G = 16, 32, 64`, for 450 random and hierarchical sets with `m ≤ 1500`. It holds, and the left side is at most 0.17 times the right side. So these tests do not come close to the bound, and are only a
  protection against gross mistakes. The referee's adversarial search reaches 0.25, and explains that the count itself is loose by a factor of about 3.
