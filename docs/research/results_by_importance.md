# New results, ordered by importance

Results proved in Lean during the research push of December 2026, ordered by my judgement of their
importance: first whether they settle a question that others stated as open, then how much they
improve the known bound, then how general they are. Every theorem named here is checked by the
kernel and depends only on the axioms `propext`, `Classical.choice` and `Quot.sound`. The comparison
with each source is in `docs/strengthenings.md`. "Not proved" lists the limits that matter for the
claim.

Novelty: for each item I searched arXiv and did not find an earlier proof. A search can miss work,
and none of this has been refereed.

## A. Open questions of others, settled with matching bounds

1. **The time overhead of noisy quantum circuits is logarithmic, and this is tight.**
   `NoisyReads.time_overhead`: computing the parity of `W D` bits with noisy circuits on `O(W)`
   qudits needs depth `Ω(log (W D))` times the noiseless depth `D`.
   `NoisyReads.exists_noisy_parity_circuit_of_error`: this depth is enough.
   Source: Nguyen–Pattison, arXiv:2411.03632, Outlook, suspect this without proof.
   Not proved: the input is read only through noisy gates, each of which depends on at most `k`
   bits; noiseless processing that does not touch the input is free; heralded erasures, queries in
   superposition and circuits without classical input are not covered.

2. **Lake's conjecture: a local decoder on the torus needs time `Ω(log L)`, and this is tight.**
   `LocalDecoder.Torus.exists_log_le_mean_time`: lower bound `Ω(log L)` for every dimension; the
   source proves `Ω((log L)^(1/D))` and conjectures `Ω(log L)` (arXiv:2506.03266).
   `LocalDecoder.Torus.theta_log`: mean time `Θ(log L)`.
   `LocalDecoder.Torus.decoder_bounds`: an explicit automaton with mean time `O(log² L)` and failure
   `exp(-Ω(L))`.
   Not proved: the matching upper bound uses unbounded memory per site; the automaton uses a common
   clock and labels of `O(log L)` bits.

3. **Union-find decoding: the same exponent as matching, for every detector graph.**
   `UnionFind.prob_uf_fail_errors_le`: logical failure with exponent `d/2` for every graph of
   bounded degree; the source proves `Ω(d^(η / log log d))` for the rotated surface code
   (Yoshida–Lake–Yamasaki, arXiv:2602.20238, Theorem 1).
   `UnionFind.expected_rounds_le_log`: `O(log n)` rounds of growth, against
   `exp O(log log n · log log log n)` in the source's Theorem 2.
   `FowlerCircuit.depolarizing_unionFind_sharp_le`: on a printed syndrome-extraction circuit of the
   planar code, threshold `1/430000` for depolarizing noise.
   Not proved: the rotated code of the source. The proved thresholds are far below simulated
   ones. Exponential suppression for union-find has also been claimed by others in unrefereed work.

4. **The critical noise of arbitrary `k`-qubit gates is `1 - Θ(1/√k)`.**
   `ArbitraryGates.critical_noise`: circuits of arbitrary `k`-qubit gates forget their input for
   depolarizing noise above `1 - 1/√(3k)`, and the order `1/√k` cannot be improved. The known bound
   for arbitrary gates was `1 - 1/k` (Razborov, quant-ph/0310136); `1 - Θ(1/√k)` was known for
   mixtures of unitaries (Kempe–Regev–Unger–de Wolf, arXiv:0802.1464).
   Not proved: I have not read Unger's 2008 thesis, which may contain this; check it before
   claiming novelty.

## B. Large improvements or new regimes

5. **Cluster decoders cannot correct more than `O(log d)` errors on quantum LDPC codes, and need
   a topological hypothesis to do better.**
   `ClusterGrowth.QuantumLimit.limit`: CSS codes with checks of weight at most 5, qubits in at most
   3 checks of each type, both distances `d`, and an error of weight `O(log d)` on which every
   output of a cluster decoder is a logical error; `ClusterGrowth.QuantumLimit.limit_growAll`
   covers Algorithm 1 of Delfosse–Londe–Beverland (arXiv:2103.08049) as printed.
   `ClusterGrowth.prob_fail_le_of_narrow`: an exponent linear in `d` when small connected kernel
   vectors are trivial, which holds for the surface code (`ClusterGrowth.prob_surface_fail_le`).
   Not proved: decoders that grow clusters in the order of soft information are not covered, and
   the counterexample does not contradict the source, which proves a bound for specific families.

6. **Rejecting runs with a small matching gap multiplies the error exponent by `1 + g`.**
   `MatchingGraph.prob_accepted_fail_le`, `MatchingGraph.prob_rejected_le`: for a minimum-cost
   matching decoder that rejects when the gap is at most `2 g d log (1/ρ)`, accepted failures have
   exponent `(1 + g) d` and rejections exponent `(1 - g) d`, with `ρ` the base of the matching
   bound. `FowlerCircuit.eightStep_acceptedFail_le`, `FowlerCircuit.eightStep_rejected_le`: the
   same on a printed syndrome-extraction circuit with depolarizing noise. Chen et al.,
   arXiv:2510.05222, observe the gain numerically and support it with a large-deviation principle
   that they do not prove; the gap is used for magic-state preparation and yoked codes.
   Not proved: optimality of the exponents for the circuit, and anything above the proved
   threshold.

7. **The renormalization group decoder of Bravyi and Haah has exponent `log₆ 3`, not `log₁₀ 2`.**
   `RGDecoder.RGCode.prob_fail_le` and `RGDecoder.RGCode.torus_prob_fail_le`: failure
   `|X| (K p)^(((Lt - 2)/6)^(log₆ 3))` for codes with topological order at scale `Lt`, under local
   stochastic noise; the source's exponent is `log₁₀ 2 ≈ 0.30` (arXiv:1112.3252, appendix), here
   `log₆ 3 ≈ 0.61`. Not proved: the source assumes `Lt ≤ L/2`, here `3 Lt ≤ L`.

8. **Cluster decoders of general LDPC codes have a threshold when the distance is polynomial.**
   `ClusterGrowth.prob_fail_le`: a constant threshold for every family of bounded degree with
   `d ≥ n^α`, for any choice of solutions inside the clusters; `ClusterGrowth.prob_active_le`:
   `O(log n)` rounds. Delfosse–Londe–Beverland (arXiv:2103.08049) leave the threshold open.
   `ClusterGrowth.Limit.limit`: the exponent `log d` cannot be improved in general, shown by a
   classical code.
   Not proved: only unsolvable clusters grow, unlike the printed Algorithm 1; the corresponding
   limit for quantum codes is in progress.

9. **Real-time local decoding with measurement errors, exponent `1` in `L`.**
   `LocalDecoder.Memory.prob_memory_fail_le`: a cellular automaton with one update per round and no
   backlog, failure `(T+1) L^D (r^L + r^(R+1))`; earlier local decoders in real time have
   `exp(-c L^β)` with an unspecified `β > 0` (Lake, arXiv:2510.08056; Selub–Bhardwaj–Lake,
   arXiv:2609.11457). `LocalDecoder.Memory.prob_window_memory_fail_le`: latency `6R`.
   Not proved: `exp(-Ω(L))` needs memory polynomial in `L` per site, while the sources need far
   less; the noise is phenomenological.
   `RingParity.mass_ge`: on a ring, a sum of functions of adjacent blocks is wrong about the logical
   bit with probability bounded below independently of the number of blocks.

10. **Three published conjectures are false.**
   * `EnergyBarrier.not_zhaoConjecture` (Zhao, arXiv:2506.19219, Conjecture 12, on energy barriers
     of tensor product codes): it fails by an unbounded factor, also for LDPC codes
     (`EnergyBarrier.Comb.barrier_tensor_lt`) and in the bound the source derives from it for 3D
     hypergraph products (`EnergyBarrier.Comb.zBarrier_hgp3_comb_lt`, with Zhao's barrier for
     Pauli walks in `EnergyBarrier.Comb.pauliBarrier_hgp3_comb_lt`).
   * `not_BBCoverConjecture` (Symons–Rajput–Browne, arXiv:2511.13560v3, Section 4): a
     `[[48, 2, 4]]` cover of a `[[24, 2, 5]]` code and a `[[40, 4, 7]]` cover of a `[[20, 4, 3]]`
     code. Not proved: checks of weight 6, the case most used in practice, remain open.
   * `not_A2BGATransversalCliffordConjecture` (Hopkin et al., arXiv:2605.19298v1): a `[[30, 2, 3]]`
     two-block code with a transversal logical `T†`, and `not_A2BGATransversalCliffordConjecture_sqrtT`,
     a `[[62, 2, 3]]` code with a transversal `√T`, a gate of the fourth level.
   The refutations are complete, but these conjectures were side remarks of their papers.

## C. Supporting results

11. **Matching decoders.** `MatchingGrowth.mean_growthTime_le`: the growth of sparse-blossom-type
   matching takes `O(log n)` time in expectation. `MatchingGrowth.prob_window_inexact_le_of_log_le`:
   windowed matching with buffers `O(log n)` agrees with global matching with high probability.
   `FowlerCircuit.eightStep_mean_growth_le`: the same growth bound on the printed circuit.

12. **The greedy decoder has exponent exactly `log₃ 2`.** `Toric.toric_greedyRadius_bounds`, and
   `FowlerCircuit.exists_threshold_greedy` at circuit level. Wootton (arXiv:1310.2393) found the
   exponent informally.

13. **Minor.** `ArbitraryGates.forgetsInput_two` (two-qubit gates, critical noise at most
    `0.3925`); `two_mul_sq_div_le_of_noise_step` (the χ² method cannot go below about `0.3596`);
    `StabCode.exists_level_card_ge` and `StabCode.sq_le_of_level_growth` (standard level-set
    bounds, used for the weight-4 conjecture); `TCount.Circuit.tCount_ge_of_pureCubic` (the
    isotropy floor `2n + 1` of Mazumder, arXiv:2610.01024v3, Corollaries 16 and 18, formalized: a
    known result).

## In progress, nothing proved yet

* Magic states: bound magic in two qubits and the conjecture on entanglement-breaking Pauli
  channels of Kitzinger–Eisert–Kunjwal (arXiv:2611.34872); the distillation threshold in the T
  direction beyond `0.173`; T-count lower bounds for layers of CCZ gates (arXiv:2610.01024, Open
  Problem on internal Hadamards); full fault distance of cultivation for every distance
  (arXiv:2611.24852).
  Numerically only: two-qubit Pauli channels whose single-qubit stabilizer reductions are
  entanglement-breaking appear to map every state into the stabilizer polytope, which would
  explain why the channel method of arXiv:2611.34872 gives no bound magic in two qubits.
* The conjecture `d = O(√n)` for codes with checks of weight 4 (arXiv:2601.19848), first for CSS
  codes whose qubits lie in at most two X checks.
* The reaction time of T gates with local decoders; lower bounds on the number of qubits of codes
  with a transversal non-Clifford gate.
