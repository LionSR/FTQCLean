# Local decoders: optimal time, and the exponent of the distance

Status lines at the end say what is proved in Lean.

## What is known

| Source | Failure | Time | Remark |
| --- | --- | --- | --- |
| Lake, arXiv:2506.03266, Thm. "threshold scaling and expected decoding time" | `(p/p_c)^Ω(L^β)`, `β > log_13 2 ≈ 0.27` | mean `O((log L)^η)`, `η < log_2 13 ≈ 3.7` | offline, `2D log₂ L` bits per site, any `p`-bounded noise |
| same, Prop. "Gerrymandering" | `≥ exp(-O(L^{log_6 5}))` for some `p`-bounded noise | `Ω((log L)^{1.11})` for some `p`-bounded noise | so *that* decoder cannot have `β = η = 1` |
| same, Prop. in the same section | | `Ω((log L)^{1/D})` for i.i.d. noise, any local automaton | "we conjecture that log(L) is the best one can do for i.i.d noise with a local decoder" |
| Lake, arXiv:2510.08056; Balasubramanian–Davydova–Lake, arXiv:2412.19803; Selub–Bhardwaj–Lake, arXiv:2609.11457 | `(p/p_c)^Ω(L^β)`, `β` unspecified | | noisy measurements, real time |
| Yoshida–Lake–Yamasaki, arXiv:2602.20238 | `(p/p_th)^Ω(d^{η/log log d})` | | union-find, not local |
| Chan–Benjamin, arXiv:2305.18534 (Actis) | none proved | `O(d³)` worst case, mean by simulation | strictly local union-find, same parity scheme as below |

## Statement 1 (lower bound; Lake's conjecture)

A decoder is `T`-local if its correction on an edge depends only on the syndrome within
`∞`-distance `T` of the edge. This allows unbounded memory and computation. The decoder is not
assumed translation invariant. A correction is *valid* if it has the measured syndrome. Let
`λ = p/(1-p) ≤ 1`.

**Theorem.** On the `D`-dimensional torus of size `L ≥ (4T+6) K`, under i.i.d. noise,
`P(valid) ≤ (1 + λ^(2T+3))^(-K^D)`.

*Proof.* Place `m = K^D` straight chains `c_i` of `2T+3` edges from `a_i` to `b_i`, in cells of side
`4T+6`. For an error `z` and `S ⊆ [m]` let `z_S = z + Σ_{i∈S} c_i`. At most one `z_S` of a coset
`{z_S}` is corrected validly. Indeed, if `z_S` and `z_S'` are, and `i ∈ S Δ S'`, let `W` be the
ball of radius `T+1` about `a_i`. The edges leaving `W` are farther than `T` from every `a_j`, `b_j`,
so the two corrections agree on them, and the sum of the corrections has even boundary in `W`.
But its boundary is `Σ_{j ∈ SΔS'} (a_j + b_j)`, which has exactly one point, `a_i`, in `W`.
The weights satisfy `w(z_S) ≥ λ^{(2T+3)|S|} w(z)`, so
`P(valid) (1+λ^{2T+3})^m ≤ Σ_{z valid} Σ_S w(z_S) ≤ 1`. ∎

Consequences: (a) `m = 1`: a decoder that runs for a fixed time `T` fails with probability at least
`λ^{2T+3}/2`; (b) every local decoder, even with a clairvoyant stopping time, needs mean time
`Ω(log L)`, in every dimension. The footnote of Lake (a matching with all edges of length
`(log L)^{1/D}` exists) is not contradicted: such a matching cannot be found locally.

## Statement 2 (upper bound: a cellular automaton with exponent 1)

One processor per check. State: a label (about `2 log₂ n` bits), a pointer to an incident edge, two
bits, one bit per incident half-edge, a clock. Each step reads the neighbours only:
`lab v := min (id(v)·n) (1 + min lab u)`; pointer to a neighbour of label one less; `y v` := own
syndrome plus the `y` of the vertices pointing to `v`; `act v := y v` at a root, else `act` of the
parent. This finds a root and a breadth-first tree in every cluster and the parity of the cluster.
Every `3R+4` steps the active vertices grow a half-edge. The output is `y` on the pointers.

* If all clusters have depth at most `R`, each phase simulates one round of the union-find growth.
* By the local primal–dual accounting (`UnionFindWitness.lean`), depth `R` or `3R` rounds need a
  connected set of `R` edges with a constant fraction of faults: probability `n·r^R`.
* The automaton runs with a small `R` first, stores the output, then with `R = n`. Failure is
  `exp(-Ω(d))` always; the output after `O(R²)` steps is already final except with probability
  `n·r^R`. So the mean decoding time is `O(log² n)`.

The automaton is a simplified Actis; the architecture is not new. New: the proofs, that is,
exponent `β = 1` for **every** local stochastic noise and `η ≤ 2`, both explicit, with labels of the same
size `O(log L)` bits. The model is weaker than Lake's in one respect: his definition of "local"
asks for a bounded number of automaton steps per feedback operation, and here feedback comes after
`O(log L)` steps.

## Statement 3 (the gap closed in the window model)

For the model of Statement 1 (unbounded memory) the optimal mean time is `Θ(log L)`. Decode the
window of radius `6R` with `3R` rounds of union-find growth, `R = 3D (log₂ L + 1)`.

* Call moves inside a cluster of the final erasure free, and every other edge a *hop*. By induction
  on `n`, the state after `n` rounds at `x` depends on the syndrome within `n` hops of `x`.
* If `y` is within `n` hops but at distance `ℓ ≥ 2n`, a path with the fewest hops enters every final
  cluster once. The local primal–dual count, done for every final cluster separately, gives a
  connected set of `ℓ` edges with at least `ℓ/14` faults.
* So the windows suffice except with probability `L^D r^R`. The naive bound for the radius,
  rounds times cluster size, would give only `log² L`.

## Not covered

Noisy measurements in real time; an automaton with `O(log L)` bits and mean time `o(log² L)`;
optimized constants; Lake's conjecture `η = 1` for his own message-passing decoder.

## Status

* Statement 1: proved. `FTQCLean/FT/LocalDecoderLower.lean`, `FTQCLean/FT/LocalDecoderTorus.lean`
  (`prob_valid_le`, `prob_not_valid_ge`, `exists_log_le_mean_time`).
* Statement 2: proved. `FTQCLean/Binary/ClusterAutomaton.lean`,
  `FTQCLean/Binary/UnionFindAutomaton.lean`, `FTQCLean/FT/Counting/UnionFindAutomatonTail.lean`,
  `FTQCLean/FT/LocalDecoderTorusAutomaton.lean` (`decoder_isLocal`, `decoder_bounds`).
* Numerical checks: the automaton was simulated on `L = 8, 12` (130 samples, always a valid
  correction, and the short epoch agreed with the long one whenever its parameters sufficed); the
  packing bound was compared with all `0`-local rules on a ring of 12 edges.
* Statement 3: proved. `FTQCLean/Binary/UnionFindWitnessMulti.lean`,
  `FTQCLean/FT/Counting/UnionFindLocality.lean`, `FTQCLean/FT/LocalDecoderTorusOptimal.lean`
  (`windowed_isLocal`, `windowed_bounds`, `theta_log`).
