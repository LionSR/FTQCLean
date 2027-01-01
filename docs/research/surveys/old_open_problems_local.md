# Old open problems near local decoders: a short survey

Date: 2026-12-25. The status of each problem was checked in the papers named below, read as PDF,
unless it says otherwise. The search was short; "open" means that we found no solution.

## Ranking

| Problem | Stated | Tractability | Impact |
|---|---|---|---|
| 1. Two-state, two-neighbour automata with noise forget | Toom et al. 1990 | medium | high in its field |
| 2. Memory of invariant local decoders: lower bound | not stated as a problem in what we read | low | high |
| 3. Noisy majority and GKL rules in one dimension | 1978, 1987 | low to medium | high |
| 4. Noisy surjective automata forget | 2019 | medium for subclasses | medium |
| 5. Self-correction of the 3D Bacon–Shor model | Bacon 2005 | low | very high |

## 1. Positive rates for the simplest automata (recommended)

A site has a state in `{0,1}`. Its next state is `1` with probability `p_{ab}`, where `a`, `b` are the
states of the site and of its right neighbour, independently for all sites. If all four numbers are
strictly between `0` and `1`, does the automaton forget its initial state?

* Gács' counterexample in one dimension needs very many states. For two states and two neighbours
  the question is open: Casse, arXiv:2212.02176 (2022), says that it is open for about 10 % of the
  parameters.
* Toom et al. (1990) conjectured the answer yes for `p_{01} = p_{10}`; this is quoted from
  Gluchowski and Menz, arXiv:2312.06935, since we have not seen the original.
* In continuous time the case `p_{01} = p_{10}` is proved in arXiv:2312.06935. The general case is
  reduced to noisy East models in arXiv:2508.08459 and arXiv:2611.17861 (November 2026). These
  authors are active, so the continuous case is not a good target. Their results do not state the
  case of discrete time.

### Progress (2026-12-25)

*Proved in Lean* (`FTQCLean/FT/LocalDecoder/Automata/SimpleAutomaton.lean`), with `q = p_{01} = p_{10}` and all four
probabilities strictly between `0` and `1`:

* `forgets_of_additive`: if `p_{00} ≤ p_{11}`, the automaton forgets its initial state,
  exponentially fast and uniformly, for every `q` and every noise, however small. This is half of
  the conjecture for `p_{01} = p_{10}`.
* `forgets_of_monotone`: the same for `p_{00} ≤ p_{01}, p_{10} ≤ p_{11}` without `p_{01} = p_{10}`.
  This case is known (Gray 1987, quoted in arXiv:2306.13226 for all monotone two-state
  nearest-neighbour rules in one dimension); the proof here is short.
* `forgets_of_dual`: the criterion behind both. If in a basis `1, χ` the coefficients of the update,
  the constant included, have absolute sum less than `1`, the automaton forgets.

The criterion is that of Leontovitch and Vaserstein. The point is the choice of the basis: for
`p_{00} ≤ p_{11} ≤ q` take `χ(0) = 1` and `χ(1) = -(q - p_{11})/(q - p_{00})`, so that the linear terms
vanish. Whether this region was known is open for us: Toom et al. (1990) have results for about
90 % of the parameters, and we could not read the book.

*What is left.* The case `p_{11} < p_{00}`. The criterion covers a part of it: on a grid of `8000`
points, `7028` have `p_{00} ≤ p_{11}` or satisfy the criterion for one of `82` bases, and all `972`
others have `p_{11} < p_{00}`. These are, up to exchanging the states, near `p_{11} = 0`, `q = 1`.

*Correction.* An earlier version of this note counted points with a criterion without the constant
term. That is not justified; the published criterion includes it.

*Why the rest is hard.* For `p_{11} = 0`, `q = 1` the pattern `011011…` is reproduced without errors,
in three phases. So no argument over a fixed number of steps can work uniformly for small noise.
With `p_{00} = 0.2` and noise `0.02` two copies with the usual coupling keep about `0.43` different
sites. Weights that depend on the number of adjacent sites of the dual did not help.

*Numerical evidence for more.* With the usual coupling, a linear program finds the largest density
of different sites that is consistent on blocks. It is `0`, up to rounding, with blocks of three or four
sites at some points that the criterion does not cover, for example `p_{00} = 0.9` with noise
`0.02`. On a grid of the parameters in `[1/8, 7/8]` with `p_{01} = p_{10}` it is `0` at all points that
the criterion leaves. This is not a proof, not even at the grid points, since the numbers are
rounded. For `p_{00}` fixed and noise to `0` the density tends to about `2/3` for blocks of three.

*Sources.* The conjecture is quoted from arXiv:2312.06935. A copy of Toom's articles is on the pages
of P. Gács at Boston University, which this session could not reach; the exact wording of 1990 has
still to be checked.

## 2. Memory of local decoders

Constant memory for the toric code is reached without translation invariance, and
`poly(log log L)` with it (Selub, Bhardwaj and Lake, arXiv:2609.11457). Among their open questions
are decoders without a global clock and with faulty classical processors. We found no lower bound.
For rules without memory (a function of the syndrome near the site) a no-go theorem looks possible:
without noise two far defects of the same kind move in the same way and never meet. It would be a
clean statement, but not the answer to a named old question.

## 3. Majority and GKL rules

Gray outlined a proof that the noisy nearest-neighbour majority rule in one dimension forgets, for
small symmetric noise; larger neighbourhoods and the symmetric majority rule in two dimensions are
open (Marcovici, Sablik and Taati, arXiv:1712.05500, Problem 7). For the GKL rule (1978) with
symmetric noise the question was open in 2012 (thesis arXiv:1312.3612); biased noise was solved by
Park. We found no later proof.

## 4. Surjective automata

"Is every perturbation of a surjective CA with a positive permutation noise ergodic?" (Problem 6 of
arXiv:1712.05500, published 2019). It is less than ten years old. `additive_fails` in this library
is a related statement for finite systems.

## 5. Three-dimensional Bacon–Shor model

Bacon, quant-ph/0506023, asks whether the model is self-correcting and suggests Monte Carlo
simulations. We found no proof in either direction. The Hamiltonian has terms that do not commute,
and we have no approach.

## Not suitable

* Toric codes in four dimensions with local rules: largely done (arXiv:1609.00510, 1809.10145).
* Undecidability of forgetting at a fixed noise rate: claimed in 2026 with Lean proofs by Douglas
  and Mghirbi (preprint, not peer reviewed; we read only its summary).

Not checked: Harrington's thesis (the server was not reachable from here), and the open questions of
Brown et al., arXiv:1411.6643, beyond a search for the word "open".

## Published theorems that our methods could strengthen

| Theorem | What we could add | Tractability | Impact |
|---|---|---|---|
| A. Tamiya and Koashi, arXiv:2609.20708: coherent threshold | see below | done for local checks, but **known** (Han et al., arXiv:2609.20537) | low |
| B. Selub, Bhardwaj and Lake, arXiv:2609.11457: invariant toric decoders | explicit exponent and threshold, faulty gates, general channels | done (Statements 16, 17, 19 and 20 of `local_decoders.md`) | high |
| C. Kim and McGinley, arXiv:2607.21706: general local channels on the code state | noise in the syndrome extraction | done for the toric code (Statement 20) | high |
| D. Marcovici, Sablik and Taati, arXiv:1712.05500: noisy additive automata | finite systems without translation invariance | partly done (`additive_fails`) | low |

*Chosen: A.* The theorem holds for coherent `Z` rotations, ideal syndrome measurement,
maximum-likelihood recovery and a bounded number of logical qubits (the bound has a factor
`2^k - 1`). The authors name as future work circuit-level coherent errors, more practical decoders,
and high-rate codes.

*Goal.* For stabilizer codes with local checks on a graph of polynomial growth, any number of logical
qubits, a minimum-weight decoder, and independent general channels near the identity: failure at
most about `n (C p)^m` with `m` of the order `d / log² d`. Later the same for noisy circuits. For
codes on expanding graphs the counting below fails, so that this would not contain the theorem of
Tamiya and Koashi for all codes; their exponent `d` is also better.

*Plan.*

1. A union bound over clusters of faults for signed weights. **Proved**
   (`FTQCLean/FT/Counting/FaultClusters/ClusterBound.lean`, `expands_cluster`), under a condition of Kotecký and Preiss.
2. Clusters of size `s` that are farther apart than `15 s (log₂ s + 1)²` satisfy the condition for
   small `p`: count the clusters by trees. **Proved** (`ClusterCount.lean`, `smallNear`,
   `sum_large_le`; `ClusterGrowth.lean`, `growth_of_ball`).
3. If all clusters have size at most `m`, less than half of every connected set with at least `d`
   qubits is faulty, so that the minimum-weight decoder corrects. **Proved** (`ClusterDensity.lean`,
   `card_inter_le`; `ClusterDecoding.lean`, `add_mem_hat`).
4. The link to channels. **Proved** (`ClusterChannels.lean`, `traceDistance_corrected_le`).

*Result.* `ClusterGrowth.traceDistance_corrected_le_of_ball`: let balls of radius `r` have at most
`c (r+1)^D` qubits, and any two qubits of a check have distance at most 1. With
`p₀ = exp(-(36 D + 73)) / (8 c)`, independent channels at distance at most `p ≤ p₀` from the identity,
ideal syndrome measurement and any minimum-weight decoder give trace distance at most
`2 (exp(n (p/p₀)^(m+1)) - 1)` to the encoded state, if the code has distance at least
`5 m (log₂ m + 1)²`. The number of logical qubits is arbitrary, and the state may be entangled with a
reference system. For the toric code: `ClusterToric.toric_corrected_le`, `toric_threshold`
(`p₀ = exp(-145)/64`), and `ClusterRotation.toric_rotation_threshold` for coherent `Z` rotations with
angles below `exp(-145)/256`.

*Correction: this result is not new.* A literature search made after the proof found Z. Han, Y. Zhao,
Y. Xu, Y. Wang and Z.-W. Liu, arXiv:2609.20537 (17 September 2026). Their Theorems 18 and 19 give a
threshold for minimum-weight decoding of coherent noise and of general local channels, for all codes
with sparse checks and distance at least of order `log n`, in diamond distance, with a bound
exponential in `d`. Apart from constants, this contains our result. What remains is a formal proof
and a different argument. The comparison with Theorem 1 of Tamiya and Koashi (arbitrary channels,
all stabilizer codes, any number of logical qubits, minimum-weight decoding, but polynomial growth
and `d / log² d`) is correct, but it does not measure novelty.

*Why the exponent is `d / log² d`, and how to get `d`.* Our clusters depend on the errors alone.
Then small clusters of all sizes, each at a distance proportional to its size from the others, can
together cover half of a connected set with `d` qubits although no cluster is large; the factor
log² excludes this. Counting connected sets of the check graph instead of trees does not help.
Han et al. use the components of errors *and correction* and sum over the syndromes outside a
component before they take norms. Then half of every component is faulty, and the exponent is `d`.

*Noisy syndrome extraction.* Y. Zhao, Z. Han and Z.-W. Liu, arXiv:2612.22323 (14 December 2026),
Theorem 1: general channels at all locations of the circuit, for codes with linear confinement
(single-shot decoding); the two-dimensional toric code does not have this property. Han et al. name
repeated measurements with decoding of the space-time history as a next step. A record of Z. He
(Zenodo 24909645, December 2026) announces this for toric memories with `T = d` rounds and
matching; only search excerpts were available to us, the site is blocked here. So a global decoder
for the noisy toric circuit is probably not new either. We found no result about *local* decoders
under coherent noise at the level of the circuit (Statement 20, `general_channel_memory`).

*Not proved.* Errors in the syndrome measurement (the next step), codes on expanding graphs, an
efficient decoder for general codes. Whether an exponent `d` holds for minimum-weight decoding is
open to us.

## Harrington's decoder and translation invariance (assessment, December 2026)

*The question.* Is there a translation-invariant cellular automaton with constant memory per site that keeps
quantum information in two dimensions, for the 2D toric code with noisy measurements? J. Harrington (thesis,
Caltech 2004) has a hierarchical decoder for the toric code. The thesis could not be reached from here; what we say
about it is from the two papers below.

**Result of the reading: the main question was answered in 2026, but not for the toric code.**

| | code | rule invariant in | classical part | memory per site | clock | start |
|---|---|---|---|---|---|---|
| Harrington 2004, as described in arXiv:2412.19803 and arXiv:2609.11457 | toric | no | noiseless | `O(log L)` or `poly(log L)` | common | |
| Balasubramanian, Davydova, Lake, arXiv:2412.19803 | toric | no; in 3D invariant in time only | no computation; reliable read-only program | program of `O(log L)` bits; constant in 3D | common | |
| Lake, arXiv:2510.08056 | toric | space and time | noiseless | `poly(log L)` | not needed | uniform |
| Selub, Bhardwaj, Lake, arXiv:2609.11457 | toric, surface | space and time | noiseless | `poly(log log L)` | common | uniform |
| the same | toric, surface | time only | noiseless | constant | common | |
| **Dünnweber, Styliaris, Trivedi, arXiv:2601.20818** | **concatenated** | **space and time** | **noisy** | **constant** | common; continuous time only as an outline | hierarchical |
| this library, `physical_invariant_memory` | toric | space and time | noiseless | `2 (log₂ L)²` bits | common | uniform |

**(i) Where Balasubramanian, Davydova and Lake use positions.** The gadget at a qubit in a time step (idle, split, merge, or error
correction) is given by a substitution that is applied `log₃ L` times in space and time. At the level `k` it needs the
position in cells of side `3^k`, and the step in the period of the level `k`. The gadgets are of a fixed finite number of types,
but the sequence of the types at a site has a period that is polynomial in `L`. So the site needs a program of `O(log L)` bits,
which must be reliable. In 3D the time is replaced by the third coordinate and the layers move. The rule is then
constant in time but still depends on the position. The authors list invariance in space and time as open.

*Does self-simulation remove it?* Yes for a concatenated code: in arXiv:2601.20818 every site stores its believed position in
a block of constant size, corrected by Toom's rule, and the block simulates one site of the same automaton. That paper
suggests, in one sentence, to use this structure for the automaton of arXiv:2412.19803, "thereby enabling fully
translation-invariant correction of the toric code in two dimensions". It does not prove this. The authors of
arXiv:2609.11457 also name noisy classical processing as the next step.

**(ii) Our tools.** They do not give a new route. `physical_invariant_memory` needs more memory than arXiv:2609.11457. The
sweeping machine and `ScaleEvents.lean` assume noiseless processors. If the state of a site is corrupted at a constant rate, the
levels do not survive: the level `k` uses about `4^k` sites for a time of about `2^k`, so it almost always contains a
corrupted site. One needs error rates that decrease with the level. This is what the self-simulation does, and it is not in the library.

**(iii) What is open.**

1. The toric code with a rule invariant in space and time, constant memory and noisy processors. Two groups have
   stated it as a next step. The proof would combine the two long papers above.
2. The same with noiseless processors and a uniform start. Known: `poly(log log L)`. If the start may depend on the position, the rule
   can be made invariant at once: store the type of the site as a constant number of bits at the start, if the number of
   types is finite. We did not check this for the layout of arXiv:2609.11457.
3. Self-organization: a noisy rule that builds its hierarchy from a uniform start. Open according to arXiv:2601.20818.
4. A lower bound on the memory for uniform starts. We have none. We do not expect a general one: for classical
   information P. Gács, "Reliable cellular automata with self-organization" (2001), has such a rule with a constant number of
   states. (From memory, not checked again.)

*Done in Lean:* `noisy_invariant_memory` and `noisy_polylog_memory` (`FTQCLean/FT/LocalDecoder/SweepingMachine/Circuit/NoisyProcessors.lean`), the small
theorem that is described next. The Pauli frame is kept by the noisy copies, too. The final readout of the majorities has no faults.

*The argument.* Noisy processors with `R` copies of each site: every copy computes its new state from the
majorities of the copies of the neighbours, and is wrong with probability `q`. The machine is exact unless half of the copies of some site
are wrong at some time, with probability at most `(4q)^(R/2)` for each site and time. So the machine of `physical_invariant_memory`
with `R = (log L)^c` works for times up to `exp(c' (log L)^c)`, invariant in space and time. This is a standard
argument. It is weaker than arXiv:2601.20818 in memory and in lifetime, but it is for the toric code.
A failing copy is a whole processor here, not a gate.

*Also found.* D. Ponarovsky, arXiv:2610.38847, says that it answers the question of A. Kubica and J. Preskill on sweep
rules in higher dimensions, with noiseless classical processing of constant depth. N. Drechsler, Y. Oreg and D. Aharonov,
arXiv:2610.05589, show that the 4D toric code with Toom's rule is an autonomous memory; the classical threshold is taken from Ahn's thesis. C. Pattison, J. Haah and J. Preskill have announced
a fault-tolerant computer with a constant number of control lines (cited as to appear in arXiv:2609.11457).

**Recommendation.** Do not choose this as the next large target. The old question is answered, what remains is a combination that
others have announced as their next step, and our tools have no advantage.

## Next targets: a ranked proposal (December 2026)

Nothing here is proved. Targets of other sessions are left out.

*Preskill, arXiv:1207.6131, Theorem 1 (`k`-body noise)* is not on the list. `isLocallyBounded_coverWeight` covers events that touch
at most `m` locations, with the rate `R^(1/m)`, `R` the total norm at a location. So for noise with one fixed `k` the qualitative
content is in the library. Not covered: all `k` at the same time without a largest one, with the rate `2 m α exp(∑ g_k/(2 k!))` that is linear in `α`
if the `k`-body strength is at most `f_k α^k`. With a largest `k` the library gives a rate too, but a weaker one. This is a refinement and not
a new target.

**1. A uniform interaction `λ ∑ d(a,b)^(-α) Z_a Z_b` between the data qubits.**

* *Origin.* Aharonov, Kitaev and Preskill, quant-ph/0510231, need `α > D` for all Hamiltonians. `power_law_no_memory`
  shows that `α > 2` is necessary for couplings chosen by an adversary, which use the ancillas in a product state. The physical
  case, all signs equal and only data qubits, is not decided by either. For dipoles, `α = 3` in `D = 2` is
  inside the theorem; `α = 2` and `1 < α < 2` (ions) are not.
* *New angle.* The code itself gives random signs. A product `g` of vertex operators does not change the encoded state, and `g U g`
  has the couplings `ε_a ε_b J_{ab}` with signs `ε` that depend on `g`. So the average over the stabilizer group is free, and no
  randomness of the couplings is needed. The field `h_a = ∑_b J_{ab} Z_b` has mean zero and the variance `∑_b J_{ab}²`, finite for `α > 1`. Its
  correlations decay as `r^(-2(α-1))`. This is the situation of `gaussian_memory` with `δ = α - 1`. So we expect that the
  toric code tolerates this noise for every `α > D/2`, on average and also for the given couplings.
* *First theorem.* One round of noise, then an ideal syndrome measurement and a global decoder.
* *Risk.* The errors are coherent, and the field and the flipped qubits are the same spins. A large deviation of the field gives an error on a whole ball of radius `r` with
  probability about `exp(-c r^(2α-2)/λ²)`, so the noise is not locally stochastic for `α < 2`. A multiscale argument for amplitudes is necessary. This is the
  difficulty of the mixed recursion that the session on the quantum dephasing bath studies. In noisy extraction the ancillas have a definite sign and give a
  static field; this needs echo pulses or a separate treatment.
* *Literature.* Two searches found no proof and no numerical study of a critical `α` for this noise. Found: nearest-neighbour coherent
  crosstalk (arXiv:2609.40279, 2503.04642) and bosonic baths (arXiv:2604.18968). Fowler and Martinis, arXiv:1401.2466, treat stochastic pairs.
* *Why it matters.* It would say that the condition `α > D` is too strict for natural crosstalk.

**2. Computation with anyons of nilpotent groups.**

* *Origin.* C. Mochon, quant-ph/0306063 (then at Caltech): solvable groups that are not nilpotent are universal by braiding,
  fusion and measurement; the nilpotent case is left open. It is still called open in arXiv:2611.18237 (search excerpt).
* *New angle.* A limited statement for groups of class 2, for example `D₄`: describe all operations with flux and charge measurements as operations in a
  fixed level of the Clifford hierarchy for the prime `p`, and decide if adaptive measurements leave this level.
* *Risk.* High. The answer may depend on which measurements and ancillas are allowed. Recent work gets non-Clifford gates from
  surface codes with an interface to a non-Abelian code (cited in arXiv:2609.11457), so the exact model must be fixed first. No tools for
  adaptive protocols with anyons are in the library, apart from `FluxToffoli.lean`.
* *Why it matters.* `D₄` is the non-Abelian order that has been prepared in experiments.

**3. Unknown bad qubits, fixed in time.**

* *Origin.* Statements 29 to 31 of `local_decoders.md`. The question is not from the Preskill era. The model behind it, unmodelled static
  noise below a threshold, is.
* *Open.* A threshold if a small fraction of the data qubits is bad for all time and the checks are good, with an unchanged circuit.
* *New angle.* The scales and the stability lemma of Statement 31. Missing: clusters of very many parts, by a polymer expansion in boxes.
* *Risk.* High, and long. A formal proof would need several thousand lines.
* *Why it matters.* It is the difference between a broken check, where the memory is lost in a time of order `log L`
  (`toric_memory_time`), and a broken data qubit.

*Recommendation:* 1, on paper first: the case of one round, with the exact formula for the probabilities of the syndromes.

## Proposed target: the sweep rule with measurement errors, in three and four dimensions

Status: for `d = 3` there is now a proof on paper, not refereed (Statement 34 of `local_decoders.md`). It also corrects the second step below: `SparseMemory` does not apply directly. The text here is the original proposal. The literature check was short; we read abstracts, introductions and the passages named here, not the full proofs.

**The question.** Vasmer, Browne and Kubica, arXiv:2004.07247, end their discussion with: "we would like to prove the existence of a non-zero error threshold when measurements are unreliable. [...] it seems
that the proof technique in Supplementary Note 1 breaks down for this case." Kubica and Preskill, arXiv:1809.10145, prove a threshold for the sweep rule applied without errors (Theorem 3), and have only
numbers for noisy syndromes. The question for four dimensions is older: Dennis, Kitaev, Landahl and Preskill, quant-ph/0110143, proposed local rules of Toom type, and Ahn (thesis, 2004) studied one.

**What is known in 2026.**

* Ponarovsky, arXiv:2610.38847v3 (preprint): a circuit threshold for the sweep rule on `(d, d')` toric codes with `d' ≥ 2` and `d - d' ≥ 2`, so for `d = 4`, with local stochastic Pauli noise, by a version of Toom's contours. It says
  that Ahn's proof has gaps and refers to a companion paper, which we did not find. The three-dimensional code has `d - d' = 1` and is not in the statement; for its loop syndrome alone the method probably applies.
* Drechsler, Oreg and Aharonov, arXiv:2610.05589: the four-dimensional code with Toom's rule as an autonomous memory. It imports the threshold from Ahn. So if there is a gap, it matters there.
* We found no treatment of coherent or long-range noise for these rules, and no machine-checked proof.

**The theorem to prove.** Qubits on the faces of the cubic lattice `(Z/L)^d`, `d ≥ 3`, syndrome on the edges, a fixed sweep rule with **no memory at all**, with errors of the qubits and of the measurements in every round. There is `p₀ > 0` such that for local
stochastic noise of rate `p < p₀` the logical class is wrong after `T` rounds with probability at most `T poly(L) (p/p₀)^(c L)`, or `exp(-c L^β)` if only the hierarchical argument works.

* `d = 3` answers the question of Vasmer, Browne and Kubica for the periodic cubic lattice (not for their lattice with boundaries).
* `d = 4` for both sectors gives a memory for the four-dimensional code, with an independent proof of what Ponarovsky claims and Ahn is cited for.
* Second step, where our methods add something: the failure as a statement about sets of faults, and then general channels (`ChannelMemory`) and correlated noise that is controlled only on sparse sets (`SparseMemory`).

**Steps.**

1. The rule. At a vertex with an odd number of marked positive edges, which happens only with measurement errors, it does a fixed local thing. The proof must allow this.
2. Without noise a set of loops in a simplex `{x_i ≤ a_i, ∑ x_i ≥ b}` stays in it, and `b` grows in every round.
3. With noise: every syndrome edge has a space-time explanation with a number of faults proportional to its size (Toom's contours, in the short form of Gács, arXiv:2105.05968).
4. While all connected parts of the syndrome are small, the homology class of the error does not change.

**Risks.** Step 3 is the main cost: the library has no proof of Toom's theorem. The novelty for `d = 4` is small if Ponarovsky's proof is correct. The answer for `d = 3` may appear soon as a corollary of it.

**Rejected in this search.**

* *Constant memory for the two-dimensional toric code with measurement errors* (Harrington): done with noiseless processors by Selub, Bhardwaj and Lake, arXiv:2609.11457, with constant memory if the rule may depend on the position and `poly(log log L)` if not.
* *Refute a threshold for the signal rule* (Paletta, arXiv:2603.02328) *or SCALA* (arXiv:2604.21866) with measurement errors. The authors claim only a pseudothreshold, or give evidence against a threshold themselves, and arXiv:2609.11457 also expects none.
  A proof would have to show that a complicated noisy automaton forgets, and we have no method.

## The four-dimensional toric code with a local rule: what is proved (December 2026)

Read for this: Section X of Dennis, Kitaev, Landahl and Preskill (quant-ph/0110143); Section 6 of Drechsler, Oreg and Aharonov (arXiv:2610.05589); Sections 3 to 6 of Ponarovsky (arXiv:2610.38847v3), the statements and most
proofs, but not as a full referee. **Ahn's thesis (2004) could not be read** (the server is blocked from here); what is said about it is second hand.

**1. Dennis, Kitaev, Landahl, Preskill (2002).** Their rule is *not* Toom's rule. On sets of plaquettes without common links: "If three or four of the plaquette's links are occupied by string, we always flip the plaquette. If zero or one link is occupied, we never flip it. And if two links are
occupied, we flip the plaquette with probability 1/2." On Toom's rule they say only: "following the ideas of Toom [41], it is possible to devise anisotropic deterministic procedures that also are guaranteed to remove all strings. These procedures, in fact, remove the strings more efficiently than our nondeterministic one, but are a little more difficult to analyze."

* With errors in every round they *argue* and do not prove: the rule is compared with a heat bath algorithm by "assigning to it an effective temperature", and the heat bath is ordered for `e^(-β) < 1/μ₄`, `μ₄ ≈ 6.77`, by counting loops. There is no theorem.
* We know no proof for this isotropic rule with errors, and our method does not apply: the rule has no direction in which a wall moves.

**2. Ahn (2004), as quoted in arXiv:2610.05589.** Definition 6.2 there: a plaquette is flipped if and only if both of its positively oriented boundary edges carry syndrome, all plaquettes at the same time. Proposition 6.4 there ("Ahn's encoded-step failure bound", Section 7.2.3 of the thesis): below a constant rate the probability of a logical failure in one round is at most `C exp(-c L)`.
The paper imports this and does not prove it. Ponarovsky writes "we discuss gaps in her proof in a companion paper". We did not find that paper, and do not know what the gaps are.

**3. Ponarovsky (preprint, version 3 of 3 December 2026; no response found).**

* *Rule* (Definition 4.6): a vertex flips a set of faces rooted at it whose boundary agrees with its marked positive edges, inside the span of these edges. For qubits on 2-faces: it pairs the marked positive edges. This is a sweep rule and not the rule of item 2, which can flip all six faces at a vertex.
* *Codes*: qubits on `d'`-cells of the `d`-torus, `d' ≥ 2`, `d - d' ≥ 2`; both sectors, by a transversal map to the dual code (Definition 4.9).
* *Noise* (Definitions 3.4 and 3.7): local stochastic faults in layers *between* the cycles, assumed to be Pauli errors, and "constant depth cycles that don't observe faults". Classical processing is perfect. Errors of the measurement records are not modelled separately. One can treat them as errors of the qubits after the round, since the rule is local and has no memory; we did not find this step in the text.
* *Theorem 6.3*: a simulation of any circuit with failure probability `poly · p^(Ω(n))`. With no gates it is a memory theorem for `d = 4`.
* *Completeness.* We found no error in Sections 4 to 6. Not proved there: the initialization with encoded states ("We neither prove nor describe that phase here"). The argument is of the same kind as Statement 34: excuses (Claim 4.28), disjoint histories (Claim 5.22), counting, and a class that cannot change while components are small (Corollary 5.11).

**So** the memory theorem for `d = 4` with a sweep rule is claimed, and we have no reason to doubt it. It does not cover the isotropic rule of 2002, and by its text not the rule of item 2, on which arXiv:2610.05589 depends.

**4. Does Statement 34 adapt?** Yes, for all rules of the following kind, in every dimension `d ≥ 3` with qubits on 2-faces:

> (R) a face is flipped only if both of its forward edges at its first corner are marked, and a vertex whose marked edges are all forward (their number is then even) loses all of them.

* The rule of item 2 satisfies (R): with `k` marked forward edges every edge is in `k - 1` flipped faces, which is odd for even `k`. The sweep rule and the rule of item 3 satisfy it too.
* Lemma 1 of Statement 34 uses only (R). The proof is the same with the functionals `-h, x_1, …, x_d`. Simulation for `d = 3, 4, 5` and three rules (`docs/research/scripts/sweep_boundaries/excuses_any_dimension.py`): no violation at 25071 points.
* For `d = 4` the dual of a 2-face is a 2-face, so the other sector is the same statement on the dual lattice.
* This would prove, with measurement errors in the model, what arXiv:2610.05589 takes from Ahn (their Corollary 6.6), whatever the gaps are.

*Changes in Lean.*

| Module | Change | Lines (new or changed) |
|---|---|---|
| `Explanation`, `Paths` | none | 0 |
| `Model`, `Excuses` | directions `Fin d`, faces for pairs, rule (R) | 350 |
| `Lift`, `Size`, `Window` | `Fin 3` to `Fin d` | 200 |
| `Probability` | counts as functions of `d` | 200 |
| `Filling` | one lemma that moves chains of any degree into a plane, instead of two | 350 |
| `LogicalClass`, `Threshold` | faces for pairs | 400 |
| second sector | the duality for `d = 4` | 150 |

About 1650 lines; with the usual factor 1.5 up to 2500. The three-dimensional theorem would become a special case, and the present modules could be replaced.

**Is it worth it?** The theorem for `d = 4` would not be new as a statement about some sweep rule. New would be: the rule that the literature attributes to Ahn, measurement errors in the model, and a checked proof of an input that one paper uses and another one calls incomplete.

### Specification for the formal proof (before the Lean code)

*Rules.* The lattice is `(Z/L)^d`, `d ≥ 3`, qubits on 2-faces, checks on edges. A face belongs to its first corner `v`; its forward edges are the two edges at `v`. In every round a rule decides from the record which faces are flipped. It is in the class if at every vertex `v` with an even number of marked edges

1. a face at `v` is flipped only if both of its forward edges are marked;
2. if only forward edges are marked at `v`, then after the flips of the faces at `v` no edge at `v` is marked.

At vertices with an odd number, which exist only because of measurement errors, the rule is arbitrary.

*Ahn's rule, as quoted.* **Ahn's thesis itself was not read.** Drechsler, Oreg and Aharonov, arXiv:2610.05589, Definition 6.2: "Fix the standard coordinate orientation of Λ. If a plaquette i lies in the coordinate plane spanned by (û_µ, û_ν), let e⁺_{i,µ} and e⁺_{i,ν} be its two positively oriented boundary edges.
For s ∈ Σ_X, define the X-sector Toom predicate by a_i^(X)(s) = s_{e⁺_{i,µ}} s_{e⁺_{i,ν}}. Equivalently, a_i^(X)(s) = 1 if and only if both positively oriented boundary edges of i carry syndrome. The Z-sector predicate a_i^(Z) is defined by the same construction on the dual lattice."

*Check.* Condition 1 is the definition. Condition 2: with marks `s_i` the edge `i` has after the flips `s_i + ∑_{j≠i} s_i s_j = s_i (1 + s_i + ∑_j s_j) = s_i (1 + s_i) = 0` modulo 2, as `∑_j s_j = 0`.

The text does not say which two of the four edges are "positively oriented". We take the two at the corner with the smallest coordinates. For the two at the opposite corner the same holds after reversing all coordinates.

*Not in the class:* the isotropic random rule of Dennis, Kitaev, Landahl and Preskill. The method needs walls that move in a fixed direction, so that rule is out of reach.

*Theorem to prove.* For every `d ≥ 3` there are explicit constants such that with jointly local stochastic new errors and measurement errors in `T` rounds, followed by `L` rounds without faults, the probability that the errors are not a boundary of 3-cells decreases exponentially with `L`. For `d = 4` the same for the dual sector (syndrome on 3-cells) and for both sectors together.

### Result: proved in Lean (December 2026)

Modules `FTQCLean/FT/LocalDecoder/SweepRule/HigherDimension/` (2230 lines), namespace `SweepRule.Dim`. The final theorems use only the axioms `propext`, `Classical.choice` and `Quot.sound`.

| Theorem | Statement |
|---|---|
| `isEroding_toomRule` | the rule of Definition 6.2 of arXiv:2610.05589 is in the class `IsEroding` (conditions 1 and 2 above) |
| `threshold` | every `d ≥ 1`, `L ≥ 8`, every sequence of rules of the class: the probability that the errors after `T` noisy and `L` clean rounds are not a boundary of 3-cells is at most `T L^d (p/p_d)^(⌊L/4⌋/c_d)`, for `p ≤ p_d` |
| `threshold_second` | the same for the dual sector for `d = 4`: syndrome on 3-cells, stabilizers are coboundaries of edges |
| `threshold_both` | `d = 4`, both sectors, one joint local stochastic distribution of all faults: at most twice this bound |
| `threshold_toomRule` | `threshold_both` for Toom's rule |

For `d ≤ 2` the statement `threshold` is true, but it is not about a quantum memory.

*What is not proved.*

* Nothing about the isotropic rule of Dennis, Kitaev, Landahl and Preskill.
* No circuit noise: the faults are errors of the qubits and of the measurement records, not of the gates of the syndrome extraction.
* The last `L` rounds are without faults, the usual idealization. There are no logical gates and no preparation of the state.
* The threshold `p_d` is explicit and extremely small.
* A `Y` error counts as two faults, one in each sector. Noise with `Y` errors of probability `q` satisfies the hypothesis with `p = √q`.
* We do not know whether the proof in Ahn's thesis is complete, since we have not read it. Our proof does not depend on it.
* The bound is for `T` rounds from the state without errors. Proposition 6.4 of arXiv:2610.05589 bounds the failure in one round, given that there was none before, and reads the class with a decoder instead of `L` rounds without faults. So it is not literally the theorem here. What that paper needs after it, a bound linear in the number of rounds, has the same form as ours.

The three-dimensional theorem `SweepRule.sweep_threshold` is kept: it allows all eight sweep directions, and `threshold` has only the direction `(1, …, 1)`.
