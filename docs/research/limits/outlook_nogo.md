# Open statements on the fundamental limits of fault tolerance

Survey of the "Outlook", "Discussion", "Open problems" and theorem statements of papers on
lower bounds for overhead, upper bounds for thresholds, Eastin–Knill, locality and noisy circuits.
The arXiv sources were searched for such passages; the papers were not all read in full. Quotes are
verbatim up to TeX markup. "Impact" and "provability" (by a short argument, in Lean, with this
library) are judgements: high / medium / low.

Notation: depolarizing noise of strength `q` replaces a qubit by `I/2` with probability `q`, and
`λ = 1 - q`.

## A. Thresholds: how much noise makes a circuit useless

| # | Statement | Source | Best known | Impact | Provability |
| --- | --- | --- | --- | --- | --- |
| A1 | Is the threshold for **arbitrary** `k`-qubit operations `1 - Θ(1/√k)`? "On one hand, his result is stronger than ours as it allows arbitrary `k`-qubit gates and not just mixtures of unitaries. […] Hence the two results are incomparable." And: `1 - Θ(1/√k)` "matches what is known for classical circuits, and therefore probably represents the correct asymptotic behavior." | Kempe, Regev, Unger, de Wolf, arXiv:0802.1464, Sec. 1 | arbitrary operations: `1 - 1/k` (Razborov, quant-ph/0310136, Thm. on `𝒢_k`); mixtures of unitaries and free one-qubit gates: `1 - √(2^{1/k} - 1)` (0802.1464, Thm. 1). Fawzi et al., 2202.00119, Sec. 1, still list the two as "not quite comparable" | high | **high; chosen** |
| A2 | Contraction coefficient of the depolarizing channel with quantum side information: `η̂_D(D_p) ≤ 1 - p` "based on the Doeblin upper bound. An improvement over this would also improve the upper bound in the above example." | arXiv:2608.27171, Sec. "Contraction of mutual information in networks" | `1 - p`; without side information `(1-p)²` | medium | high for a `χ²` divergence, medium for relative entropy |
| A3 | "it remains an open problem to conclusively show whether these three coefficients [conditional, complete, mutual information] are different or indeed the same." | arXiv:2608.27171, Sec. "Separations between the coefficients" | numerical separation from `(1-p)²` only | low | low (unbounded reference) |
| A4 | "A finer analysis of the Pauli coefficients might improve the bounds we achieve here" (35.7 % for `k = 2`, 29.3 % for CNOT). | arXiv:0802.1464, Sec. 1 | 35.7 %, 29.3 % | medium | medium |
| A5 | "We leave it as an interesting open question to determine the precise value" of the noise making a one-qubit gate useless next to perfect Clifford gates. | Buhrman et al., quant-ph/0604141 | 45.3 % for the best gate | medium | low |
| A6 | "Introducing such noise in a toy example suggests that the present approach can be optimised further to yield tighter bounds" for Clifford-based schemes. | Plenio, Virmani, 0810.4340, abstract | table in the paper | low | medium |
| A7 | "such full optimization is likely to be difficult, we leave it to another occasion": least noise making CNOT bi-entangling. | Virmani, Huelga, Plenio, quant-ph/0408076 | 67 % | low | medium |
| A8 | "finding the exact noise threshold for the propagation of classical information and entanglement in an infinite tree remains an open question." | Yadavalli, Marvian, 2306.14294, "Future Directions" | code-dependent bounds | medium | low |

## B. Space, time and space–time overhead

| # | Statement | Source | Best known | Impact | Provability |
| --- | --- | --- | --- | --- | --- |
| B1 | "what is the fundamental limit on the space overhead for quantum fault-tolerance as a function of the noise model? This question still remains open." | Fawzi, Müller-Hermes, Shayeghi, 2202.00119, Sec. 1 | `max(n / Q(N), α_N log T)`, Thm. 2 | high | low |
| B2 | Value of `α_N`, i.e. of the lifetime of `n` noisy qubits: "`T ≥ (2/p)^{2n}`" suffices to lose a qubit, with an unspecified constant `p(N)`. | 2202.00119, Thm. 1 | not optimized | medium | high for depolarizing noise (corollary of A1) |
| B3 | "Can we improve FTQC overhead lower bounds? […] We conjecture that our result in Thm. 1.1 is optimal up to sub-polylog factors." | Nguyen, Pattison, 2411.03632, "Outlook" | space `Ω(1)`; no quantum time lower bound | high | low |
| B4 | "the optimal exponent, which we conjecture is 1 as in the classical case". | 2411.03632, Sec. 1 | constant space, `log^{1+o(1)}` time | high | low |
| B5 | "can one actually propose an error correction scheme that is local, yet achieves `m/k ∼ √f` […], or can our bound be tightened?" | Baspin, Fawzi, Shayeghi, 2302.04317, "Open questions" | lower `√f`, local codes `f²` | high | low |
| B6 | "Can one find an intuitive explanation for this difference?" (`k√d = O(n)` against `k d² = O(n)`). | 2302.04317, "Open questions" | – | low | low |
| B7 | "It is not clear if there is a cleverer approach which allows exponentially long computations in one dimension with non-unital noise." | Ben-Or, Gottesman, Hassidim, 1301.1995 | – | medium | low |
| B8 | "Can noisy quantum circuits be made noise resistance with only a constant blow-up in depth?" (no fresh qubits). | Aharonov et al., quant-ph/9611028, "Open Question" | between QNC¹ and quasi-polynomial | high | low |
| B9 | "it would be interesting to study the maximal storage times of quantum memories" with superactivated zero-error capacity. | 2202.00119, Sec. 1 | – | low | medium |
| B10 | "Tightening of the converse bounds for an error correction framework with more modest error correction capabilities is left for future work." | 2410.04156 | coherent-information bound | low | medium |
| B11 | "we would like to combine our approach with techniques developed in [Razborov, Kempe et al., Fawzi et al.] for tightening the bound". | Uthirakalyani, Nayak, Chatterjee, 2211.00697, Sec. 6 | `g / I_c(N^{⊗g})` | medium | medium |
| B12 | "It would be an interesting open question whether a polylogarithmic time overhead or even a sub-polylogarithmic time overhead is achievable within the constant space overhead". | Yamasaki, Koashi, 2207.08826 | answered by 2411.03632 up to `o(1)` | – | – |
| B13 | "We leave open the question whether such 'uniform' threshold theorems also hold for the classical and quantum capacity". | Christandl, Müller-Hermes, 2009.07161, Sec. 6 | cq-channels | medium | low |

## C. Locality and syndrome extraction

| # | Statement | Source | Best known | Impact | Provability |
| --- | --- | --- | --- | --- | --- |
| C1 | Graph conjecture: a graph with separation profile `s_G(r) ≤ β r^c` has a partition `A ⊔ B ⊔ C` with `A`, `B` `d`-correctable and `|C| ≤ α n / d^{2(1-c)/c}`; it implies `k = O(n / d^{2(1-c)/c})`. | Baspin, Guruswami, Krishna, Li, 2307.03283, Conj. `graph` | weaker exponent, Thm. 1 | high | medium; a refutation needs a clever graph |
| C2 | "We conjecture that the `log(n)` factors in the length of the edges is suboptimal." | Baspin, Krishna, 2109.10982 | removed by Dai, Li, 2409.15203 | – | – |
| C3 | "Can we prove a stronger bound for qLDPC codes?" (interaction length beyond Bravyi–Poulin–Terhal). | 2409.15203, "future directions" | `max((k d²/n)^{1/4}, d/√n)` | medium | medium |
| C4 | "can we prove stronger limitations of locality for codes in the stacked architecture?" | 2409.15203 | – | medium | medium |
| C5 | "We leave the case of unitary circuits with unconstrained classical communication open." | Delfosse, Beverland, Tremblay, 2109.14599 | Clifford circuits, no free communication | medium | medium |
| C6 | "Whether the Bravyi–Terhal bound is tight for `D ≥ 3` remains open." | Pastawski, Yoshida, 1408.1720 | since settled for stabilizer codes up to logarithms | – | – |
| C7 | "Can we distinguish sufficient and insufficient connectivity through another graph metric?" | Baspin, Krishna, 2106.00765 | separator bounds | low | low |

## D. Gates: Eastin–Knill, transversality, non-Clifford resources

| # | Statement | Source | Best known | Impact | Provability |
| --- | --- | --- | --- | --- | --- |
| D1 | "It remains open whether the lower bound can be strengthened or the constructions can be improved" (`U(d_L)`-covariant codes). | Faist et al., 1902.07714 | `ε ≳ 1/n` | medium | medium |
| D2 | "it is not known, whether the HKS condition, which was shown to be sufficient for the non-existence of perfect covariant QEC codes, is also necessary." | Zhou, Liu, Jiang, 2005.11918, "outlook" | – | medium | medium |
| D3 | "extend our results to provide constraints on transversal implementations of non-universal gatesets". | 2505.00427, "Outlook" | – | medium | medium |
| D4 | "challenging open problem to find efficient methods to compute (or approximate) the disjointness for an arbitrary stabilizer code." | Jochym-O'Connor, Kubica, Yoder, 1710.07256 | – | medium | low; exact computation is NP-complete (arXiv:2108.04738), approximation open |
| D5 | "find subsystem codes with growing distance which achieve the bound" on the level of the Clifford hierarchy. | 1408.1720 | – | low | low |
| D6 | "It would be interesting to extend the unavoidably lossy resource inter-conversion results to the inexact setting" (qubits). | Beverland et al., 1904.01124 | exact conversion | medium | low |
| D7 | "It would be interesting to further explore both the possible limitations as well as good code constructions for QEC with discrete symmetries". | 2111.06360 | – | low | medium |

## E. Noisy circuits without fault tolerance

| # | Statement | Source | Best known | Impact | Provability |
| --- | --- | --- | --- | --- | --- |
| E1 | "it is still generally elusive to rigorously show the exponential contraction of the relative entropy for non-unital channels." | Takagi, Tajima, Gu, 2208.09178 | progress in the contraction literature | medium | medium |
| E2 | "It seems plausible that the previous assumption on the depth `L ≥ Ω(n)` is an artifact of our proof technique". | Mele et al., 2403.13927 | `L ≥ Ω(n)` | medium | low |
| E3 | "it remains unclear whether" circuits with non-unital dissipation "can be efficiently learned"; "whether it is possible to construct circuits with higher tolerance to nonunital noise". | 2411.04819 | low concatenated threshold | medium | low |
| E4 | "is it possible to devise analogous classical algorithms for continuous-time dynamics instead of quantum circuits?" | Schuster et al., 2407.12768, "Outlook" | – | low | low |
| E5 | "it is not known whether the opposite directions might also hold" (less noisy ⇒ completely less noisy ⇒ degradable). | Hirche, Rouzé, França, 2011.05949 | – | medium | medium, by a counterexample |
| E6 | "The optimal vertex ratio `r_t` as `t` increases tends to `r_t = 2`" (fault-tolerant cat states). | 2603.05391, conjecture | small `t` | low | medium |
| E7 | "We conjecture that the unmasked distance is tight in the absence of measurement errors." | Fu, Gottesman, 2403.04163 | – | medium | medium |

## Ranking

1. **A1.** Two theorems published in 2004 and 2008 are incomparable: one has the general gates, the
   other has the right power of `k`. The Hilbert–Schmidt distance used for the second is not
   monotone under non-unital operations. A `χ²` divergence is monotone under every channel and still
   contracts quadratically in `λ`.
2. **A2, B2.** Consequences of the same one-qubit inequality.
3. **C1.** The strongest purely combinatorial conjecture of the list.
4. **E5.** Finite-dimensional search for a counterexample.

### Result on A1 (proved in Lean)

`FTQCLean/FT/Limits/`, axioms `propext`, `Classical.choice`, `Quot.sound` only.

* `ArbitraryGates.critical_noise`: circuits of arbitrary quantum operations of fan-in `k` forget
  their input if `1 - q ≤ 1/√(3k)`, and some do not if `1 - q ≥ 4/√k`. So the critical noise is
  `1 - Θ(1/√k)`. The second half is von Neumann's majority tree and is not new.
* `ArbitraryGates.forgetsInput_two`: `q ≥ 0.3925` for arbitrary two-qubit operations (Razborov: `0.5`;
  Kempe et al.: `0.357` for mixtures of unitaries only).
* `ArbitraryGates.abs_sub_le_of_gates`: the quantitative bound `√(|S| r^t)`, with a noise strength for
  every qubit and time.
* `ArbitraryGates.abs_sub_le_memory_exp`: an explicit rate in B2 for depolarizing noise.
* `ArbitraryGates.ChiBound.depolSite`: the coefficient `3λ²/(1+2λ)` with arbitrary quantum side
  information, for one `χ²` divergence (A2). Nothing is proved for the relative entropy.

Novelty search: arXiv listings, a web search, the Delphi index and the sources of 0802.1464,
2202.00119, 2211.00697, 2306.14294, 2011.05949 and 2608.27171. No bound better than `1 - 1/k` for
arbitrary gates was found. F. Unger's thesis (Amsterdam, 2008) could not be opened from here and
should be checked by hand.

### Conjecture suggested by numerics (A2, not proved)

The contraction coefficient of the relative entropy with quantum side information for the qubit
depolarizing channel is `2λ²/(1+λ)`. A local search over pairs of states
(`relative_entropy_ratio.py`, 40 s per case) found the best ratios

| side system | `λ` | best ratio found | `2λ²/(1+λ)` |
| --- | --- | --- | --- |
| dimension 1 | 0.5 | 0.2500 | (without side information: `λ²` = 0.25) |
| dimension 2 | 0.5 | 0.3333 | 0.3333 |
| dimension 2 | 0.25 | 0.1000 | 0.1000 |
| dimension 3 | 0.5 | 0.3328 | 0.3333 |

The value is approached by two Bell states mixed with nearly equal weights, a commuting family, so
it is a lower bound for every `f`-divergence with a `χ²` expansion (computed by hand, not in Lean).
The search is not an upper bound. If the conjecture holds, the threshold bound for arbitrary
two-qubit operations improves from `0.3925` to `0.3597`, and `1/√(3k)` to `1/√(2k)`.

### Limit of the method (proved in Lean)

`ArbitraryGates.two_mul_sq_div_le_of_noise_step` (`ChiSquareLimit.lean`): in the noise step for the
`χ²` divergence, no coefficient below `2λ²/(1+λ)` is possible. So this argument with this divergence
cannot give a bound below `0.3596` for two-qubit operations.

### Attempt on the relative entropy (A2): not settled

The three-conjugates argument carries over to the Bogoliubov–Kubo–Mori metric for the part `Y` of
a test with `twirl Y = 0`, by Lieb concavity: `q_M(Y) ≤ 3 q_{PM}(Y)`. The gap is the other part `V`.
For the metric used in Lean `Tr V² M` depends only on the reduced state. For the
Bogoliubov–Kubo–Mori metric it does not, and the leftover term `(λ - η)(q_M(V) - q_{M_R}(V))` has
the wrong sign. The bound `3λ²/(1+2λ)` is therefore not proved for the relative entropy, and neither
is `2λ²/(1+λ)`.

### Attempt on C1 (graph conjecture of 2307.03283): not settled

Paper analysis only; nothing here is proved in Lean and no numerical search was run. The constant
`α` is free, so small graphs neither confirm nor refute the conjecture.

* Families that do not refute it. (i) Subdivisions of arbitrary graphs, including expanders: take
  the stars around the vertices as `A` and the middles of the subdivided edges as `B`; then `C = ∅`.
  (ii) Complexes of `D`-dimensional grid sheets of side `ℓ` glued along their boundaries, with as
  many sheets as the separation profile allows: heuristically `|C|` is `ℓ^{D-2}` per sheet, which is
  exactly the conjectured `n / d^{2(1-c)/c}` for every `D ≥ 2`. If the conjecture is true, its
  exponent looks optimal for many graphs, not only for grids.
* Remaining candidate. A `D`-dimensional grid with `c = 1 - 1/D`, times a tripod of constant size with
  diagonal edges, whose three sides end in large regions with staggered boundaries. The colourings
  that were tried cost `d^c` vertices of `C` for every `d` boundary vertices. That is the exponent of
  the theorem proved in 2307.03283, larger than the conjectured one.
* What is missing. A lower bound on `|C|` needs a `d`-correctable family of sets that contains no two
  sets covering the graph up to `C`. The families that come from first cohomology classes violate
  the expansion rule, and those that come from codes only give `|C| ≥ k`.

### Weight-4 codes, conjecture of arXiv:2601.19848 (Wei, Han, He, Li, Liu): not settled

Statement: every `[[n,k,d;4]]` stabilizer code with `k ≥ 1` has `d = O(√n)` (Section "Distance
limitations at low weight"). Prior partial result: Wang et al., arXiv:2601.15446, prove `kd² = O(n)`
for CSS codes in which every qubit is in exactly two `X` and two `Z` checks (they are generalized
surface codes). No proof of the general case was found (arXiv search, web search).

Proved in Lean (`FTQCLean/FT/Limits/CodeBounds/LevelBound.lean`, standard axioms only):
* `StabCode.exists_level_card_ge`: for a code encoding a qubit, every function that changes by at
  most `1` across each generator has a level set of at least `d` qubits.
* `StabCode.sq_le_of_level_growth`: if the level sets grow by at most `C` per step, `d² ≤ 2Cn + C²`.
These are general lemmas of the Bravyi–Terhal kind. The conjecture would follow from linear growth of
spheres in the connectivity graph of a reduced weight-4 code, which is not proved.

Paper analysis of the CSS case in which every qubit is in exactly two `X` checks (the `X` checks
are the vertices of a graph of degree at most `4`, the `Z` checks are cycles of length at most `4`),
not formalized and not checked by computer:
* An edge in exactly one face can be collapsed together with that face; the distances change by a
  bounded factor.
* After all collapses, every edge is in at least two faces. The link of a vertex is then a graph on at
  most four vertices of minimum degree at least `2`. Without triangles or bigons in the link
  (non-positive curvature) the only possibility is the `4`-cycle, so the complex is a surface and the
  result of Wang et al. applies. Links with triangles or bigons are positively curved and still have
  to be handled.
* This suggests that, in this case, unbounded `Z`-degree brings no branching. The general CSS case
  needs the reductions of the coordinating session (merging qubits joined by weight-2 `X`
  stabilizers, which bounds the degrees) and a curvature argument that is not written.

### Weight-4 codes, graph case (proved in Lean, with stated hypotheses)

`WeightFour.sq_le_of_graph` (`FTQCLean/FT/Limits/CodeBounds/WeightFourGraph.lean`, standard axioms only). Assume the
qubits are the edges of a connected multigraph of degree at most `4`, every edge is linked at each of
its ends to two other edges (consecutive on a closed walk of length at most `4`), and every generator
acts on the edges at one vertex or on a closed walk of length at most `4`. Then a code encoding a
qubit has `d² ≤ 128 n + 384`. The argument was proposed by the coordinating session: a breadth-first
search in which single-parent vertices have at most one single-parent child, so spheres grow by at most
`4` per step. In the formal proof the link of the parent edge is used.

Not covered: edges linked to fewer than two others (the merging reduction), qubits in one or in three
or more `X` checks, `Z` generators that are two disjoint `2`-cycles, disconnected graphs.

### Gaps found in the proposed extensions (paper check only)

* Merging an edge `e` with link degree `≤ 1` (partner `f`) needs `e` and `f` to be each other's only
  partner: a `Z` check containing `f` but not `e` anticommutes with `X_e X_f`. One-sided cases are
  open and may break linear growth.
* The class of Wang et al. contains degree-2 vertices, whose edges have one partner each, so it is
  covered only after the symmetric merge.
* Half-edges with `Z` checks that are open paths between boundary half-edges (rough boundaries) break
  the key step; planar geometry, not the combinatorics, bounds their effect.

### Degree-2 vertices; search for one-sided configurations

`WeightFour.sq_le_of_graph` now needs the link condition only at vertices with at least three edges.
A vertex of degree two has at most one child edge, and none if it has two parent edges. So degree-2
vertices (`X` checks of weight two) need no merging.

Computer search (`weight4_graph_search.py`, 4 runs of 60 s): about 550,000 random multigraphs with
5–11 vertices, 6–22 edges and degree at most 4. The `Z` checks were a random subset (each kept with
probability 1, 0.7 or 0.5) of the closed walks of length at most 4 with distinct edges, and `k` and `d`
were computed exactly by enumeration (weights up to 8). The best code found had `d = 3`
(`d²/n ≤ 0.9`, an `[[10,1,3]]` code); no code with `d ≥ 4` turned up in this range. This is far too
small to say anything about asymptotics and is neither evidence for nor against the conjecture.

### The class of Wang et al. (proved in Lean, with extra hypotheses)

`WeightFour.sq_le_of_css_twoX_twoZ` (`FTQCLean/FT/Limits/CodeBounds/WeightFourSurface.lean`, standard axioms
only). For a CSS code with `X` and `Z` checks of weight at most `4`, every qubit in exactly two `X`
and two `Z` checks, and `k ≥ 1`: `d² ≤ 128 n + 384`. Four extra hypotheses are stated explicitly: a
`Z` check meets an `X` check in at most two qubits; no pinched vertices of degree at least `3`; no
`Z` check made of two disjoint `2`-cycles; the `X` checks are connected. The even overlaps of the
checks are derived from commutation. Wang et al. prove the stronger `k d² = O(n)` for their whole
class; this result bounds `d` only, but by an independent argument with an explicit constant, and it
is the special case of a theorem that also allows `Z` checks of any degree subject to the link condition.

### One-sided vertices: the growth method cannot work

Take a 3-regular graph `G` and the product complex `G × {0,1}`. Its qubits are the edges `e × 0`,
`e × 1` and `v × I`, its `X` checks the vertex stars (weight 4), and its `Z` checks the squares
`e × I` (weight 4). At every vertex the vertical edge is linked to three edges and each horizontal
edge to one, so every vertex is one-sided. The spheres grow exponentially. The code still has small
distance: `{e × 0, e × 1}` meets every square evenly and is not a cut when `G` has no bridge, so
`d_X = 2`. Exact computation: `K₄ × I` `[[16,3]]`, `K₃,₃ × I` `[[24,4]]` and Petersen `× I` `[[40,6]]`
all have `d_X = 2` and `d_Z` equal to the girth of `G`. So one-sided configurations are compatible
with exponential growth, and a proof of the conjecture there must exhibit small logical operators
near the branching instead of bounding the growth of spheres. Not attempted further.

### The local lemma fails; weight-4 thread closed

Tested statement: if an edge at a vertex of degree at least 3 has exactly one link partner, some
`X` operator of weight at most 2 commutes with all `Z` checks (a qubit in no `Z` check, or two qubits
in exactly the same `Z` checks). Search (`weight4_onesided_search.py`, 4 runs of 55 s): about
1.74 million random multigraphs with 4–10 vertices, 5–20 edges and degree at most 4. The `Z` checks
were random subsets of the cycles of length 2–4 that pass each vertex once. About 1.4 million had a
one-sided edge, and about 17,400 of those had no such weight-2 operator, so the statement is false.
Every counterexample that encoded a qubit had `d = 2` (`d_X ≤ 3`, `d_Z = 2`); the sizes are too small
to suggest a replacement.

Summary of the weight-4 thread. Proved in Lean, standard axioms only:
`StabCode.sq_le_of_level_growth` (growth lemma); `WeightFour.sq_le_of_graph` (codes on a
multigraph with the link condition at vertices of degree at least 3); `WeightFour.sq_le_of_css_twoX_twoZ`
(the class of Wang et al. with four stated extra hypotheses), all with `d² ≤ 128 n + 384`. Open:
one-sided vertices, where `G × I` shows that sphere growth can be exponential (yet `d_X = 2`), so a
different argument is needed; qubits in three or more `X` checks; non-CSS codes. A Lean
certificate of `d_X = 2` for `K₄ × I` was not made: it needs a proof that a weight-2 operator lies
outside the span of the stabilizer generators of a 16-qubit code.

### D2: the HKS condition is not necessary (proved in Lean)

Question (Zhou, Liu, Jiang, arXiv:2005.11918, Conclusion): is the HKS condition `H_S ∈ span{K_iᴴ K_j}`,
sufficient for the non-existence of perfect covariant codes, also necessary? Direction tested: does
`H_S ∉ span{K_iᴴ K_j}` imply that a perfect covariant code exists? No. For one qubit with dephasing
`ρ ↦ (1 - p) ρ + p ZρZ` and `H = Z + X`, the HKS condition fails, yet no perfectly correctable
isometric code with any noiseless ancilla is covariant for a non-scalar logical Hamiltonian
(`CovariantHKS.no_perfect_covariant_code`, `CovariantHKS.hS_notMem_krausSpan`,
`FTQCLean/FT/Limits/CodeBounds/CovariantHKS.lean`, standard axioms only). Reason: `Z = H/2 + (Z - X)/2` with
`Z - X` anticommuting with `H`, so every eigenvector of `H` has `⟨Z⟩ = λ/2`, which differs between
eigenvalues and breaks the Knill–Laflamme condition. On paper the same holds for `n` independent
copies with `H = ∑ (Zᵢ + Xᵢ)`. The follow-ups arXiv:2111.06355 and arXiv:2111.06360 only remark that
codes exist in some examples where HKS fails. Novelty check: those two papers, a quick web search and
an arXiv search. The counterexample is elementary, so the question may have been meant in a narrower
sense (for example for particular Hamiltonian–noise classes); a sharper characterization (a compressed
operator of the Kraus span separating eigenspaces) is suggested by the proof but not formalized.

### Limits of A1

For the transmission of *quantum* information Fawzi, Müller-Hermes and Shayeghi (2202.00119)
already exclude `q > 1/3` for all fan-ins, even with free classical computation. A1 concerns the
stronger conclusion of Razborov and of Kempe et al., that the output forgets its input altogether,
classical information included. That conclusion needs noise on classical information too.

### D2 follow-up: a criterion, and the n-qubit case

`FTQCLean/FT/Limits/CodeBounds/CovariantCriterion.lean`, `CovariantHKS.hasPerfectCovariantCode_iff`: for one
finite-dimensional system `S` with Hamiltonian `H`, Kraus operators `K_a`, and a noiseless ancilla
of any finite dimension, a perfectly correctable covariant code (logical Hamiltonian not a multiple
of the identity) exists **iff** there are states `ρ`, `σ` supported in eigenspaces of `H` with
different eigenvalues such that `Tr(K_aᴴ K_b ρ) = Tr(K_aᴴ K_b σ)` for all `a, b`. The construction
for (⇐) purifies `ρ` and `σ` into orthogonal parts of the ancilla `S ⊕ S` and encodes a qubit with
`H_L = diag(l, m)`. The HKS theorem is recovered (`not_hasPerfectCovariantCode_of_mem_span`).

`FTQCLean/FT/Limits/CodeBounds/CovariantNCopy.lean`, `CovariantHKS.NCopy.no_perfect_covariant_code_nCopy`: for
`n` qubits with independent dephasing (`0 < p < 1`) and `H = ∑ᵢ (Zᵢ + Xᵢ)`, no perfect covariant
code exists, by the criterion: `∑ᵢ Zᵢ` is in the Kraus span and has expectation `l / 2` in every
state of the eigenspace of eigenvalue `l`. That the HKS condition fails for this family is argued
on paper (the Kraus span contains no `X` component), not formalized for `n > 1`.

Not done: the criterion when the ancilla is also noisy, or for approximate correction; whether the
criterion can be checked efficiently (it is a feasibility question over pairs of eigenspaces, a
semidefinite program for each pair).

Comparison with metrology. The (⇐) construction is the two-state construction of Zhou, Zhang,
Preskill and Jiang (*Achieving the Heisenberg limit in quantum metrology using quantum error
correction*, Nat. Commun. 9, 78 (2018), arXiv:1706.02445): there, when `H` is outside the Lindblad
span, two states `ρ₀`, `ρ₁` with equal expectations on the span and different expectations of `H`
are purified onto orthogonal ancilla subspaces to give a correctable code that keeps a signal. Here
the two states must in addition be supported in eigenspaces of `H`, which is what exact covariance
needs; a difference of expectations of `H` alone is not enough. (This comparison is from memory of
that paper, not rechecked against its text.)

### E7 status (Fu–Gottesman, arXiv:2403.04163)

The conjecture is one unnumbered sentence in Section 2: "We conjecture that the unmasked distance is
tight in the absence of measurement errors." In that paper all Pauli errors occur in round 0 and
measurements are perfect (Section 4.1); "fault distance" is not defined there.

The authors' later paper with Chakraborty (*Subsystem Spacetime Code*, arXiv:2610.40357, v1) does
not mention the conjecture, but bears on it. Its error model counts a measurement error as a
weight-2 Pauli pair `P(t) P(t+1)` across the measurement (Def. 4.2), so it is a model with data
errors at any time and no separate measurement faults. In it:

* Section 7.1 (planar Floquet code): every ISG has unmasked distance `d_U = 5`, but the spacetime
  distance is `2`.
* Appendix B (random 12-qubit code): `d_U = 4` for every ISG, while `Y₁(0) Y₁(2) Z₁(12)` is a
  weight-3 undetectable logical spacetime error made of data errors only.

So if "absence of measurement errors" allows data errors at intermediate times, the conjecture fails,
by the authors' own examples (as reported there; not reproduced here). If it means the round-0
model of 2403.04163, these examples do not apply; that reading was not pursued, since it would need
the destabilizer-optimization in Def. 22 pinned down first. Per the coordinator's instruction, work
moved to E5.

### C3: interaction length for qLDPC codes (Dai–Li 2409.15203, Sec. 1.5 item 5)

Status of the literature: the count `Ω(max(k, d))` of long interactions is known and is optimal for
qLDPC codes (Dai–Li Thm 1.2, 1.3). Open is whether the length `ℓ* = max(d/√n, (kd²/n)^{1/4})` can be
increased for qLDPC codes. Their length-optimal code (Thm 1.4) is not LDPC. The D-dimensional
follow-up (arXiv:2503.22651) uses subsystem wire codes or concatenation, with no LDPC claim for
stabilizer codes. I found no later work.

Partial answer, `FTQCLean/FT/Limits/CodeBounds/CopiesLocality.lean`: for linear rate the answer is no. `t`
copies of an `[[m, k₀, d₀]]` code, each in its own `s × s` square (`s² ≥ m`), form an
`[[t m, t k₀, ≥ d₀]]` code with the same generator weights and degrees and all interactions of
`ℓ^∞` length `< s` (`StabCode.Copies.exists_copies_placed`, `exists_inSquare`). With good qLDPC
codes (cited, not formalized), `k d²/n ≥ c³ m²` (`le_kd2_div`), so `ℓ* ≥ c^{3/4} √m`, matching the
construction up to a constant. Any qLDPC improvement must be for `k = o(n)`. Grid-placed
hypergraph products cannot settle the sublinear case (their distance is at most `√n`).

C3 continued: squashing higher-dimensional codes. Put a `D`-dimensional local LDPC stabilizer code on
`L^D` sites into the plane by keeping two coordinates as an `L × L` grid of cells and packing the
other `L^{D-2}` coordinates of each cell into a square of side `L^{(D-2)/2}`. Every interaction then
has length `O(L^{(D-2)/2})`. With the optimal codes of Lin–Wills–Hsieh (arXiv:2309.16104 v2,
Thm 1.2, `D ≥ 3`, `k = Ω(n^{(D-2)/D})`, `d = Ω(n^{(D-1)/D})`; also Li–Lin–Hsieh 2408.01769 and the
3D layer codes), this gives `n = L^D`, `k ≍ L^{D-2}`, `d ≍ L^{D-1}`, and
`d/√n = (kd²/n)^{1/4} = L^{(D-2)/2}`: all interactions have length `O(ℓ*)`. Copies of these
extend this to `d² ≤ k n`, on the rates `k/n ≍ d^{-2/(D-1)}`. So the Dai–Li length is tight for
qLDPC codes on the line `d² = k n` and below it, at those rates (paper argument; not formalized).
I found no statement of this squashing in the parts of these papers that were read.

What remains open is exactly `d² > k n`, where `ℓ* = d/√n`, e.g. `k = O(1)` with `√n ≪ d`.
Squashing a `D`-dimensional code with `k = O(1)` would need such codes with `d ≍ L^{D-1}`. The
known constructions take linear-rate inputs; for `k = 1` in 3D the cited best is Michnicki's welded
code, `d = Θ(L^{4/3}) = n^{4/9}`, below `√n` after squashing. Neither a construction nor a stronger
lower bound for this window is known to me.

### Status checks: C5, D1, C1 (late 2026)

* **C5** (Delfosse–Beverland–Tremblay 2109.14599, Sec. 3.4: general unitary gates together with
  unconstrained classical communication). Baspin, Fawzi and Shayeghi (2302.04317, Thm 3 / Thm 24)
  allow arbitrary local operations and free classical computation (separable operations), but prove
  a different depth bound, `Ω(k √d / m)`. That bound does not imply the `Ω(n/√N)` form for
  local-expander codes, so in that form the case stays open. A Lean proof would need a semantics of
  adaptive circuits with measurements and general gates; not attempted.
* **D1** (Faist et al. 1902.07714, Sec. VII.1). The `n`-scaling gap for `U(d_L)`/`SU(d)` (bound
  `1/n`, W-state code `1/√n`) is closed by random symmetric codes (Kong–Liu 2112.01498;
  Li et al. 2309.16556) and explicit codes for few erasures (2607.07607), according to their
  abstracts. The dependence on `d_L` of the required local dimension (Eq. 52b vs Eq. 54, unknown
  constant `C₂`) appears open; it is a representation-theory question, with no short Lean route.
* **C1** (Baspin–Guruswami–Krishna–Li 2307.03283, Conjecture 4.1). "d-correctable" is purely
  graph-theoretic (Def. 2.5, 2.6). A code whose connectivity graph has `s_G(r) ≤ β r^c` and
  `k d^{2(1-c)/c} ≫ n` would refute it. Two candidates fail:
  * Subdivided expanders with `k ≍ N`, `d ≍ N` would violate the proven Thm 1.1
    `k d^{(1-c²)/c} = O(n)`, so no such code exists.
  * Planar hyperbolic discs with holes give `k d² = o(n)`.

  A possible proof route for planar graphs: an `r`-division with `r ≍ ε² d²`. Region interiors are
  correctable by Lemma 3.5 and pairwise disconnected. The open point is whether the boundary minus
  `O(n/r)` "corner" vertices splits into pairwise disconnected pieces of size `< d`. This is the
  step that the grid geometry gives for free in the Bravyi–Poulin–Terhal argument. No result yet.

### C1, planar case: the r-division route (not completed)

Literature: `k d² = O(n)` for codes with planar (or `c = 1/2`) connectivity graphs is not proved. The
known results are `k d = O(n)` (Baspin–Krishna 2106.00765, Cor. 24; their Sec. 3.2: "we cannot
rederive the Bravyi-Poulin-Terhal bound") and `k d^{3/2} = O(n)` (2307.03283, Thm 1.1). Keyword
searches of arXiv found nothing later.

The route, for a planar graph `G` of maximum degree `Δ`:

* Take an `r`-division with `r = ε² d²`. Region interiors have size `≤ r` and outer boundary
  `O(√r) ≤ d/4`, so they are d-correctable (2307.03283, Lemma 3.5). Interiors of different regions
  are not adjacent, so their union `A` is d-correctable (Union Lemma).
* The boundary vertices number `O(n/√r)`. The BPT-type step would need a set `C` of `O(n/r)`
  boundary vertices whose removal splits the rest into pairwise non-adjacent d-correctable pieces.

Where it fails:

* The natural pieces, vertices in exactly the regions `R, R'`, are not pairwise non-adjacent. An
  interior edge of a region `R` (a chord) can join a vertex of the piece `{R, R'}` to a vertex of
  the piece `{R, R''}` without passing through a vertex of three regions. An `r`-division does not
  bound the number of such chords below `O(n/√r)`.
* Breaking the boundary graph into pieces of size `< d` with planar separators costs
  `O((n/√r)/√d)` vertices. With `r ≍ d²` this is `n/d^{3/2}`, which only recovers Thm 1.1 of
  2307.03283.
* Pieces of size up to `d²` would be needed. Lemma 3.5 makes those correctable only if their outer
  boundary is `≤ d/4`, and a piece of the boundary graph has its interior neighbours in its outer
  boundary. That is the same obstruction as their Remark 3.7.

Candidate counterexamples considered:

* Hyperbolic closed surfaces give `k ≍ n`, `d ≍ log n`, so `k d² ≫ n`. Their connectivity
  graphs are expanders, not `O(√r)`.
* Abelian covers have `O(√r)` separators but bounded systole.
* Whether a surface family has `O(√r)` separators and systole `→ ∞` with `k ≍ n` is the question.
  Such a family would refute the conjecture for codes at `c = 1/2`.

No result either way. Nothing to formalize yet.

### Next fallback target: A2 with a divergence other than `χ²` (not started)

Recorded as the next fallback after the weight-4 work. Goal: the contraction coefficient
`2λ²/(1+λ)` of the qubit depolarizing channel with quantum side information, for some divergence
that is monotone under all channels and controls the test advantage. This would improve
`ArbitraryGates.forgetsInput_two` from `0.3925` to about `0.3597`, and `1/√(3k)` to `1/√(2k)`.
`ChiSquareLimit.lean` proves that the `χ²` divergence used now cannot do better than `0.3596`, so a
different divergence is needed (relative entropy, or a tailored monotone metric). Novelty check
(2026-12-25, web and Delphi): nothing beyond Kempe–Regev–Unger–de Wolf (2008) and Razborov (2003).

### A2 revisited (2026-12-25): the conjecture `2λ²/(1+λ)` is false for the noise step

Numerics only, nothing proved. Scripts: `docs/research/limits/a2_numerics/`.

Quantity: the best `η` with `D(Dep_λ ρ, Dep_λ σ) ≤ η D(ρ, σ) + (1 - η) D(ρ_R, σ_R)` for a qubit `A`
and side system `R`, which is the noise step that the threshold argument needs. Computed by BFGS over
pairs of states, `λ = 0.5` unless stated.

| divergence | side dimension 2 | side dimension 3 | `2λ²/(1+λ)` | `3λ²/(1+2λ)` |
| --- | --- | --- | --- | --- |
| `χ²`, symmetric logarithmic derivative (the library's) | 0.33333 | 0.37458 | 0.33333 | 0.375 |
| `χ²`, Bogoliubov–Kubo–Mori (relative entropy to second order) | 0.3333 | 0.37476 | | |
| `χ²`, largest monotone metric (harmonic mean) | | 0.37500 | | |

With side dimension 2 the best value is `2λ²/(1+λ)` (also at `λ = 0.25, 0.8`), which is what the
earlier searches saw. With side dimension 3 all three metrics reach `3λ²/(1+2λ)`. The extremal pairs
are a limit in which `ρ - σ` is close to its twirled part plus a small twirl-free part. In that limit
the step reduces exactly to the inequality `λ² Q(D, λM + (1-λ)τ⊗M_R) ≤ η Q(D, M)` for twirl-free `D`,
where `Q(D, M) = ⟨D, J_M⁻¹ D⟩`. This follows from the identity
`g(t) - g(0) = t² Q(D, M_t)` for `g(t) = Q(X₀ + tX₁, M₀ + tM₁)`, which holds because the twirl-free
parts are orthogonal to `J_{M₀}⁻¹X₀`. A direct search on that reduced inequality also gives 0.3744 at
side dimension 3.

Consequences, if the numerics are right:

* The library's coefficient `3λ²/(1+2λ)` (`ChiBound.depolSite`) is optimal for its divergence. The
  bound `2λ²/(1+λ)` of `ChiSquareLimit.lean` is a valid lower bound, but it is not attained.
* The relative entropy cannot do better either: its step coefficient is at least that of its local
  form, the Bogoliubov–Kubo–Mori `χ²`, which numerically reaches 0.3748. The earlier conjecture (side
  dimension at most 3, random search) was an artefact of the search.
* So a one-qubit noise step with any of these divergences cannot improve `0.3925` for arbitrary
  two-qubit operations. An improvement needs a different argument, such as noise on several qubits
  at once.

Not done: a closed-form extremal family. It would give a Lean proof that `3λ²/(1+2λ)` is optimal for
the library's divergence, strengthening `ChiSquareLimit`.

#### Closed-form extremal: not found (bounded search, stopped)

The extremal pairs of the reduced inequality at side dimension 3 are degenerate. `M` has rank 2,
with `M_R` of rank 2 inside the 3-dimensional side space, and the optimal test `W` blows up outside
the support of `M`. A lower bound needs `M ≥ 0` and Hermitian `W` with `J_M W` twirl-free and
`Tr W²M = 3 Tr twirl(W²) M`: then `D = J_M W` gives the ratio
`λ²a / (λa + (1-λ)b) = 3λ²/(1+2λ)`. The natural candidate `W = Σ σ_j ⊗ s_j` with the singlet
(`W² = 9 = 3 · twirl(W²)` there) violates the twirl-free condition, and two-block variants put the
partial traces in different blocks. No exact family was found, so the optimality of
`3λ²/(1+2λ)` for `ChiBound` is not proved in Lean.

#### Joint noise on the inputs of a gate cannot beat `2η` (paper argument)

The threshold argument propagates bounds on sets of qubits linearly. With joint noise on the two
inputs `A, B` of a gate, the step reads
`c'_S ≤ μ₀ a_S + μ_A a_{S∖A} + μ_B a_{S∖B} + μ_{AB} a_{S∖AB}`, and the influence that drives the
recursion is `2μ₀ + μ_A + μ_B`; for independent steps it is `2η`. Take pairs that agree on `B` and
carry the same uncorrelated state there. Then `a_S = a_{S∖B}` and `a_{S∖A} = a_{S∖AB}`, the noise on
`B` acts trivially, and the one-qubit optimum gives `μ₀ + μ_B ≥ η*`. Symmetrically
`μ₀ + μ_A ≥ η*`, so the influence is at least `2η*`. With `η* = 3λ²/(1+2λ)` (the numerics above),
joint treatment cannot improve `0.3925` within this framework. A numerical check of the joint
coefficient of `Dep ⊗ Dep` (`joint_noise.py`) gives values that are consistent with this and no better.

Conclusion for A2: `0.3925` (`1 - 1/√(3k)`) is the limit of the per-gate linear-recursion method with
any of the monotone `χ²` divergences or the relative entropy. Going beyond it needs a non-linear or
global argument. Thread closed for now.
