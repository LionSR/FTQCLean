# Union-find decoder: the half-distance guarantee (source check and exhaustive search)

Scripts are in `uf_halfdistance/`:
- `uf.py`: the decoder, the code families, and the exhaustive check for Pauli errors only;
- `mixed.py`: erasure and Pauli errors together;
- `toric9.py`: toric code d = 9, enumerated up to translation.

## 1. What the source states

Delfosse–Nickerson, "Almost-linear time decoding algorithm for topological codes",
arXiv:1709.06218.

- **Theorem 1.** "If t + 2s < d, Algorithm 1 can correct any combination of t erased qubits and
  s Z-errors." With t = 0 this is correction of every Pauli error of weight ≤ ⌊(d−1)/2⌋.
- **Algorithm 1** is the plain version. Erased edges start fully grown, and every odd cluster
  grows by one half-edge per round on every edge of its boundary. Clusters fuse along fully grown
  edges. The loop ends when every cluster is even, where touching the boundary counts as even.
  The peeling decoder then runs on the grown erasure.
- **The proof** is a sketch: every grown cluster has diameter ≤ 2s < d (with erasures, t + 2s),
  so the error plus the correction cannot contain a logical.
- **Code family and noise model.** The theorem is stated for the surface code: 2D, Z errors,
  perfect measurements.
- **Measurement errors.** Section 6 says the 3D (2+1) version "requires no adaption" and gives
  only a threshold, with no separate theorem.
- **Weighted growth.** Section 5 says "always growing the cluster with the smallest boundary
  size". This raises the thresholds, 9.2% to 9.9% for perfect measurements and 2.4% to 2.6% with
  faulty ones, but no correction guarantee is stated for this variant. Theorem 1 is about
  Algorithm 1, uniform growth.
- **Abstract.** It claims optimality for errors of weight up to (d−1)/2 and for erasures of
  weight up to d − 1.

Lin–Lai, "Union-Intersection Union-Find for Decoding Depolarizing Errors in Topological Codes",
arXiv:2506.14745. Their iterative variant (IRUF) does not keep the half-distance guarantee, and
the union-intersection variant (UIUF) restores it (their Sec. IV). That loss concerns their
depolarizing extension, not Algorithm 1.

## 2. Implementation

`uf.py` implements:
- **Syndrome:** boundary nodes carry no syndrome.
- **Union-find:** each cluster records its parity and a boundary flag.
- **Active clusters:** odd clusters containing a syndrome vertex.
- **Growth:** each growth adds +1 half to every not-full edge incident to a member, so an edge
  grown from both sides in one round becomes full.
- **Peeling:** a spanning forest is built on the erasure, rooted at a boundary node when the
  component has one, and leaves are peeled.

Growth rules tested:

| Name | Which odd clusters grow |
|---|---|
| `uniform` | all of them (Algorithm 1) |
| `weighted` | those of minimal boundary size, counted in not-full incident edges (Sec. 5) |
| `size` | those of minimal vertex count |
| `bverts` | those of minimal count of boundary vertices |

Tie rules for the three minimum rules: `all` grows every minimizer; `one` grows a single
minimizer (smallest root).

Code families:
- toric L × L;
- planar d × d with two rough boundaries;
- `phenom`: planar d with T = d − 1 noisy rounds plus one perfect round, with space edges in every
  layer and time edges for measurement errors.

The logical is the parity of crossings (toric), or of edges at the left boundary summed over
layers.

**Sanity check.** At weight 3 > ⌊(5−1)/2⌋ the decoder fails 225/19600 errors (toric d = 5) and
250/10660 errors (planar d = 5). So the test is not vacuous.

## 3. Results

Every check asserts that the correction clears the syndrome. Every run finished with
**0 failures**.

### Pauli errors only, every error of weight ≤ ⌊(d−1)/2⌋

| Code | d | Errors | Rules |
|---|---|---|---|
| toric | 3, 5 | 18, 1275 | uniform; weighted (all, one) |
| toric | 7 | 156947 | uniform; weighted, size, bverts (all, one) |
| toric | 9 (up to translation: error contains an origin edge) | 1378483 | uniform; weighted (all, one) |
| planar | 3, 5 | 13, 861 | uniform; weighted (all, one) |
| planar | 7 | 102425 | uniform; weighted, size, bverts (all, one) |
| phenom (3D) | 3 | 51 | uniform; weighted (all, one) |
| phenom (3D) | 5 | 40755 | uniform; weighted, size, bverts (all); weighted, size (one) |

### Erasure and Pauli together (Theorem 1)

Here |E| = t erased edges, any subset of E is flipped, plus s Pauli errors off E, with
t + 2s = d − 1.

| Code | d | Cases | Rules |
|---|---|---|---|
| toric | 3 | 630 (all s) | uniform; weighted |
| planar | 3 | 325 (all s) | uniform; weighted |
| phenom | 3 | 5151 (all s) | uniform; weighted |
| toric | 5 | 236425 (s ≥ 1) | uniform; weighted |
| planar | 5 | 128740 (s ≥ 1) | uniform; weighted |

### Not run

- Mixed s = 0 at d = 5: erasure only. Peeling alone corrects that case, but the run itself was
  not done.
- Mixed phenom at d = 5: about 4.6·10⁷ cases, too many for Python.
- phenom at d = 7.
- planar at d = 9: weight 4 gives about 1.8·10⁷ errors, with no translation symmetry to use.

## 4. Conclusion (first part)

No counterexample to Theorem 1 was found for uniform growth or for the weighted rules on these
codes.

**Correction.** An earlier version of this note proposed a "diameter ≤ 2s" lemma for Lean. That
step is false: on the torus, a non-contractible loop of weight L has diameter ⌊L/2⌋
(`docs/paper-gaps/dn_cluster_diameter.tex`). The library proves Theorem 1 by a radius bound
instead (`UnionFind.uf_corrects`, on every finite graph with open vertices).

## 5. Weighted growth (DN Sec. 5) on general graphs

**Where the library proof uses uniform growth.** It enters `uf_corrects` at one place only. In a
round, two odd clusters never grow the same half-edge (`PhaseInv.not_both_isOdd`), so the
charges taken in a round are distinct. Call it a *double take* when two clusters do grow the same
half-edge in one round. This happens when cluster A holds the midpoint of an edge e = uv (A grew
the u-half earlier and has waited since) and the cluster B of v grows in the same round as A.

**Arbitrary selection fails.** Let an adversary choose any nonempty set of odd clusters to grow
in each round (`adversary.py`, mode `adv`, which uses the half-edge model of
`FTQCLean.Binary.UnionFind`). Then Theorem 1 is false.

The smallest example is the cycle of length 5 with S = 0, so d = 5:
- errors on the edges 01 and 23 (s = 2, 2s < d), with syndrome {0, 1, 2, 3};
- round 1 grows {0}; round 2 grows {2};
- round 3 grows {0} and {1}: a double take at vertex 1, and {1} fuses with {2};
- round 4 grows everything.

The whole cycle is then erased, and peeling can return the complement. Uniform growth corrects
every such error. Rings of length 7, 9 and 11 and lines with two open ends fail in the same way
(`adv_struct.py`), and random graphs give more examples.

**One cluster per round is correct, and proved in Lean.** If the adversary grows exactly one odd
cluster per round, any one, there is no double take. The library proof then goes through
unchanged.

`FTQCLean/Binary/UnionFindSchedule.lean` proves:
- `uf_corrects_scheduled`: Theorem 1 (t + 2s < d, any finite graph with open vertices) for every
  schedule of selective rounds with no double take (`NoDouble`) that stops with no odd cluster;
- `uf_corrects_sequential`: the case of one cluster per round, which covers weighted growth with
  every key and any single-cluster tie rule.

Exhaustive checks of `adv1` (one cluster per round, every choice) on rings, lines and random
graphs agree: no failure.

**Weighted growth, ties "grow all minimal clusters": open, with no counterexample found.** Keys
tested (`rules.py`):

| Key | Definition |
|---|---|
| frontier | half-edges to grow |
| bedges | non-full edges at the cluster's vertices |
| bverts | boundary vertices |
| size | vertices |
| nodes | nodes |

- Double takes do occur under these rules (`doubletake.py`, `dt2.py`). Under the size key a
  single run can have up to 7.
- No failure of Theorem 1 was found by any of these runs:
  - `hypsearch.py`: random graphs with S a random hyperplane, d ≥ 5; 2203 instances and
    177293 errors per key;
  - `ringpend.py`: rings with pendant trees;
  - `sharp.py`: S is the span of all relative cycles of weight ≤ 2s, the largest S allowed with
    d > 2s, and the graphs have up to 13 vertices. Seed 61, 15 minutes per key: 1.15M–2.18M
    instances and 4.1M–7.8M errors per key (logs `s_*_all.txt`).
- A proof would need to control double takes. Charging fails here: on the ring, two double takes
  were enough for the adversary to break it.

## 6. Deficiency criterion and the Lean counterexample

**Weaker invariants.** "At most one double take per vertex" does not suffice: on rings of length
5 and 7, and on lines with 4 and 6 interior vertices, every failing adversarial schedule has
exactly 2 double takes, at 2 different vertices (`mindt.py`).

What does suffice:
- **(a) Distinct representatives.** In every round, the growing clusters can be given distinct new
  half-edges of the error. This is all that the radius proof uses, and `NoDouble` implies it.
- **(b) Total deficiency at most 1.** The deficiency of a round is the number of growing clusters
  left unmatched by a maximum matching to new error half-edges; δ is its sum over the run. Measure
  radii in quarter-edges, with centres at quarter points. A deficient pair A, B then costs one
  quarter: the merged radius is ≤ R_A + R_B + 3 quarters, while the charge grows by one half-edge.
  So the final radius is ≤ 2(t + 2s) + δ quarters, and a fundamental cycle has
  ≤ 4d − 4 + 2δ + 1 quarters. For δ ≤ 1 this is fewer than d edges. (Paper argument; not in Lean.)

δ ≤ 1 is the exact threshold. All 113 failing adversarial instances on random graphs, with the
sharp S, have δ ≥ 2, and none has δ ≤ 1 (`mindef.py`). The ring failure has δ = 2.

**Weighted growth, tie "all".** Distinct representatives fail in some rounds, for every key
(`sdr.py`). Total deficiency per run on random sparse graphs (`deftarget.py`, about 686k runs
per key):

| Key | Runs with δ = 1 | Runs with δ ≥ 2 |
|---|---|---|
| size | 3457 | 0 |
| bedges | 979 | 0 |
| frontier | 979 | 0 |
| nodes | 29797 | 2, both vacuous: no cycle longer than 2s |

**Open lemma:** a run of weighted growth with tie "all", for the keys size, bedges and frontier,
has total deficiency δ ≤ 1. By (b), this lemma would prove Theorem 1 for these rules.

**Lean counterexample** (`FTQCLean/Binary/UnionFindRingCounterexample.lean`,
`UnionFind.Ring.ring_counterexample`). Weighted growth with adversarial ties, where a round grows
any nonempty set of odd clusters of smallest boundary size, fails Theorem 1.

The instance is the cycle of length 5, d = 5, with the error on edges 0 and 2 (t + 2s = 4). In
every round all odd clusters are singletons and tie. The rounds grow:
1. the cluster of vertex 0;
2. the cluster of vertex 3;
3. the clusters of vertices 0 and 1;
4. the clusters of vertices 2 and 3.

All half-edges are then grown and no cluster is odd. Peeling on the tree of edges 1, 2, 3, 4
returns the edges 1, 3, 4, and the residual is the whole cycle.

Each round is proved to equal `growSome` with these choices, and to grow only odd clusters of
smallest boundary size and smallest vertex count (`WeightedRound`). Reachability is decided by a
component labelling (`reachable_iff_label`).
