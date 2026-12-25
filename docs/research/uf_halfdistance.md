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

**Lemma needed (corrected in §7):** a run of weighted growth with tie "all" has deficiency
δ ≤ 1 within each final cluster. By (b), this would prove Theorem 1 for the rule. The original
statement, "total deficiency per run ≤ 1", is false: two disjoint gadgets give δ = 2 with no
failure. For the keys `bverts` (DN's) and `size`, even the per-cluster lemma fails; see §7.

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

## 7. DN Section 5's own rule fails Theorem 1

**The rule** (arXiv:1709.06218v3, Section 5, verbatim): "The Weighted Growth version of the
Union-Find decoder is achieved by always growing the cluster with the smallest boundary size."
The boundary is defined in Section 4: "By a boundary vertex, we mean a vertex of the lattice such
that at least one of the incident edges is not in the erasure, ε", and each cluster stores a
"Boundary List: The list of all the boundary vertices of C". So the boundary size is the number of
boundary vertices, the key `bverts`. Ties are not discussed.

**Counterexample without erasures.** `ringmin.py bverts 0 15`. Ring of length 13, S = 0, d = 13.
Errors on the edges 0, 1, 3, 6, 8, 9 (edge i joins i and i + 1), so s = 6 and 2s = 12 < 13. The
syndrome is {0, 2, 3, 4, 6, 7, 8, 10}. With ties "grow every cluster of smallest boundary size":

| Round | Odd clusters (boundary size) | Clusters grown | Deficiency |
|---|---|---|---|
| 1 | eight singletons (1 each) | all eight | 0 |
| 2 | {0} (1), {2,3,4} (2), {6,7,8} (2), {10} (1) | {0} and {10} | 0 |
| 3 | {0,1,12}, {2,3,4}, {6,7,8}, {9,10,11}, all 2 | all four | 2 |

The double takes in round 3 are on the halves of edges 1 and 9. After round 3 every edge is fully
grown, and a spanning tree that omits an edge of the error makes peeling return the complement:
the residual is the whole ring.

The same error is corrected by uniform growth, and by grow-one ties with any key. Among the
weighted keys with tie "all", it fails for `bverts` (DN) and `size`, and is corrected under
`bedges`, `frontier` and `nodes`. Exhaustive search over all errors finds no such failure on rings
of length up to 15 for `bedges`, `frontier` and `nodes`.

**With erasures (smaller s).** `dn_counterexample.py`. Ring of length 11, d = 11, erased edges 4
and 6 (t = 2), errors on edges 1, 3, 7, 9 (s = 4), t + 2s = 10 < 11.
- Round 1: only the singletons grow; each erased edge is a cluster with boundary size 2.
- Round 2: the clusters {1,2,3}, {4,5}, {6,7} and {8,9,10} all have boundary size 2 and all grow,
  with deficiency 2.
- The whole ring is then erased.

**Why the earlier searches missed it.** It needs two gadgets in one final cluster and a long
cycle (d ≥ 11), so random graphs with at most 13 vertices, or with a cycle space of dimension at
most 12, rarely contain it. The ring search with erasures (`ringerase.py`) found an L = 11
instance independently.

**Correction to §6.** "Total deficiency per run ≤ 1" is false as stated: two disjoint gadgets
give δ = 2 with no failure (`compdef.py`). The radius argument needs δ ≤ 1 only within each final
cluster, and the counterexamples above have δ = 2 within one cluster.

**Status of DN Section 5:**

| Tie rule | Result |
|---|---|
| grow one cluster of smallest boundary size | Theorem 1 holds (`UnionFind.uf_corrects_sequential`) |
| grow every cluster of smallest boundary size | Theorem 1 fails (13-ring above) |
| grow any nonempty subset of them | Theorem 1 fails (5-ring, `UnionFind.Ring.ring_counterexample`) |

## 8. What DN claim, and how far below d/2 the weighted rule fails

**What DN claim** (arXiv:1709.06218v3, pdftotext of the arXiv PDF):
- **Theorem 1** is stated for Algorithm 1: "If t + 2s < d, Algorithm 1 can correct …". Its proof
  is for uniform growth.
- **§5** states only that weighted growth "improves the threshold of the 2d toric code from 9.2%
  to 9.9% for phase-flip errors and from 2.4% to 2.6% with faulty-syndrome measurements", and that
  it "can also be implemented in almost-linear time". It never says that weighted growth keeps
  Theorem 1.
- **The abstract** says "We prove that our algorithm performs optimally for errors of weight up to
  (d − 1)/2 and for loss of up to d − 1 qubits", and then "Numerically, we obtain a threshold of
  9.9% for the 2d-toric code with perfect syndrome measurements and 2.6% with faulty measurements".
  The introduction repeats the 9.9% and 2.6%. These are the weighted-growth thresholds, so the
  abstract's "our algorithm" refers to two variants: the guarantee is proved for uniform growth,
  and the thresholds are for weighted growth.
- **The conclusion** makes no claim about correction radius.

So this is a caveat on an ambiguous abstract, not a refutation of a stated theorem. The weighted
version, which gives the headline thresholds, does not have the guarantee of Theorem 1 when ties
are grown together.

**Effective distance on rings** (S = 0, d = L, t = 0, key `bverts`, tie "all"):

| d | Smallest failing s | Method |
|---|---|---|
| ≤ 11 | none (Theorem 1 holds) | exhaustive (`ringmin.py`) |
| 13, 15, 17, 19, 21, 23 | (d − 1)/2 | exhaustive (`effdist.py`) |
| 21–31 | none found at (d − 1)/2 − 1 | 4000 random errors per d; at s = (d − 1)/2, 6–11% of random errors fail |
| 21–41 | none found at (d − 1)/2 − 1 or − 2 | hill-climbing on the largest fully grown run (`effclimb.py`) |

For the hill-climbing rows, the largest fully grown run of the ring is d − 1 at s = (d − 1)/2 − 1,
and d − 3 at s = (d − 1)/2 − 2 for every d except d = 29 (where it is d − 4). It never reaches d.
The key `size` behaves the same: no failure at (d − 1)/2 − 1 for d = 21–31, and 1–2% failures at
(d − 1)/2.

So on rings the failure is a boundary effect. The grown erasure exceeds 2s by a bounded amount
(about 2 edges), so only the last step s = (d − 1)/2 is lost: the guaranteed radius of the
weighted rule is (d − 1)/2 − 1. Rings beyond length 23 and the toric and planar codes beyond d = 9
were not searched exhaustively.

**Lean instance** (`FTQCLean/Binary/UnionFindRing13.lean`, `UnionFind.Ring13.ring13_counterexample`):
the 13-ring run above, with DN's key, the number of boundary vertices (`bverts`), and tie "all"
(`TieAll`: the grown clusters are odd and of smallest key, and every odd cluster of smallest key
is grown). The docstring quotes §5 and the §4 definition of boundary vertices. Each of the three
rounds is proved to equal `growSome` with the stated choices and to satisfy `TieAll`. Afterwards
no cluster is odd, and every complete peeling run on the tree of all edges but 0 returns the
complement of the error.

## 9. The margin: data, and why the deficiency route does not close

**Smallest failure for weighted growth with tie "all"** (keys `bverts`, DN's, and `size`):

| Family | Range | Result |
|---|---|---|
| toric, t = 0 | d = 5, 7 exhaustive; d = 9 exhaustive up to translation (1,378,483 errors per key) | no failure at all, even at 2s = d − 1 |
| planar, t = 0 | d = 5, 7 exhaustive; d = 9, 300,000 random errors of weight 4 | no failure |
| toric and planar, mixed t + 2s = d − 1 | d = 5 (s ≥ 1); toric d = 7 (s = 3) | no failure |
| rings, t = 0 | odd d = 13–23 exhaustive | failures exactly at 2s = d − 1 |
| rings, t = 0 | even d = 10–18 (`bverts`), 10–16 (`size`), exhaustive (`effdist2.py`) | no failure (here the largest allowed 2s is d − 2) |
| rings with erasures, t + 2s ≤ d − 2, t ≤ 4 | L = 5–15 exhaustive up to rotation, errors off the erasure (`ringmargin.py`) | no failure |
| random graphs, d ≥ t + 2s + 2 (S = span of relative cycles of weight ≤ t + 2s + 1) | about 2.9M runs per key (`margin.py`) | no failure |

So the observed margin is exactly one unit: every failure has t + 2s = d − 1.

**"Any key" is false at margin one.** A key may depend on the cluster and on the state, so tie
"all" with an arbitrary key can grow any set of odd clusters: that is the adversarial rule. On
the ring of length 10 (d = 10), the error on the edges 0, 2, 4, 6 has 2s = 8 = d − 2, and an
adversarial schedule fails (`advmargin.py`). The same happens on the ring of length 12 with s = 5.
On odd rings up to length 11, the adversary fails only at 2s = d − 1. So a margin theorem must use
the specific key.

**The deficiency route does not close.** The criterion "deficiency δ per final cluster" gives margin
one only when δ ≤ 3, since a fundamental cycle has ≤ 4(t + 2s) + 2δ + 1 quarter-edges. Under
`bverts` with tie "all", hill-climbing finds final clusters with δ = 3 on random graphs and toric
8 × 8, and δ = 6 and 7 on the ring of length 60 (`maxdef.py`, `maxdef2.py`). Yet rings show no
failure below 2s = d − 1 (§8). So per-cluster deficiency is unbounded, and the radius bound loses
far more than the actual growth does: a proof of the one-unit margin needs a sharper invariant
than radius ≤ charge + δ/4.

On rings the observed invariant is this: the grown erasure together with the support of the error
leaves a gap unless t + 2s ≥ d − 1 (the largest fully grown run is at most 2s + 2, §8). A proof
would bound the growth of each interval in terms of the error inside it, which is a 1D argument
that does not extend to general graphs as is.

**Conjecture (margin one).** Weighted growth with tie "all" and key `bverts` or `size` corrects every
error with t + 2s ≤ d − 2, on every graph. The data above support it; it is not proved.

**Status.** Margin one is observed for `bverts` and `size` on every family tested. It is false for
arbitrary keys. It is not proved.
