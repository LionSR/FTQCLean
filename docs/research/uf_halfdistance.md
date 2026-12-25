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

## 4. Conclusion

- No counterexample to Theorem 1 was found under any rule tested, including the weighted rules
  for which the source states no guarantee.
- The gap in the source is a missing proof, not a false claim: the guarantee is proved (sketched)
  only for uniform growth and only for 2D perfect measurements.
- The 3D claim "requires no adaption" is true of the argument: the graph changes, and only the
  diameter bound is used.
- For Lean, the natural target is Theorem 1 for Algorithm 1 on a general graph with boundary.
  If d is the minimal length of a nontrivial cycle or of a boundary-to-boundary path, then every
  cluster grown from an error of weight s has diameter ≤ 2s. The toric, planar and 3D cases are
  then all instances.
