# Coverage of the peeling and union-find decoders (Delfosse–Zémor, Delfosse–Nickerson)

**Status.** Working ledger for tracking issue #190, written 2026-12-09 (updated 2026-12-30 with
computable `Costed` BFS-peeling linear-time decoders in `Binary/UnionFind/PeelingRun.lean` +
`Codes/Quantum/PeelingRunInstances.lean` and computable `O(N log N)` Union–Find decoders in
`Binary/UnionFind/Run.lean` + `Codes/Quantum/UnionFindRunInstances.lean`).

Sources:

- **DZ**: N. Delfosse and G. Zémor, *Linear-time maximum likelihood decoding of surface codes over
  the quantum erasure channel*, arXiv:1703.01517v1 (the only arXiv version), Phys. Rev. Research
  2, 033042 (2020). Read from the arXiv HTML rendering of v1. The paper has no numbered sections;
  numbered items are Lemmas 1–2, Theorems 1–2, Algorithms 1–2.
- **DN**: N. Delfosse and N. H. Nickerson, *Almost-linear time decoding algorithm for topological
  codes*, arXiv:1709.06218v3, Quantum 5, 595 (2021). Read from the arXiv HTML rendering of v3,
  Sections 1–5. Numbered items in Sections 1–5: Lemma 1, Theorem 1, Algorithms 1–2.

Status values: **done** (Lean declaration named, statement read against the source),
**restricted** (a narrower or differently phrased Lean statement exists; the restriction is
named), **open**, **excluded** (reason given).

## The model shared by the Lean files

A graph is `ends : E → V × V` (parallel edges and loops allowed), as in
`BoundedSurface.Cellulation`; a set of open vertices `O` stands for the open boundary vertices
of DZ's "Surfaces with boundaries" (they carry no `X_v`). A `Z` error is `z : E → F2`, its
syndrome the relative boundary `Peeling.relBd ends O z`. `O = ∅` is the closed-surface case.
The `X` part is the same statement on the dual graph; the instances are `Toric.toric_peeling_isML_X` and `Cellulation.surface_peeling_isML_X`.

## DZ, arXiv:1703.01517v1

| Item | Status | Lean |
|---|---|---|
| Model: syndrome `σ = ∂(A)`, restricted to non-open vertices | **done** | `Peeling.relBd` (`FTQCLean/Binary/UnionFind/Peeling.lean`) |
| Erasure channel: uniform Pauli on erased qubits | **done** (as a counting model) | `ErasureML.count`, `ErasureML.success`: posterior probabilities as counts over the errors supported in the erasure, all equally likely |
| Lemma 1: any consistent coset `P̃S`, `P̃ ⊂ ℰ`, is a most likely coset | **done**, for any stabilizer code (the source's remark) | `ErasureML.count_le_count`, `ErasureML.count_eq_card` (all consistent cosets equally likely), decoder form `ErasureML.success_le_success` (`FTQCLean/Binary/UnionFind/ErasureML.lean`) |
| Lemma 2: leaf alternative (R1)/(R2) | **done** | `Peeling.relBd_eq_of_isLeaf` |
| Algorithm 1, step 1: spanning forest of `ℰ` | **done** | `Peeling.bfsForestC`, `Peeling.bfsForestC_spec`, `Peeling.StackOrder`, `Peeling.isForest_of_stackOrder` (`FTQCLean/Binary/UnionFind/PeelingRun.lean`): 100% computable breadth-first spanning relative forest seeded at open vertices `O` in Phase 1 and remaining vertices in Phase 2 using a two-list queue (`≤ 10 |V| + 11 |E|` ops), outputting edges in reverse-BFS peeling order; alongside the order-independent `Peeling.spans_of_maximal`, `Peeling.exists_spans`, `Peeling.greedyForest`, `Peeling.greedyForest_spans` (`FTQCLean/Binary/UnionFind/SpanningForest.lean`). |
| Algorithm 1, step 3: peeling with rules R1/R2 | **done** | `Peeling.Step`, `Peeling.Run` (any order of the leaves) |
| Algorithm 2: open vertices as seeds, pendant vertices non-open | **done** for the peeling loop | `Peeling.IsLeaf.notOpen`; the seed condition is replaced by relative independence (`Peeling.IsForest`), which forbids paths between open vertices inside the forest |
| Theorem 1/2, existence and uniqueness of `A ⊂ F_ℰ` with `∂A = σ` | **done** | `Peeling.existsUnique_of_spans` |
| Theorem 1/2, peeling finds `A`, independently of the leaf order; peeling completes | **done** | `Peeling.Run.correct`, `Peeling.Run.eq_of_isForest`, `Peeling.exists_isLeaf` (progress, by a rank count), `Peeling.exists_run`, `Peeling.peeling_decoder` |
| Theorem 1/2, maximum likelihood | **done** | `Peeling.peeling_isML` (`FTQCLean/Binary/UnionFind/PeelingML.lean`) |
| Theorem 1/2, linear running time | **done** | In the `Costed` RAM model (`FTQCLean/Binary/UnionFind/PeelingRun.lean`, 100% computable): `Peeling.bfsForestC` + single-pass reverse-BFS peeling `Peeling.peelStackC` compose into `Peeling.decodeLinearC` (`Peeling.decodeLinearC_spec`: `≤ 16 |V| + 15 |E|` elementary ops; `Peeling.decodeLinearC_isML`). Code instances (`FTQCLean/Codes/Quantum/PeelingRunInstances.lean`): `Toric.decodeErasureLinearC` / `decodeErasureXLinearC` (`≤ 46 L²` ops), `Toric.decodeErasurePauliLinearC` (`≤ 92 L²` ops, `decodeErasurePauliLinearC_isML`), `BoundedSurface.Cellulation.decodeErasureLinearC` (`≤ 16 |V| + 15 |E|`), `decodeErasureXLinearC` (`≤ 16 |F| + 15 |E|`), and `decodeErasurePauliLinearC` (`≤ 16 |V| + 16 |F| + 30 |E|`, `decodeErasurePauliLinearC_spec`). |
| Instance on the toric code, `Z` part | **done** | `Toric.relBd_toricEnds` (the graph's relative boundary is `Toric.boundary`), `Toric.toric_peeling_isML` (`FTQCLean/Codes/Quantum/Toric/Erasure.lean`) |
| Theorem 2 on surface codes with boundaries (`BoundedSurface.Cellulation.code R S`, open vertices `R`), `Z` part | **done** | `Cellulation.relBd_apply_eq` (relative boundary = `X`-check syndrome extended by zero), `Cellulation.mem_C_X_dual_iff_relBd`, `Cellulation.surface_peeling_isML` (`FTQCLean/Codes/Quantum/Surface/BoundedErasure.lean`) |
| Toric code: `X` part (plaquette graph) and the joint statement for a uniform Pauli on the erasure | **done** | `Toric.plaquetteEnds`, `Toric.relBd_plaquetteEnds` (relative boundary = `Toric.plaquetteBoundary`), `Toric.toric_peeling_isML_X`, `Toric.toric_peeling_isML_pauli` (pairs `(x, z)` in the erasure; syndrome `Toric.pauliSyndrome`; stabilizers `C_X × C_Z`) (`FTQCLean/Codes/Quantum/Toric/ErasurePauli.lean`) |
| Surfaces with boundaries: `X` part on the dual cellulation, and the joint statement | **done** | `Cellulation.surface_peeling_isML_X`, `Cellulation.surface_peeling_isML_pauli` (syndrome `Cellulation.pauliSyndrome`), (`FTQCLean/Codes/Quantum/Surface/BoundedErasure.lean`), from `Cellulation.code_dual` |

## DN, arXiv:1709.06218v3

| Item | Status | Lean |
|---|---|---|
| Lemma 1: connected `ε`, `σ ⊂ V(ε)`; realisable in `ε` iff `|σ|` even | **done** | `Peeling.realisable_iff_of_reachable` (`FTQCLean/Binary/UnionFind/ClusterParity.lean`); the source gives no proof ("straightforward") |
| Lemma 1, form used by the decoder, with open vertices | **done** (generalization; the source states the torus only) | `Peeling.realisable_of_components`, converse `Peeling.components_of_realisable` |
| Algorithm 1: odd clusters grow by half-edges, fusion, stop when no odd cluster | **done** | `UnionFind.halfGraph`, `IsOdd`, `grow`, `finalHalves`, `ufErasure` (`FTQCLean/Binary/UnionFind/Decoder.lean`). Clusters meeting an open vertex do not grow: the source does not state a boundary rule |
| Algorithm 1: the growth stops with no odd cluster | **done** | `UnionFind.not_isOdd_of_grow_eq` (an odd cluster always has a half-edge to grow), `not_isOdd_finalHalves`, `grow_finalHalves` (fixed point after `2|E|` rounds) |
| Algorithm 1, step 8: peeling returns a consistent correction | **done** | `UnionFind.realisable_ufErasure`, `UnionFind.uf_consistent` |
| Theorem 1: `t` erased edges and `s` errors are corrected when `t + 2s < d` | **done** | `UnionFind.uf_corrects` (`FTQCLean/Binary/UnionFind/Radius.lean`), on every finite graph with open vertices; `d` enters by its meaning (every relative cycle of weight `< d` is a stabilizer). The printed proof has a gap, and the proof here is a different one: `docs/paper-gaps/dn_cluster_diameter.tex`. Toric code with `d = L`: `Toric.toric_uf_corrects` (`Z`), `Toric.toric_uf_corrects_X`, `Toric.toric_uf_corrects_pauli`; surfaces with boundaries: `Cellulation.surface_uf_corrects`, `Cellulation.surface_uf_corrects_X`, `Cellulation.surface_uf_corrects_pauli` |
| (not in the source) a failure gives a connected witness with `d ≤ t + 2s` | **done** | `UnionFind.exists_cycle_of_fail`, `UnionFind.card_cycle_le` (`FTQCLean/Binary/UnionFind/Distance.lean`): a fundamental cycle of the growth forest that is not a stabilizer has at most twice as many edges outside the erasure as the errors connected with it; `UnionFind.exists_tight_witness_of_fail` (`FTQCLean/FT/Decoding/UnionFind/Local.lean`): a connected set `T` with `d ≤ t_T + 2 s_T` and `|T| ≤ 10 (t_T + s_T)` |
| (not in the source) threshold with exponent `d/2`, `O(log n)` rounds of growth | **done** | `UnionFind.prob_uf_fail_optimal_le`, `UnionFind.prob_uf_fail_errors_le`, `UnionFind.prob_uf_rounds_le`, `UnionFind.expected_rounds_le_log` (`FTQCLean/FT/Decoding/UnionFind/Tail.lean`), for every detector graph of bounded degree; see `docs/strengthenings.md` |
| (not in the source) Theorem 1 for Pauli errors with `s` counted for each part | **done** | `UnionFind.not_pauliFailsAt`, `Toric.toric_not_pauliFailsAt`, `BoundedSurface.Cellulation.surface_not_pauliFailsAt`, `SurfaceCode.planar_uf_corrects_pauli` (`FTQCLean/FT/Decoding/UnionFind/CorrectionRadius.lean`): `t + 2 s_x < d` and `t + 2 s_z < d` suffice |
| (supporting, not in the source) a set of edges whose components have small radius supports only stabilizer relative cycles | **done** | `Peeling.mem_of_centers` (fundamental-cycle generation), `Peeling.mem_of_dist` (`FTQCLean/Binary/UnionFind/CycleGeneration.lean`) |
| (supporting) the radius of a component is at most its mass while edges are added | **done** | `ClusterRadius.RadiusLE.of_le` (`FTQCLean/Binary/UnionFind/ClusterRadius.lean`) |
| "after at most `s` rounds of growth" (`2s` half-edge rounds) | **done** | `UnionFind.grow_iterate_fixed`, `finalHalves_eq_iterate` (`FTQCLean/Binary/UnionFind/Rounds.lean`), with `s` the number of edges of the error outside the erasure. Key step: `exists_ungrown_of_isOdd` (every odd cluster grows a half-edge of the error) |
| Algorithm 2, Union–Find data structure, `O(n α(n))` | **restricted** | `FTQCLean/Binary/UnionFind/Run.lean` (100% computable `Costed` RAM model): union-by-size disjoint-set forest (`UnionFind.findAuxC`, `UnionFind.unionRootsC`) with `O(1)`-mergeable binary boundary trees (`UnionFind.BTree`, `UnionFind.BTree.drainC`) and synchronous growth (`UnionFind.ufGrowC`, `UnionFind.ufGrowC_spec`, computing `UnionFind.ufErasure` exactly), composed with linear-time BFS peeling into `UnionFind.decodeUFC` (`UnionFind.decodeUFC_spec`: `≤ 10 N (log₂ N + 1) + 102 N + 2` elementary ops for `N = |V| + |E|`, `UnionFind.decodeUFC_corrects`). Code instances (`FTQCLean/Codes/Quantum/UnionFindRunInstances.lean`): `Toric.decodeUFC`, `Toric.decodeUFXC`, `Toric.decodeUFPauliC` (`≤ 60 L² (log₂(3 L²) + 1) + 612 L² + 4` ops, `decodeUFPauliC_corrects_sectors`) and `BoundedSurface.Cellulation.decodeUFC`, `decodeUFXC`, `decodeUFPauliC` (`decodeUFPauliC_corrects_sectors`). Restriction: proves `O(N log N)` via union-by-size without path compression; Tarjan's tighter `O(n α(n))` amortized bound with path compression is not formalized. |
| Section 5 (weighted growth), Section 6 (numerics, 2+1D) | **excluded** for now | numerics; the 2+1D version would sit on the spacetime graphs of `FT/Counting` |
